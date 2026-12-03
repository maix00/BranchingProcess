module

public import Lean.Environment
public import Lean.Util.Path
public import Lean.PrivateName
public import Lean.Data.Json.Basic

/-!
# Read-only inventory for the coordinated BranchProc migration

## Public declarations

* `main` reads owned module names from stdin and emits their elaborated declaration
  names and proposed module/name mappings as JSON lines. `--private` includes
  each owner's private compiled data, read without merging dependencies' hidden
  environments. This is a migration inventory, not an axiom checker or a
  source rewriter; proposals still require review and recompilation.

The root name `main` is required by `lean --run` and is an external CLI exception
to the library namespace rule. Dependency declarations are excluded by their
actual defining module in the exported view. Private compiled rows have the
source artifact as owner; regenerated auxiliary declarations can also occur in
other artifacts and require review of their semantic parent before renaming.
-/

open _root_.Lean

private def branchProcPrefix : Name := `BranchProc

private def representation (info : ConstantInfo) : String :=
  match info with
  | .thmInfo _ => "theorem"
  | .defnInfo _ => "definition"
  | .opaqueInfo _ => "opaque"
  | .axiomInfo _ => "axiom_or_erased_body"
  | .inductInfo _ => "inductive"
  | .ctorInfo _ => "constructor"
  | .recInfo _ => "recursor"
  | .quotInfo _ => "quotient"

private partial def parameters (type : Expr) : Array Json :=
  match type with
  | .forallE name domain body bi =>
    #[Json.mkObj [
      ("name", toJson name.toString),
      ("explicit", toJson bi.isExplicit),
      ("type_head", toJson (domain.getAppFn.constName?.map Name.toString))]] ++ parameters body
  | _ => #[]

private partial def levelShape : Level → Json
  | .zero => toJson ("zero" : String)
  | .succ u => Json.arr #[toJson "succ", levelShape u]
  | .max u v => Json.arr #[toJson "max", levelShape u, levelShape v]
  | .imax u v => Json.arr #[toJson "imax", levelShape u, levelShape v]
  | .param n => Json.arr #[toJson "param", toJson n.toString]
  | .mvar n => Json.arr #[toJson "mvar", toJson n.name.toString]

private partial def typeShape : Expr → Json
  | .bvar n => Json.arr #[toJson "bvar", toJson n]
  | .fvar n => Json.arr #[toJson "fvar", toJson n.name.toString]
  | .mvar n => Json.arr #[toJson "mvar", toJson n.name.toString]
  | .sort u => Json.arr #[toJson "sort", levelShape u]
  | .const n us => Json.arr #[toJson "const", toJson n.toString, toJson (us.map levelShape)]
  | .app f a => Json.arr #[toJson "app", typeShape f, typeShape a]
  | .lam _ t b bi => Json.arr #[toJson "lam", toJson (reprStr bi), typeShape t, typeShape b]
  | .forallE _ t b bi => Json.arr #[toJson "forall", toJson (reprStr bi), typeShape t, typeShape b]
  | .letE _ t v b nd => Json.arr #[toJson "let", toJson nd, typeShape t, typeShape v, typeShape b]
  | .lit (.natVal n) => Json.arr #[toJson "nat", toJson n]
  | .lit (.strVal s) => Json.arr #[toJson "string", toJson s]
  | .mdata _ e => typeShape e
  | .proj n i e => Json.arr #[toJson "proj", toJson n.toString, toJson i, typeShape e]

private def emit (output : IO.FS.Stream) (owner name : Name) (info : ConstantInfo) : IO Unit := do
  let userName := privateToUserName name
  let proposedModule := branchProcPrefix ++ owner
  let proposedName := if isPrivateName name then
    mkPrivateNameCore proposedModule (branchProcPrefix ++ userName)
  else branchProcPrefix ++ name
  output.putStrLn <| (Json.mkObj [
    ("module", toJson owner.toString),
    ("proposed_module", toJson proposedModule.toString),
    ("name", toJson name.toString),
    ("user_name", toJson userName.toString),
    ("proposed_name", toJson proposedName.toString),
    ("private", toJson (isPrivateName name)),
    ("internal_detail", toJson name.isInternalDetail),
    ("representation", toJson (representation info)),
    ("parameters", toJson (parameters info.type)),
    ("level_parameters", toJson (info.levelParams.map Name.toString)),
    ("type_shape", typeShape info.type),
    ("review_status", toJson "unreviewed; no source edits")]).compress

/-- Elaborated owned-declaration proposals; performs no source edits. -/
public unsafe def main (args : List String) : IO Unit := do
  unless args.isEmpty || args == ["--private"] do
    throw <| IO.userError "usage: lean --run scripts/branchproc_inventory.lean [--private]"
  let includePrivate := args == ["--private"]
  initSearchPath (← findSysroot)
  let input ← IO.getStdin
  let output ← IO.getStdout
  let mut requested : Array Name := #[]
  let mut owned : NameSet := {}
  repeat
    let line ← input.getLine
    if line.isEmpty then break
    let name := line.trimAscii.toString.toName
    if name == .anonymous || owned.contains name then
      throw <| IO.userError s!"empty or duplicate owned module: {name}"
    requested := requested.push name
    owned := owned.insert name
  if requested.isEmpty then
    throw <| IO.userError "no owned modules supplied"
  if includePrivate then
    -- Read each owner's three compiled parts together: private parts may share
    -- objects with the exported/server parts. Do not merge hidden environments;
    -- independently compiled modules can have conflicting hidden dependencies.
    -- Keep the mapped images alive until this short-lived CLI exits.
    let mut images : Array (Array (ModuleData × CompactedRegion)) := #[]
    for owner in requested do
      let path ← findOLean owner
      let parts ← readModuleDataParts #[path, path.addExtension "server", path.addExtension "private"]
      let mut constants : NameMap ConstantInfo := {}
      for (data, _) in parts do
        for info in data.constants do
          constants := constants.insert info.name info
      for (name, info) in constants.toList do
        emit output owner name info
      images := images.push parts
    return
  let imports := requested.map fun n => ({ module := n } : Import)
  let env ← importModules imports {} (level := .exported)
  for (name, info) in env.constants.toList do
    if isPrivateName name || name.isInternalDetail then continue
    let some index := env.getModuleIdxFor? name | continue
    let owner := env.allImportedModuleNames[index]!
    if !owned.contains owner then continue
    emit output owner name info
