/-
Copyright (c) 2026 WANG Yiyang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: WANG Yiyang
-/

module

public import BranchProc.Probability.BranchingProcess.State.Generation
public import BranchProc.Probability.Kernel.IonescuTulcea.Uniqueness
public import BranchProc.Probability.Kernel.IonescuTulcea.Conditional
public import Mathlib.Data.List.OfFn

namespace BranchProc

/-!
# Single-root process and state-tree kernels

## Public declarations

In namespace `ProbabilityTheory.BranchingProcess.State`:

* `pathKernel K s` is the complete generation-path law started at optional
  root state $s$, with arbitrary state-dependent offspring law $K(x)$.
* `pathKernel.isMarkovKernel` proves these are probability laws.
* `pathKernel_initial` gives its deterministic initial generation.
* `pathKernel_oneStep` gives its past/next conditional generation law.
* `pathKernel_eq_generationPathLaw` identifies this law with the process
  generated from a Dirac initial root-state distribution.
* `treeKernel` records the state at each node $u$ by reading generation
  $|u|$ at the address $u$. Absent nodes have value `none`.
* `treeKernel.isMarkovKernel` proves it is a probability kernel.
* `treeKernel_root` gives root-state marginal $\delta_s$.
* `treeKernel_generations` recovers the original generation-path law:
  `P_tree.map (t ↦ (n,p ↦ t(ofFn p₂))) = pathKernel K s`.
* `treeEquiv` factorizes a realized tree into its root value and the
  subtree below every child.
* `treeKernel_children` gives the complete root-family marginal
  `Law((t([j]))_j) = K_⊥(s)`.

The underlying construction is Mathlib's Ionescu--Tulcea kernel; its
existence is not assumed. Inputting `offspringStateKernel F hF Q` gives the
process driven by the original mark-valued branching kernel $Q$ and update $F$.
-/

@[expose] public section

open _root_.MeasureTheory _root_.BranchProc.Combinatorics.Branching _root_.Finset _root_.Preorder

namespace ProbabilityTheory.BranchingProcess.State
open _root_.ProbabilityTheory

/-- Full single-root generation law, including the possibility of an absent root. -/
noncomputable def pathKernel {α S : Type*} [MeasurableSpace S]
    (K : Kernel S (Step α S)) [IsMarkovKernel K] :
    Kernel (Option S) (Π n : ℕ, (Unit × (Fin n → α)) → Option S) :=
  (Kernel.traj (X := fun n : ℕ ↦ (Unit × (Fin n → α)) → Option S)
    (generationHistoryKernel (Root := Unit) K) 0).comap
    (fun s (_k : Iic 0) _p ↦ s) (by fun_prop)

instance pathKernel.isMarkovKernel {α S : Type*} [MeasurableSpace S]
    (K : Kernel S (Step α S)) [IsMarkovKernel K] : IsMarkovKernel (pathKernel K) := by
  unfold pathKernel
  infer_instance

/-- The initial generation contains just the supplied optional root state. -/
theorem pathKernel_initial {α S : Type*} [MeasurableSpace S]
    (K : Kernel S (Step α S)) [IsMarkovKernel K] (s : Option S) :
    (pathKernel K s).map (fun x ↦ x 0) =
      Measure.dirac (fun _ : Unit × (Fin 0 → α) ↦ s) := by
  have he : (fun x : Π n : ℕ, (Unit × (Fin n → α)) → Option S ↦ x 0) =
      (fun h : Π k : Iic 0, (Unit × (Fin k.1 → α)) → Option S ↦ h ⟨0, by simp⟩) ∘
        frestrictLe 0 := rfl
  rw [he, ← Measure.map_map (by fun_prop) (by fun_prop)]
  change ((Kernel.traj (X := fun n : ℕ ↦ (Unit × (Fin n → α)) → Option S)
    (generationHistoryKernel (Root := Unit) K) 0
    (fun (_k : Iic 0) (_p : Unit × (Fin _k.1 → α)) ↦ s)).map (frestrictLe 0)).map _ = _
  rw [Kernel.traj_map_frestrictLe_apply, Kernel.partialTraj_self, Kernel.id_apply,
    Measure.map_dirac' (by fun_prop)]

/-- Every next generation has precisely the stated state-dependent joint law. -/
theorem pathKernel_oneStep {α S : Type*} [MeasurableSpace S]
    (K : Kernel S (Step α S)) [IsMarkovKernel K] (s : Option S) (n : ℕ) :
    (pathKernel K s).map (frestrictLe n) ⊗ₘ generationHistoryKernel K n =
      (pathKernel K s).map (fun x ↦ (frestrictLe n x, x (n + 1))) := by
  change (Kernel.traj (X := fun n : ℕ ↦ (Unit × (Fin n → α)) → Option S)
    (generationHistoryKernel (Root := Unit) K) 0
    (fun (_k : Iic 0) (_p : Unit × (Fin _k.1 → α)) ↦ s)).map _ ⊗ₘ _ = _
  rw [Kernel.traj_map_frestrictLe_apply]
  exact Kernel.partialTraj_compProd_eq_map_traj (Nat.zero_le n)

/-- The root-state kernel and the joint-initial-law construction agree. -/
theorem pathKernel_eq_generationPathLaw {α S : Type*} [MeasurableSpace S]
    (K : Kernel S (Step α S)) [IsMarkovKernel K] (s : Option S) :
    pathKernel K s = generationPathLaw K (Measure.dirac (fun _ : Unit ↦ s)) := by
  rw [generationPathLaw, Measure.map_dirac' (by fun_prop)]
  apply Kernel.eq_trajMeasure
  · exact pathKernel_initial K s
  · exact pathKernel_oneStep K s

/-- The complete realized state tree of a single-root state-dependent process. -/
noncomputable def treeKernel {α S : Type*} [MeasurableSpace S]
    (K : Kernel S (Step α S)) [IsMarkovKernel K] :
    Kernel (Option S) (List α → Option S) :=
  (pathKernel K).map (fun x u ↦ x u.length ((), u.get))

instance treeKernel.isMarkovKernel {α S : Type*} [MeasurableSpace S]
    (K : Kernel S (Step α S)) [IsMarkovKernel K] : IsMarkovKernel (treeKernel K) := by
  unfold treeKernel
  exact Kernel.IsMarkovKernel.map _ (by fun_prop)

/-- The root of the realized tree has exactly the prescribed initial state. -/
theorem treeKernel_root {α S : Type*} [MeasurableSpace S]
    (K : Kernel S (Step α S)) [IsMarkovKernel K] (s : Option S) :
    (treeKernel K s).map (fun t ↦ t []) = Measure.dirac s := by
  rw [treeKernel, Kernel.map_apply _ (by fun_prop),
    Measure.map_map (by fun_prop) (by fun_prop)]
  have he : (fun x : Π n : ℕ, (Unit × (Fin n → α)) → Option S ↦ x 0 ((), [].get)) =
      (fun y : (Unit × (Fin 0 → α)) → Option S ↦ y ((), [].get)) ∘ (fun x ↦ x 0) := rfl
  change (pathKernel K s).map (fun x ↦ x 0 ((), [].get)) = _
  rw [he, ← Measure.map_map (by fun_prop) (by fun_prop), pathKernel_initial,
    Measure.map_dirac' (by fun_prop)]

/-- Almost surely the root of the realized tree is the prescribed initial
state. -/
theorem ae_treeKernel_root {α S : Type*} [MeasurableSpace S]
    [MeasurableSingletonClass S]
    (K : Kernel S (Step α S)) [IsMarkovKernel K] (s : Option S) :
    ∀ᵐ t ∂treeKernel K s, t [] = s := by
  have h := treeKernel_root K s
  have hd : ∀ᵐ y ∂Measure.dirac s, y = s := by
    rw [MeasureTheory.ae_iff]
    simp
  rw [← h] at hd
  exact (ae_map_iff (measurable_pi_apply ([] : List α)).aemeasurable
    (measurableSet_singleton s)).mp hd

/-- Reading all generations from the canonical tree recovers the original path law. -/
theorem treeKernel_generations {α S : Type*} [MeasurableSpace S]
    (K : Kernel S (Step α S)) [IsMarkovKernel K] (s : Option S) :
    (treeKernel K s).map
      (fun t n (p : Unit × (Fin n → α)) => t (List.ofFn p.2)) = pathKernel K s := by
  rw [treeKernel, Kernel.map_apply _ (by fun_prop),
    Measure.map_map (by fun_prop) (by fun_prop)]
  have he : (fun x : Π n : ℕ, (Unit × (Fin n → α)) → Option S =>
      fun n (p : Unit × (Fin n → α)) =>
        x (List.ofFn p.2).length ((), (List.ofFn p.2).get)) = id := by
    funext x n p
    have hr := congrArg (fun v : Sigma (fun n => Fin n → α) => x v.1 ((), v.2))
      (List.equivSigmaTuple.apply_symm_apply ⟨n, p.2⟩)
    exact hr.trans (congrArg (x n) (Prod.ext (Subsingleton.elim _ _) rfl))
  change (pathKernel K s).map
    (fun x n (p : Unit × (Fin n → α)) =>
      x (List.ofFn p.2).length ((), (List.ofFn p.2).get)) = _
  rw [he, Measure.map_id]

/-- The root's complete child family has the original optional offspring law. -/
theorem treeKernel_children {α S : Type*} [MeasurableSpace S]
    (K : Kernel S (Step α S)) [IsMarkovKernel K] (s : Option S) :
    (treeKernel K s).map (fun t j => t [j]) =
      (Kernel.optionElim (Measure.dirac (fun _ : α => (none : Option S))) K) s := by
  have hfirst : (pathKernel K s).map (fun x => x 1) =
      generationKernel (Root := Unit) K 0 (fun _ => s) := by
    have hm := congrArg (fun L => L (fun (_k : Iic 0)
      (_p : Unit × (Fin _k.1 → α)) => s))
      (Kernel.map_traj_succ_self
        (X := fun n : ℕ => (Unit × (Fin n → α)) → Option S)
        (κ := generationHistoryKernel (Root := Unit) K) (a := 0))
    rw [Kernel.map_apply _ (by fun_prop)] at hm
    exact hm
  rw [treeKernel, Kernel.map_apply _ (by fun_prop),
    Measure.map_map (by fun_prop) (by fun_prop)]
  have he : (fun x : Π n : ℕ, (Unit × (Fin n → α)) → Option S =>
      fun j => x [j].length ((), [j].get)) =
      (fun x => fun j => x 1 ((), Fin.snoc (fun i : Fin 0 => i.elim0) j)) := by
    funext x j
    congr 2
    funext i
    simp only [List.get_eq_getElem, List.getElem_singleton]
    have hi : i = Fin.last 0 := by
      apply Fin.ext
      have hb := i.isLt
      simp only [List.length_singleton] at hb
      exact Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ hb)
    rw [hi, Fin.snoc_last]
  change (pathKernel K s).map (fun x => fun j => x [j].length ((), [j].get)) = _
  rw [he]
  change (pathKernel K s).map
    ((fun next : (Unit × (Fin 1 → α)) → Option S =>
      fun j => next ((), Fin.snoc (fun i : Fin 0 => i.elim0) j)) ∘ (fun x => x 1)) = _
  rw [← Measure.map_map (by fun_prop) (by fun_prop), hfirst]
  exact generationKernel_childFamily K 0 (fun _ => s) ((), fun i : Fin 0 => i.elim0)

/-- Root-and-subtree decomposition of a realized state tree: a tree is the
root value together with the subtree below every child. This is the
address-level factorization used to split a tree kernel into the root step
law and independent child subtree kernels. -/
def treeEquiv (α S : Type*) [MeasurableSpace S] :
    (List α → Option S) ≃ᵐ (Option S) × (α → (List α → Option S)) where
  toFun t := (t [], fun j v => t (j :: v))
  invFun p u := match u with
    | [] => p.1
    | j :: v => p.2 j v
  left_inv t := by
    funext u
    cases u with
    | nil => rfl
    | cons j v => rfl
  right_inv p := by
    refine Prod.ext rfl ?_
    funext j v
    rfl
  measurable_toFun := by
    refine Measurable.prodMk (measurable_pi_apply []) ?_
    apply measurable_pi_iff.mpr
    intro j
    apply measurable_pi_iff.mpr
    intro v
    exact measurable_pi_apply (j :: v)
  measurable_invFun := by
    apply measurable_pi_iff.mpr
    intro u
    cases u with
    | nil => exact measurable_fst
    | cons j v =>
        exact (measurable_pi_apply v).comp
          ((measurable_pi_apply j).comp measurable_snd)

/-- Change of variables from the path kernel to the tree kernel: integrating a
tree function is integrating its pull-back along the tree map. -/
theorem lintegral_treeKernel_eq_pathKernel {α S : Type*} [MeasurableSpace S]
    [Countable α] (K : Kernel S (Step α S)) [IsMarkovKernel K] (s : Option S)
    (f : (List α → Option S) → ENNReal) (hf : Measurable f) :
    ∫⁻ t, f t ∂treeKernel K s =
      ∫⁻ x, f (fun u => x u.length ((), u.get)) ∂pathKernel K s := by
  have htree : Measurable (fun x : (Π n : ℕ, (Unit × (Fin n → α)) → Option S) =>
      fun u : List α => x u.length ((), u.get)) := by
    apply measurable_pi_iff.mpr
    intro u
    exact (measurable_pi_apply ((), u.get)).comp (measurable_pi_apply u.length)
  rw [treeKernel, Kernel.map_apply]
  · exact lintegral_map hf htree
  · exact htree

/-- Disintegration of the path kernel at a deterministic generation: the
integral of a path function is the integral over the past of its integral
against the native continuation kernel. -/
theorem lintegral_pathKernel_eq_compProd_traj {α S : Type*} [MeasurableSpace S]
    [Countable α] (K : Kernel S (Step α S)) (hK : IsMarkovKernel K) (s : Option S) (a : ℕ)
    (f : (Π n : ℕ, (Unit × (Fin n → α)) → Option S) → ENNReal) (hf : Measurable f) :
    ∫⁻ x, f x ∂pathKernel K s =
      ∫⁻ past, (∫⁻ whole, f whole
        ∂(Kernel.traj (X := fun n : ℕ => (Unit × (Fin n → α)) → Option S)
          (generationHistoryKernel (Root := Unit) K) a past))
        ∂((pathKernel K s).map (frestrictLe a)) := by
  letI := hK
  let κ := generationHistoryKernel (Root := Unit) K
  let μ₀ : Measure ((Unit × (Fin 0 → α)) → Option S) :=
    (Measure.dirac (fun _ : Unit => s)).map
      (fun (s : Unit → Option S) (p : Unit × (Fin 0 → α)) => s p.1)
  have hpk : pathKernel K s = Kernel.trajMeasure
      (X := fun n : ℕ => (Unit × (Fin n → α)) → Option S) μ₀ κ := by
    rw [pathKernel_eq_generationPathLaw, generationPathLaw]
  rw [hpk]
  have hcomp := ProbabilityTheory.Kernel.trajMeasure_compProd_traj
    (X := fun n : ℕ => (Unit × (Fin n → α)) → Option S) (μ₀ := μ₀) (κ := κ) a
  calc
    ∫⁻ x, f x ∂(Kernel.trajMeasure
        (X := fun n : ℕ => (Unit × (Fin n → α)) → Option S) μ₀ κ)
      = ∫⁻ z : (Π k : Finset.Iic a, (Unit × (Fin k.1 → α)) → Option S) ×
            (Π n : ℕ, (Unit × (Fin n → α)) → Option S), f z.2
          ∂((Kernel.trajMeasure
            (X := fun n : ℕ => (Unit × (Fin n → α)) → Option S) μ₀ κ).map
            (fun x => (frestrictLe a x, x))) := by
        rw [lintegral_map]
        · exact hf.comp measurable_snd
        · exact (by fun_prop : Measurable (fun x : Π n : ℕ, (Unit × (Fin n → α)) → Option S =>
            (frestrictLe a x, x)))
    _ = ∫⁻ z : (Π k : Finset.Iic a, (Unit × (Fin k.1 → α)) → Option S) ×
            (Π n : ℕ, (Unit × (Fin n → α)) → Option S), f z.2
          ∂((Kernel.trajMeasure
            (X := fun n : ℕ => (Unit × (Fin n → α)) → Option S) μ₀ κ).map (frestrictLe a) ⊗ₘ
            Kernel.traj (X := fun n : ℕ => (Unit × (Fin n → α)) → Option S) κ a) := by
        rw [hcomp]
    _ = ∫⁻ past, (∫⁻ whole, f whole
          ∂(Kernel.traj (X := fun n : ℕ => (Unit × (Fin n → α)) → Option S) κ a past))
          ∂((Kernel.trajMeasure
            (X := fun n : ℕ => (Unit × (Fin n → α)) → Option S) μ₀ κ).map (frestrictLe a)) := by
        rw [Measure.lintegral_compProd]
        exact (by fun_prop : Measurable (fun z : (Π k : Finset.Iic a, (Unit × (Fin k.1 → α)) → Option S) ×
            (Π n : ℕ, (Unit × (Fin n → α)) → Option S) => f z.2))

end ProbabilityTheory.BranchingProcess.State
