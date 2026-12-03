module

public import BranchProc.Probability.BranchingProcess.Spine.LocalBias.StoppingLine.Limit.Criterion
public import BranchProc.Probability.BranchingProcess.Spine.LocalBias.StoppingLine.Limit.Escape
public import BranchProc.Probability.BranchingProcess.Spine.LocalBias.StoppingLine.Limit.UniformIntegrability

open BranchProc

@[expose] public section

open _root_.MeasureTheory _root_.ProbabilityTheory _root_.BranchProc.ProbabilityTheory _root_.BranchProc.Combinatorics.Branching _root_.BranchProc.Combinatorics.UlamHarris _root_.Filter _root_.Preorder
open scoped _root_.ENNReal _root_.Topology
namespace WeightedEscapeExamples
open _root_.BranchProc.ProbabilityTheory.BranchingProcess _root_.BranchProc.ProbabilityTheory.BranchingProcess.Spine _root_.BranchProc.ProbabilityTheory.BranchingProcess.Spine.LocalBias

abbrev Path := Π k : ℕ, (Unit × (Fin k → ℕ)) → Option Unit
local notation "readTree" => fun x : Path => fun a => State.stateAt ((), a) x
local notation "past" => Tree.linePast
  (MeasurableSpace.comap (State.rootStates (Root := Unit) (α := ℕ) (S := Unit)) inferInstance)
  (fun a => MeasurableSpace.comap (State.offspringStates (S := Unit) a) inferInstance)

-- The empty line has mass zero, so this instance checks that the escape
-- criterion does not inadvertently assume mean preservation or dissection.
-- Countably infinite child slots also remain allowed.
lemma empty_line_cut_approximates
    (Q : Kernel Unit (Step ℕ Unit)) [IsMarkovKernel Q]
    (B : LocalBias Unit ℕ) (hB : B.IsAdmissible Q) (s : B.domain) (n : ℕ) :
    ∀ᵐ x ∂State.pathKernel Q (some s.1), Tendsto
      (fun _j : ℕ => (StoppingLine.mass B
        (fun _ => RootIndexed.Line.truncate (∅ : Set (Unit × List ℕ)) n) (readTree x)).toReal)
      atTop (𝓝 (totalWeight B n (frestrictLe n x)).toReal) := by
  apply StoppingLine.ae_tendsto_truncateMass_of_weighted_escape Q B hB s
    (L := fun _ _ => ∅)
    (fun _ => Tree.IsOptionalLine.const past IsAntichain.empty)
    (fun _ _ _ _ => RootIndexed.Line.Precedes.refl ∅) n
  intro a _
  exact ae_of_all _ (fun _ => by
    simpa only [Set.mem_empty_iff_false, ite_false] using
      (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 0)))

-- Ordinary avoidance is sufficient, but weighted escape also permits nodes
-- of weight zero to remain in the lines forever.
example (B : LocalBias Unit ℕ)
    (L : ℕ → (List ℕ → Option Unit) → Set (Unit × List ℕ))
    (t : List ℕ → Option Unit) (n : ℕ)
    (hfin : totalWeight B n (State.treeHistory n t) ≠ ∞)
    (haway : ∀ a : List ℕ, ∀ᶠ j in atTop, ((), a) ∉ L j t) :
    Tendsto (fun j => (StoppingLine.generationMass B (L j) n t).toReal) atTop (𝓝 0) := by
  apply StoppingLine.tendsto_generationMass_of_weighted_escape B L t n hfin
  intro z
  apply tendsto_const_nhds.congr'
  filter_upwards [haway (List.ofFn z)] with j hj
  simp only [hj, ite_false]


#print axioms BranchProc.ProbabilityTheory.BranchingProcess.Spine.LocalBias.StoppingLine.tendsto_generationMass_of_weighted_escape
#print axioms BranchProc.ProbabilityTheory.BranchingProcess.Spine.LocalBias.StoppingLine.ae_tendsto_truncateMass_of_weighted_escape
#print axioms BranchProc.ProbabilityTheory.BranchingProcess.Spine.LocalBias.StoppingLine.ae_eq_limits_of_weighted_escape
#print axioms WeightedEscapeExamples.empty_line_cut_approximates

-- A stationary root line has mass one: nesting without escape cannot imply
-- zero line mass, regardless of the ordinary generation limit.
lemma root_line_mass (B : LocalBias Unit ℕ) (t : List ℕ → Option Unit) :
    StoppingLine.mass B (fun _ => {((), [])}) t = 1 := by
  classical
  simp [StoppingLine.mass, addressWeight]

-- The empty line loses all expected mass. The zero-limit theorem still
-- applies, so no expected-mass-one condition is hidden in its interface.
lemma empty_line_mass_zero
    (Q : Kernel Unit (Step ℕ Unit)) [IsMarkovKernel Q]
    (B : LocalBias Unit ℕ) (hB : B.IsAdmissible Q) (s : B.domain)
    (hzero : ∀ᵐ x ∂State.pathKernel Q (some s.1), Tendsto
      (fun n => (totalWeight B n (frestrictLe n x)).toReal) atTop (𝓝 0)) :
    ∀ᵐ x ∂State.pathKernel Q (some s.1), Tendsto
      (fun _j : ℕ => (StoppingLine.mass B (fun _ => ∅) (fun a => State.stateAt ((), a) x)).toReal)
      atTop (𝓝 0) := by
  apply StoppingLine.ae_tendsto_mass_zero_of_weighted_escape Q B hB s
    (L := fun _ _ => ∅)
    (fun _ => Tree.IsOptionalLine.const past IsAntichain.empty)
    (fun _ a => @MeasurableSet.empty (List ℕ → Option Unit)
      (State.treeFiltration a.2.length))
    (fun _ _ _ _ => RootIndexed.Line.Precedes.refl ∅)
    (fun _ => ae_of_all _ (fun _ => by
      simpa only [Set.mem_empty_iff_false, ite_false] using
        (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 0)))) hzero

end WeightedEscapeExamples

#print axioms BranchProc.ProbabilityTheory.BranchingProcess.Spine.LocalBias.StoppingLine.condExp_mass_le_truncatedMass
#print axioms BranchProc.ProbabilityTheory.BranchingProcess.Spine.LocalBias.StoppingLine.ae_tendsto_mass_zero_of_truncateMass_tendsto
#print axioms BranchProc.ProbabilityTheory.BranchingProcess.Spine.LocalBias.StoppingLine.ae_tendsto_mass_zero_of_weighted_escape
#print axioms WeightedEscapeExamples.root_line_mass
#print axioms WeightedEscapeExamples.empty_line_mass_zero

#print axioms BranchProc.ProbabilityTheory.BranchingProcess.Spine.LocalBias.StoppingLine.lintegral_mass_eq_one_of_uniformIntegrable_of_meetsEveryRay

#print axioms BranchProc.ProbabilityTheory.BranchingProcess.Spine.LocalBias.StoppingLine.ae_tendsto_and_tendsto_eLpNorm_one_mass_of_uniformIntegrable

namespace WeightedEscapeExamples
open _root_.BranchProc.ProbabilityTheory.BranchingProcess _root_.BranchProc.ProbabilityTheory.BranchingProcess.Spine _root_.BranchProc.ProbabilityTheory.BranchingProcess.Spine.LocalBias
local notation "readTree" => fun x : Path => fun a => State.stateAt ((), a) x
local notation "past" => Tree.linePast
  (MeasurableSpace.comap (State.rootStates (Root := Unit) (α := ℕ) (S := Unit)) inferInstance)
  (fun a => MeasurableSpace.comap (State.offspringStates (S := Unit) a) inferInstance)

-- No line limit or ordinary terminal moment is supplied. Native martingale
-- convergence constructs the ordinary representative; the covering-line
-- theorem derives both line convergence assertions from it.
open _root_.Classical in
example (Q : Kernel Unit (Step ℕ Unit)) [IsMarkovKernel Q]
    (B : LocalBias Unit ℕ) (hB : B.IsAdmissible Q) (s : B.domain)
    (L : ℕ → (List ℕ → Option Unit) → Set (Unit × List ℕ))
    (hL : ∀ j, Tree.IsOptionalLine past (fun x => L j (readTree x)))
    (hs : ∀ j (a : Unit × List ℕ),
      MeasurableSet[State.treeFiltration a.2.length] {t | a ∈ L j t})
    (hm : ∀ i j, i ≤ j → ∀ t, RootIndexed.Line.Precedes (L i t) (L j t))
    (hc : ∀ j, ∀ᵐ t ∂State.treeKernel Q (some s.1),
      MeetsEveryRay {a | t a ≠ none} {a | ((), a) ∈ L j t})
    (he : ∀ a : List ℕ, ∀ᵐ x ∂State.pathKernel Q (some s.1),
      Tendsto (fun j => if ((), a) ∈ L j (readTree x) then
        (addressWeight B a.length a.get (frestrictLe a.length x)).toReal else 0)
        atTop (𝓝 0))
    (hui : UniformIntegrable (fun n t => (totalWeight B n
      (State.treeHistory n t)).toReal) 1 (State.treeKernel Q (some s.1))) :
    ∃ u : (List ℕ → Option Unit) → ℝ,
      (∀ᵐ x ∂State.pathKernel Q (some s.1), Tendsto
        (fun j => (StoppingLine.mass B (L j) (readTree x)).toReal) atTop (𝓝 (u (readTree x)))) ∧
      Tendsto (fun j => eLpNorm (fun x => (StoppingLine.mass B (L j) (readTree x)).toReal -
        u (readTree x)) 1 (State.pathKernel Q (some s.1))) atTop (𝓝 0) := by
  exact ⟨_, StoppingLine.ae_tendsto_and_tendsto_eLpNorm_one_mass_of_uniformIntegrable
    Q B hB s hL hs hm hc he hui
    ((martingale_totalWeight Q B hB s).submartingale.ae_tendsto_limitProcess_of_uniformIntegrable hui)⟩

end WeightedEscapeExamples

#print axioms BranchProc.ProbabilityTheory.BranchingProcess.Spine.LocalBias.StoppingLine.mass_ne_zero_of_meets_weightedRay
#print axioms BranchProc.ProbabilityTheory.BranchingProcess.Spine.LocalBias.StoppingLine.homogeneous_moments_of_line_martingale_convergence
#print axioms BranchProc.ProbabilityTheory.BranchingProcess.Spine.LocalBias.StoppingLine.exists_line_martingale_limit_iff_homogeneous_moments
