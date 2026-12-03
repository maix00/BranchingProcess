module

public import BranchProc.Probability.RandomMeasure.ExponentialTilt
public import BranchProc.Probability.MeasureTheory.Moments.Tilted
public import BranchProc.Probability.BranchingRandomWalk.Spine.PointMeasure.Basic
public import BranchProc.Probability.BranchingRandomWalk.Spine.Tilted.Marked

open BranchProc

@[expose] public section

open _root_.MeasureTheory _root_.ProbabilityTheory _root_.BranchProc.ProbabilityTheory _root_.BranchProc.Combinatorics.Branching
open scoped _root_.ENNReal

-- BRW.pdf, Chapter II, p. 25, Exercise 5: both exponential parameters
-- enter only through integrability. Even the base measure need not be finite.
example {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {X : Ω → ℝ}
    (β η : ℝ)
    (hβ : Integrable (fun ω => Real.exp (-β * X ω)) μ)
    (hηβ : Integrable (fun ω => Real.exp (-(η + β) * X ω)) μ) :
    cgf X (μ.tilted (fun ω => -β * X ω)) (-η) =
      cgf X μ (-(η + β)) - cgf X μ (-β) := by
  have heq (ω : Ω) : -β * X ω + -η * X ω = -(η + β) * X ω := by ring
  simpa only [cgf, mgf, heq] using
    (cgf_tilted (X := X) (t := -η) hβ (by simpa only [heq] using hηβ))

-- The extended-integral identity works even for diffuse random measures,
-- arbitrary outer measures, and infinite exponential moments.
example {E : Type*} [MeasurableSpace E] {φ : E → ℝ} (hφ : Measurable φ)
    (law : Measure (Measure E)) (θ η : ℝ) :
    (∫⁻ y, ENNReal.ofReal (Real.exp (η * y)) ∂RandomMeasure.tiltedLaw φ θ law) =
      RandomMeasure.tiltedLaw φ (θ + η) law Set.univ := by
  simpa using RandomMeasure.lintegral_tiltedLaw_exp_mul hφ θ η law
    (f := fun _ => 1) measurable_const

-- All three views and the atom-enumeration-free representation accept
-- an arbitrary tilt, without supercriticality or finite offspring moments.
example {ι E M : Type*} [Countable ι] [MeasurableSpace ι]
    [MeasurableSingletonClass ι] [MeasurableSpace E] [MeasurableSpace M]
    (φ : Potential E) (θ : ℝ) (μ : Measure (Step ι E))
    (h : (∫⁻ ξ, totalPotentialWeight φ θ ξ ∂μ) = 1)
    {mark : Step ι E × ι → M} (hm : Measurable mark) :
    IsProbabilityMeasure (BranchingRandomWalk.Spine.tiltedFamilyChildLaw φ θ μ) ∧
    IsProbabilityMeasure (BranchingRandomWalk.Spine.tiltedPotentialLaw φ θ μ) ∧
    IsProbabilityMeasure (BranchingRandomWalk.Spine.tiltedMarkedPotentialLaw φ θ μ mark) ∧
    IsProbabilityMeasure (RandomMeasure.tiltedLaw φ θ (μ.map stepPointMeasure)) := by
  exact ⟨BranchingRandomWalk.Spine.tiltedFamilyChildLaw_isProbability φ μ h,
    BranchingRandomWalk.Spine.tiltedPotentialLaw_isProbability φ μ h,
    BranchingRandomWalk.Spine.tiltedMarkedPotentialLaw_isProbability φ μ h hm,
    BranchingRandomWalk.Spine.pointMeasure_tiltedLaw_isProbability φ μ h⟩

-- A genuine non-boundary example: one deterministic child at position 7,
-- tilted at zero. Its exponent -1 total mass is exp(-7), rather than 1.
example : IsProbabilityMeasure
    (BranchingRandomWalk.Spine.tiltedPotentialLaw realPotential 0
      (Measure.dirac (fun _ : Unit => some (7 : ℝ)))) := by
  apply BranchingRandomWalk.Spine.tiltedPotentialLaw_isProbability
  simp [totalPotentialWeight, realizedPotentialWeight, survive]

#print axioms BranchProc.ProbabilityTheory.cgf_tilted
#print axioms BranchProc.ProbabilityTheory.RandomMeasure.tiltedLaw_eq_weightedImage_bind
#print axioms BranchProc.ProbabilityTheory.RandomMeasure.lintegral_tiltedLaw_exp_mul
#print axioms BranchProc.ProbabilityTheory.RandomMeasure.withDensity_tiltedLaw
#print axioms BranchProc.ProbabilityTheory.RandomMeasure.tilted_tiltedLaw_zero
#print axioms BranchProc.ProbabilityTheory.RandomMeasure.lintegral_tiltedLaw_cancel
#print axioms BranchProc.ProbabilityTheory.BranchingRandomWalk.Spine.tiltedFamilyChildLaw_isProbability
#print axioms BranchProc.ProbabilityTheory.BranchingRandomWalk.Spine.tiltedPotentialLaw_isProbability
#print axioms BranchProc.ProbabilityTheory.BranchingRandomWalk.Spine.tiltedMarkedPotentialLaw_isProbability
#print axioms BranchProc.ProbabilityTheory.BranchingRandomWalk.Spine.pointMeasure_hasNormalization
#print axioms BranchProc.ProbabilityTheory.BranchingRandomWalk.Spine.pointMeasure_tiltedLaw_isProbability
