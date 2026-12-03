module

public import BranchProc.MeasureTheory.Function.ConditionalExpectation.Interchange
public import BranchProc.MeasureTheory.Function.ConditionalExpectation.Map

open BranchProc

@[expose] public section

open _root_.MeasureTheory _root_.BranchProc.MeasureTheory _root_.Filter
open scoped _root_.Topology

-- The two limit sequences need not be uniformly integrable. The second
-- filtration need not generate the ambient sigma algebra.
example {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    (F G : Filtration ℕ (inferInstance : MeasurableSpace Ω))
    (hF : ⨆ n, F n = (inferInstance : MeasurableSpace Ω))
    {X Z : ℕ → Ω → ℝ} {u v : Ω → ℝ}
    (hX : ∀ n, Integrable (X n) μ) (hZ : ∀ n, Integrable (Z n) μ)
    (hu : Integrable u μ) (hv : Integrable v μ)
    (hXp : ∀ n, 0 ≤ᵐ[μ] X n) (hZp : ∀ n, 0 ≤ᵐ[μ] Z n)
    (hXu : ∀ᵐ ω ∂μ, Tendsto (fun n => X n ω) atTop (𝓝 (u ω)))
    (hZv : ∀ᵐ ω ∂μ, Tendsto (fun j => Z j ω) atTop (𝓝 (v ω)))
    (hex : ∀ n j, μ[Z j | F n] =ᵐ[μ] μ[X n | G j])
    (happrox : ∀ n, ∀ᵐ ω ∂μ,
      Tendsto (fun j => μ[X n | G j] ω) atTop (𝓝 (X n ω))) : u =ᵐ[μ] v :=
  ae_eq_limits_of_condExp_exchange F G hF hX hZ hu hv hXp hZp hXu hZv hex happrox

-- Observation transport works without invertibility or a standard Borel space.
example {Ω Y : Type*} [MeasurableSpace Ω] [MeasurableSpace Y]
    {μ : Measure Ω} [IsFiniteMeasure μ] {g : Ω → Y} (hg : Measurable g)
    {f : Y → ℝ}
    (hf : Integrable f (μ.map g)) :
    (fun ω => (μ.map g)[f | ⊥] (g ω)) =ᵐ[μ]
      μ[(fun ω => f (g ω)) | MeasurableSpace.comap g ⊥] :=
  condExp_map_comp hg bot_le hf

#print axioms BranchProc.MeasureTheory.condLExp_iSup_of_monotone
#print axioms BranchProc.MeasureTheory.condLExp_liminf_le
#print axioms BranchProc.MeasureTheory.condExp_le_of_nonneg_tendsto
#print axioms BranchProc.MeasureTheory.ae_tendsto_condExp_of_vanishing_upper_error
#print axioms BranchProc.MeasureTheory.ae_eq_limits_of_condExp_exchange
#print axioms BranchProc.MeasureTheory.condExp_map_comp

#print axioms BranchProc.MeasureTheory.ae_tendsto_condExp_of_iSup_eq
