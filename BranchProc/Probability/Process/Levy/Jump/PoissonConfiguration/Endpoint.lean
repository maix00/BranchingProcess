/-
Copyright (c) 2026 WANG Yiyang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: WANG Yiyang
-/

module

public import BranchProc.MeasureTheory.Measure.Levy.Cutoff
public import BranchProc.Probability.RandomMeasure.Poisson.JumpPath.Entrance.Basic
import BranchProc.Probability.RandomMeasure.Poisson.JumpPath.Entrance.Endpoint
import BranchProc.Probability.RandomMeasure.Poisson.Intensity.Support
import BranchProc.Probability.RandomMeasure.Poisson.Intensity.TimeMark

namespace BranchProc

/-!
# Endpoint identity for a Lévy cutoff path

At the final observation time, the path defined through the small- and
large-jump cutoff bands agrees almost surely with the sum of the two full
realized Poisson integrals.

For fixed sources `Ks`, `Xs`, `Kb`, `Xb` and cutoff `n`, write
`X_n(t,ω)` for
`poissonEntrancePath Ks Xs Kb Xb (Set.univ ×ˢ smallJumpBand n)
(Set.univ ×ˢ largeJumpBand n) t ω`.
Write `N_s(ω_s) = poissonRandomMeasure Ks Xs ω_s` and
`N_b(ω_b) = poissonRandomMeasure Kb Xb ω_b`; a point `z = (r,x)` records
its time `r` and jump size `x`. For each fixed cutoff, the endpoint identity is

\[
X_n(\top,\omega)
=\int x\,N_s(\omega_1)(d(r,x))
+\int x\,N_b(\omega_2)(d(r,x))
\quad (P_s\otimes P_b)\text{-almost surely}.
\]

## Public declarations

- `BranchProc.ProbabilityTheory.ae_poissonEntrancePath_cutoff_top_eq_integral` states
  that the path at `⊤` equals the sum of its small- and large-jump integrals
  almost surely for each fixed cutoff. The generic support-based identity is
  owned by `Probability.RandomMeasure.Poisson.JumpPath.Entrance.Endpoint`.
-/

@[expose] public section

namespace ProbabilityTheory
open _root_.ProbabilityTheory

open _root_.MeasureTheory

/-- The fixed-cutoff path used in the entrance construction has the full
small-plus-large jump sum as its unit-time endpoint almost surely. -/
theorem ae_poissonEntrancePath_cutoff_top_eq_integral
    {Ωs Ωb : Type} [MeasurableSpace Ωs] [MeasurableSpace Ωb]
    {Ks : ℕ → Ωs → ℕ} {Xs : ℕ → ℕ → Ωs → unitInterval × ℝ}
    {Kb : ℕ → Ωb → ℕ} {Xb : ℕ → ℕ → Ωb → unitInterval × ℝ}
    {ν : Measure ℝ} [SigmaFinite ν]
    {Ps : Measure Ωs} {Pb : Measure Ωb}
    [IsProbabilityMeasure Ps] [IsProbabilityMeasure Pb]
    (n : ℕ)
    (hds : IsPoissonPointFamily Ks Xs
      ((volume : Measure unitInterval).prod (ν.restrict (smallJumpBand n))) Ps)
    (hdb : IsPoissonPointFamily Kb Xb
      ((volume : Measure unitInterval).prod (ν.restrict (largeJumpBand n))) Pb) :
    ∀ᵐ ω ∂(Ps.prod Pb),
      poissonEntrancePath Ks Xs Kb Xb
        (Set.univ ×ˢ smallJumpBand n) (Set.univ ×ˢ largeJumpBand n) ⊤ ω =
        (∫ z, z.2 ∂(poissonRandomMeasure Ks Xs ω.1)) +
        (∫ z, z.2 ∂(poissonRandomMeasure Kb Xb ω.2)) := by
  exact ae_poissonEntrancePath_top_eq_integral hds hdb
    (MeasurableSet.prod MeasurableSet.univ (measurableSet_smallJumpBand n))
    (MeasurableSet.prod MeasurableSet.univ (measurableSet_largeJumpBand n))
    (unitTime_prod_restrict_carrier ν (smallJumpBand n) (measurableSet_smallJumpBand n))
    (unitTime_prod_restrict_carrier ν (largeJumpBand n) (measurableSet_largeJumpBand n))

end ProbabilityTheory
