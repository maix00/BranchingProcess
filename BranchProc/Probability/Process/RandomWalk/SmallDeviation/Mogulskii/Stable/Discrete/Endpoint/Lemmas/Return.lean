/-
Copyright (c) 2026 WANG Yiyang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: WANG Yiyang
-/

module

import BranchProc.Probability.Process.RandomWalk.SmallDeviation.HorizontalTube.EndpointWindow.Iteration
import BranchProc.Probability.Process.RandomWalk.SmallDeviation.Mogulskii.Stable.Scale.BlockLength

namespace BranchProc

/-!
# Stable endpoint-band return proof step

## Internal proof declarations

The internal lemmas are:

- `BranchProc.ProbabilityTheory.RandomWalk.SmallDeviation.Mogulskii.Stable.Discrete.horizontalTubeProbability_ge_pow_stableEndpointBands`:
  seven one-block endpoint-band lower bounds imply the corresponding
  finite-block horizontal-tube lower bound.
- `horizontalTubeProbability_ge_pow_stableEndpointBands_of_quotientBlockCount`:
  when the block length is positive, the same seven band bounds give the
  horizon estimate with exponent $\lfloor N/L\rfloor+1$.

More precisely, put $r=\mathrm{radius}$, $s_n=\mathrm{scale}(n)$,
$\kappa=\mathrm{constant}$, and
$L_n=\mathrm{stableBlockLength}(\alpha,\nu,\kappa,\mathrm{scale},n)$. Let
$T_N=\mathrm{horizontalTubeProbability}(\mathrm{iidSequenceLaw}(\nu),
1/2,2(r+4\varepsilon)s_n,N)$. If

$$
q\le \mathrm{iidSequenceLaw}(\nu\circ(x\mapsto x/s_n)^{-1})
  (\mathrm{endpointWindowBlockEvent}(r,\varepsilon,\varepsilon,i,L_n))
\quad(i=-3,-2,\ldots,3),
$$

then

$$
q^m\le T_N
\quad\text{when }N\le mL_n,
$$

and therefore

$$
q^{\lfloor N/L_n\rfloor+1}\le T_N.
$$

This is the endpoint-return step in the discrete lower estimate (equation
(33)) of A. A. Mogul'skii, “Small deviations in the sample function space,”
*Teoriya Veroyatnostei i ee Primeneniya* 19(4) (1974), 755--765; see also
the English translation, “Small Deviations in a Space of Trajectories,”
*Theory of Probability and Its Applications* 19(4) (1975), 726--736, DOI
10.1137/1119081. The theorem specializes that finite-block gluing step to
the stable block length. It assumes lower bounds for the seven one-block
endpoint-band probabilities; deriving those probability bounds from stable
path convergence is a separate analytic input.
-/

open _root_.MeasureTheory

section

namespace ProbabilityTheory.RandomWalk.SmallDeviation.Mogulskii.Stable.Discrete
open _root_.ProbabilityTheory
open _root_.BranchProc.ProbabilityTheory.RandomWalk.SmallDeviation.HorizontalTube.EndpointWindow

/-- Seven endpoint-band lower bounds for one stable-length block imply a
horizontal-tube lower bound after any number of complete blocks.  The
one-block assumptions are stated on normalized increments, while the
conclusion is returned to the original increment scale.  The resulting tube
has radius `radius + 4 * ε`, accounting for the return core and endpoint
bands in the discrete gluing argument. -/
lemma horizontalTubeProbability_ge_pow_stableEndpointBands
    (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (radius ε : ℝ) (scale : ℕ → ℝ) (n blocks horizon : ℕ)
    {α constant : ℝ} (hε : 0 < ε) (hscale : 0 < scale n)
    (hcover : horizon ≤ blocks * stableBlockLength α ν constant scale n)
    (lowerBound : ENNReal)
    (hband : ∀ i ∈ Finset.Icc (-3 : ℤ) 3,
      lowerBound ≤ iidSequenceLaw (ν.map fun x : ℝ => x / scale n)
        (endpointWindowBlockEvent radius ε ε i
          (stableBlockLength α ν constant scale n))) :
    lowerBound ^ blocks ≤
      horizontalTubeProbability (iidSequenceLaw ν) (1 / 2)
        (2 * (radius + 4 * ε) * scale n) horizon := by
  have hnormalized := horizontalTubeProbability_ge_pow_endpointWindows_of_horizon_le
    (ν.map fun x : ℝ => x / scale n) hε hε (by linarith [hε]) blocks
    (stableBlockLength α ν constant scale n) horizon hcover lowerBound hband
  have hmap := horizontalTubeProbability_map_div ν (1 / 2)
    (2 * (radius + 4 * ε) * scale n) horizon hscale
  have hwidth :
      (2 * (radius + 4 * ε) * scale n) / scale n = 2 * (radius + 4 * ε) := by
    field_simp [hscale.ne']
  rw [hwidth] at hmap
  have hnormalized' : lowerBound ^ blocks ≤
      horizontalTubeProbability (iidSequenceLaw (ν.map fun x : ℝ => x / scale n))
        (1 / 2) (2 * (radius + 4 * ε)) horizon := by
    simpa only [show radius + 3 * ε + ε = radius + 4 * ε by ring] using hnormalized
  exact hnormalized'.trans_eq hmap

/-- The stable endpoint-return estimate with the source count
`⌊horizon / blockLength⌋ + 1`.  One extra block covers the final incomplete
segment, as in Mogulskii's equation (33). -/
lemma horizontalTubeProbability_ge_pow_stableEndpointBands_of_quotientBlockCount
    (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (radius ε : ℝ) (scale : ℕ → ℝ) (n horizon : ℕ)
    {α constant : ℝ} (hε : 0 < ε) (hscale : 0 < scale n)
    (hblock : 0 < stableBlockLength α ν constant scale n)
    (lowerBound : ENNReal)
    (hband : ∀ i ∈ Finset.Icc (-3 : ℤ) 3,
      lowerBound ≤ iidSequenceLaw (ν.map fun x : ℝ => x / scale n)
        (endpointWindowBlockEvent radius ε ε i
          (stableBlockLength α ν constant scale n))) :
    lowerBound ^ (horizon / stableBlockLength α ν constant scale n + 1) ≤
      horizontalTubeProbability (iidSequenceLaw ν) (1 / 2)
        (2 * (radius + 4 * ε) * scale n) horizon := by
  let length := stableBlockLength α ν constant scale n
  have hdecomp : horizon = horizon / length * length + horizon % length := by
    simpa [Nat.mul_comm] using (Nat.div_add_mod horizon length).symm
  have hcover : horizon ≤ (horizon / length + 1) * length := by
    calc
      horizon = horizon / length * length + horizon % length := hdecomp
      _ ≤ horizon / length * length + length :=
        Nat.add_le_add_left (Nat.mod_lt horizon hblock).le _
      _ = (horizon / length + 1) * length := by simp [Nat.add_mul]
  simpa [length] using horizontalTubeProbability_ge_pow_stableEndpointBands
    ν radius ε scale n (horizon / length + 1) horizon hε hscale hcover
    lowerBound hband

end ProbabilityTheory.RandomWalk.SmallDeviation.Mogulskii.Stable.Discrete
