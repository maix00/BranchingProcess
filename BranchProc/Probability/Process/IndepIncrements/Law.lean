/-
Copyright (c) 2026 WANG Yiyang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: WANG Yiyang
-/

module

public import BranchProc.Probability.Independence.Law
public import Mathlib.Probability.Independence.Process.HasIndepIncrements.Basic

namespace BranchProc

/-!
# Independent increments under an observed probability law

## Public declarations

- `BranchProc.ProbabilityTheory.HasIndepIncrements.of_hasLaw_observation`: if `Y` has
  law `Q` and measurable observations `eₜ(Y)` agree a.s. with the coordinates
  of an independent-increment process `X`, then `eₜ` has independent increments
  under `Q`. Each evaluation may have its own null set. No regularity, moment,
  stable-law, zero-start or state-space separability premise is needed.

This transports the native finite-grid definition via the general law-based
independence equivalence. The observation space is arbitrary, not restricted
to a particular path representation.
-/

@[expose] public section

open _root_.MeasureTheory

namespace ProbabilityTheory.HasIndepIncrements
open _root_.ProbabilityTheory _root_.ProbabilityTheory.HasIndepIncrements

/-- An a.e. coordinate realization preserves independent increments under its
law. A finite grid needs only finitely many of the evaluation identities. -/
theorem of_hasLaw_observation
    {T Ω S E : Type*} [Preorder T] [MeasurableSpace Ω] [MeasurableSpace S]
    [Sub E] [MeasurableSpace E] [MeasurableSub₂ E]
    {P : Measure Ω} {Q : Measure S} {X : T → Ω → E}
    (h : HasIndepIncrements X P) {Y : Ω → S} (hY : HasLaw Y Q P)
    (e : T → S → E) (he : ∀ t, Measurable (e t))
    (hobs : ∀ t, (fun ω => e t (Y ω)) =ᵐ[P] X t) : HasIndepIncrements e Q := by
  intro n grid hg
  apply (BranchProc.ProbabilityTheory.HasLaw.iIndepFun_iff (hY := hY)
    (fun i : Fin n => fun s => e (grid i.succ) s - e (grid i.castSucc) s)
    (fun _ => (he _).sub (he _))).2
  apply (iIndepFun_congr (f := fun (i : Fin n) ω =>
    X (grid i.succ) ω - X (grid i.castSucc) ω) ?_).1 (h n grid hg)
  intro i
  filter_upwards [hobs (grid i.succ), hobs (grid i.castSucc)] with ω hs hp
  simp only [Function.comp_apply, hs, hp]

end ProbabilityTheory.HasIndepIncrements

end
