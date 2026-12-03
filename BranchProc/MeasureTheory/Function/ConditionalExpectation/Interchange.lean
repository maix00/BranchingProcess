/-
Copyright (c) 2026 WANG Yiyang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: WANG Yiyang
-/
module

public import BranchProc.MeasureTheory.Function.ConditionalExpectation.NonnegativeLimit
public import Mathlib.Probability.Martingale.Convergence

namespace BranchProc

/-!
# Identification of limits from exchanged conditional projections

## Public declarations

* `BranchProc.MeasureTheory.ae_tendsto_condExp_of_iSup_eq`: native Lévy upward convergence
  identifies `E[f|F_n] → f` when `F_n` generates the ambient sigma algebra.
* `BranchProc.MeasureTheory.ae_tendsto_condExp_of_vanishing_upper_error` identifies fixed-
  variable conditional projections from a vanishing upper error, without UI.
* `BranchProc.MeasureTheory.ae_eq_limits_of_condExp_exchange`: let `F_n` generate all
  information and let `G_j` be another filtration of a finite measure. If
  nonnegative integrable `X_n→u` and `Z_j→v` almost surely, with integrable
  limits, `E[Z_j|F_n]=E[X_n|G_j]`, and the latter tends to `X_n` for each fixed
  `n`, then `u=v` almost surely. Neither sequence is assumed uniformly integrable.

This is the two conditional-Fatou and Lévy-upward argument of
Biggins–Kyprianou, *Measure change in multitype branching* (2004), Theorem 6.1,
proof in §14.2, p. 579, DOI 10.1239/aap/1086957585. It is independent of trees,
local biases and martingale definitions; those objects supply its hypotheses.
No generation of all information by `G_j` is required.
-/

@[expose] public section
namespace MeasureTheory
open _root_.MeasureTheory
open _root_.Filter
open scoped _root_.Topology
variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsFiniteMeasure μ]
set_option backward.isDefEq.respectTransparency false

/-- Native Lévy upward convergence when the filtration generates all ambient
information; the limiting conditional expectation is identified with the variable. -/
theorem ae_tendsto_condExp_of_iSup_eq
    (F : Filtration ℕ mΩ) (hF : ⨆ n, F n = mΩ)
    {f : Ω → ℝ} (hf : Integrable f μ) :
    ∀ᵐ ω ∂μ, Tendsto (fun n => μ[f | F n] ω) atTop (𝓝 (f ω)) := by
  have ht := tendsto_ae_condExp (μ := μ) (ℱ := F) f
  rw [hF] at ht
  have he := condExp_of_aestronglyMeasurable' (m := mΩ) le_rfl hf.aestronglyMeasurable hf
  filter_upwards [ht, he] with ω hω heω
  simpa only [heω] using hω

/-- A vanishing upper error identifies the limit of conditional projections.
This is the fixed-variable step in Biggins–Kyprianou (2004), Lemma 6.2.
The error needs only almost-sure convergence, not integrability or domination. -/
theorem ae_tendsto_condExp_of_vanishing_upper_error
    (G : Filtration ℕ mΩ) {f : Ω → ℝ} (hf : Integrable f μ)
    {R : ℕ → Ω → ℝ}
    (hR : ∀ᵐ ω ∂μ, Tendsto (fun j => R j ω) atTop (𝓝 0))
    (hbound : ∀ j, μ[f | G j] ≤ᵐ[μ] fun ω => f ω + R j ω) :
    ∀ᵐ ω ∂μ, Tendsto (fun j => μ[f | G j] ω) atTop (𝓝 (f ω)) := by
  have ht := tendsto_ae_condExp (μ := μ) (ℱ := G) f
  have hle : μ[f | ⨆ j, G j] ≤ᵐ[μ] f := by
    filter_upwards [ht, hR, ae_all_iff.mpr hbound] with ω hω hRω hb
    have hu := (tendsto_const_nhds (x := f ω) (f := atTop)).add hRω
    simpa only [add_zero] using le_of_tendsto_of_tendsto hω hu (Eventually.of_forall hb)
  have he : μ[f | ⨆ j, G j] =ᵐ[μ] f :=
    (integral_eq_iff_of_ae_le integrable_condExp hf hle).mp
      (integral_condExp (iSup_le fun j => G.le j))
  filter_upwards [ht, he] with ω hω heω
  simpa only [heω] using hω

/-- The two conditional-Fatou limit-identification principle of
Biggins–Kyprianou (2004), Theorem 6.1. Uniform integrability of the two
approximating sequences and exhaustion by the second filtration are unnecessary. -/
theorem ae_eq_limits_of_condExp_exchange
    (F G : Filtration ℕ mΩ) (hF : ⨆ n, F n = mΩ)
    {X Z : ℕ → Ω → ℝ} {u v : Ω → ℝ}
    (hX : ∀ n, Integrable (X n) μ) (hZ : ∀ j, Integrable (Z j) μ)
    (hu : Integrable u μ) (hv : Integrable v μ)
    (hXp : ∀ n, 0 ≤ᵐ[μ] X n) (hZp : ∀ j, 0 ≤ᵐ[μ] Z j)
    (hXu : ∀ᵐ ω ∂μ, Tendsto (fun n => X n ω) atTop (𝓝 (u ω)))
    (hZv : ∀ᵐ ω ∂μ, Tendsto (fun j => Z j ω) atTop (𝓝 (v ω)))
    (hex : ∀ n j, μ[Z j | F n] =ᵐ[μ] μ[X n | G j])
    (happrox : ∀ n, ∀ᵐ ω ∂μ,
      Tendsto (fun j => μ[X n | G j] ω) atTop (𝓝 (X n ω))) : u =ᵐ[μ] v := by
  have hvF n : μ[v | F n] ≤ᵐ[μ] X n := by
    apply condExp_le_of_nonneg_tendsto (F.le n) hZ hv hZp hZv (fun _ => Eventually.of_forall (fun _ => le_rfl))
    filter_upwards [happrox n, ae_all_iff.mpr (hex n)] with ω ht he
    exact ht.congr (fun j => (he j).symm)
  have hvu : v ≤ᵐ[μ] u := by
    filter_upwards [ae_tendsto_condExp_of_iSup_eq F hF hv, hXu,
      ae_all_iff.mpr hvF] with ω ht huω hle
    exact le_of_tendsto_of_tendsto ht huω (Eventually.of_forall hle)
  have huG j : μ[u | G j] ≤ᵐ[μ] Z j := by
    apply condExp_le_of_nonneg_tendsto (G.le j) hX hu hXp hXu (fun _ => Eventually.of_forall (fun _ => le_rfl))
    filter_upwards [ae_tendsto_condExp_of_iSup_eq F hF (hZ j),
      ae_all_iff.mpr (fun n => hex n j)] with ω ht he
    exact ht.congr he
  have hlast : μ[u | ⨆ j, G j] ≤ᵐ[μ] v := by
    filter_upwards [tendsto_ae_condExp (μ := μ) (ℱ := G) u, hZv,
      ae_all_iff.mpr huG] with ω ht hvω hle
    exact le_of_tendsto_of_tendsto ht hvω (Eventually.of_forall hle)
  have hInt := integral_mono_ae integrable_condExp hv hlast
  rw [integral_condExp (iSup_le fun j => G.le j)] at hInt
  exact ((integral_eq_iff_of_ae_le hv hu hvu).mp
    (le_antisymm (integral_mono_ae hv hu hvu) hInt)).symm

end MeasureTheory
