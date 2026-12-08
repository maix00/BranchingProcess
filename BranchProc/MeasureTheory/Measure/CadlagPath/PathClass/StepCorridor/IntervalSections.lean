/-
Copyright (c) 2026 WANG Yiyang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: WANG Yiyang
-/

module

public import BranchProc.MeasureTheory.Measure.CadlagPath.PathClass.StepCorridor.ContinuousBoundary
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import BranchProc.Topology.ContinuousMap.Corridor.Partition

namespace BranchProc

/-!
# Continuous corridor sections and energy

## Public declarations

- `intervalSection`: linear parameterization of a subinterval.
- `continuous_intervalSection`: joint continuity of the parameterization.
- `corridorSection`: restriction of a continuous boundary to a subinterval.
- `continuous_corridorSectionEnergy`: energy jointly continuous in endpoints.
- `eventually_corridorSection_uniform`: endpoint convergence yields uniform convergence.
- `intervalSection_projIcc_grid`: exact integer-grid parameterization.
- `corridorSectionEnergy_mul_length_eq_intervalIntegral`: change of variables for section energy.
- `continuousAt_continuousBoundaryRealEnergy_inner`: continuity of inward boundary shifts.
- `exists_inner_corridorSection`, `eventually_inner_corridor_grid_subset`: inner section approximation and integer inclusion.
- `exists_integrated_corridorBounds`: continuous boundaries determined by positive width and integrated reciprocal-square density.
-/

@[expose] public section
open _root_.Filter _root_.MeasureTheory
open scoped _root_.Topology
namespace Skorokhod.PathClass.StepCorridor

def intervalSection (u v s : unitInterval) : unitInterval :=
  ⟨(1 - (s : ℝ)) * (u : ℝ) + (s : ℝ) * (v : ℝ), by
    have hs0 := s.property.1
    have hs1 := s.property.2
    have hu0 := u.property.1
    have hu1 := u.property.2
    have hv0 := v.property.1
    have hv1 := v.property.2
    constructor
    · positivity
    · nlinarith [mul_nonneg (sub_nonneg.mpr hs1) (sub_nonneg.mpr hu1),
        mul_nonneg hs0 (sub_nonneg.mpr hv1)]⟩

theorem continuous_intervalSection :
    Continuous (fun p : (unitInterval × unitInterval) × unitInterval =>
      intervalSection p.1.1 p.1.2 p.2) := by
  apply Continuous.subtype_mk
  change Continuous (fun p : (unitInterval × unitInterval) × unitInterval =>
    (1 - (p.2 : ℝ)) * (p.1.1 : ℝ) + (p.2 : ℝ) * (p.1.2 : ℝ))
  fun_prop

def corridorSection (f : C(unitInterval, ℝ)) (u v : unitInterval) : C(unitInterval, ℝ) :=
  ⟨fun s => f (intervalSection u v s),
    f.continuous.comp (continuous_intervalSection.comp ((continuous_const (y := (u, v))).prodMk continuous_id))⟩

theorem continuous_corridorSectionEnergy (α : ℝ) (lower upper : C(unitInterval, ℝ))
    (hw : ∀ t, lower t < upper t) :
    Continuous (fun p : unitInterval × unitInterval =>
      continuousBoundaryRealEnergy α (corridorSection lower p.1 p.2)
        (corridorSection upper p.1 p.2)) := by
  have hc : Continuous (fun p : (unitInterval × unitInterval) × unitInterval =>
    ((upper (intervalSection p.1.1 p.1.2 p.2)) -
    (lower (intervalSection p.1.1 p.1.2 p.2))) ^ (-α)) :=
    ((upper.continuous.comp continuous_intervalSection).sub
      (lower.continuous.comp continuous_intervalSection)).rpow_const
      (fun p => Or.inl (sub_pos.mpr (hw _)).ne')
  simpa only [continuousBoundaryRealEnergy, continuousBoundaryDensity, corridorSection,
    ContinuousMap.coe_mk, Measure.restrict_univ] using
      (continuous_parametric_integral_of_continuous hc isCompact_univ)

theorem eventually_corridorSection_uniform (f : C(unitInterval, ℝ))
    {u v : ℕ → unitInterval} {U V : unitInterval}
    (hu : Tendsto u atTop (𝓝 U)) (hv : Tendsto v atTop (𝓝 V))
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ s, |corridorSection f (u n) (v n) s - corridorSection f U V s| < ε := by
  have huc := Metric.uniformContinuous_iff.mp
    (isCompact_univ.uniformContinuousOn_of_continuous f.continuous.continuousOn
      |> uniformContinuousOn_univ.mp)
  obtain ⟨δ, hδ, hf⟩ := huc ε hε
  filter_upwards [Metric.tendsto_nhds.mp hu (δ/2) (by positivity),
    Metric.tendsto_nhds.mp hv (δ/2) (by positivity)] with n hn hm
  intro s
  change |f (intervalSection (u n) (v n) s) - f (intervalSection U V s)| < ε
  rw [← Real.dist_eq]
  apply hf
  change dist ((intervalSection (u n) (v n) s : unitInterval) : ℝ)
    ((intervalSection U V s : unitInterval) : ℝ) < δ
  rw [Real.dist_eq]
  change |(1 - (s:ℝ))*(u n:ℝ)+(s:ℝ)*(v n:ℝ) -
    ((1-(s:ℝ))*(U:ℝ)+(s:ℝ)*(V:ℝ))| < δ
  rw [show (1 - (s:ℝ))*(u n:ℝ)+(s:ℝ)*(v n:ℝ) -
      ((1-(s:ℝ))*(U:ℝ)+(s:ℝ)*(V:ℝ)) =
      (1-(s:ℝ))*((u n:ℝ)-(U:ℝ))+(s:ℝ)*((v n:ℝ)-(V:ℝ)) by ring]
  have hn' : |(u n:ℝ)-(U:ℝ)| < δ/2 := by simpa only [Subtype.dist_eq, Real.dist_eq] using hn
  have hm' : |(v n:ℝ)-(V:ℝ)| < δ/2 := by simpa only [Subtype.dist_eq, Real.dist_eq] using hm
  calc
    _ ≤ |(1-(s:ℝ))*((u n:ℝ)-(U:ℝ))|+|(s:ℝ)*((v n:ℝ)-(V:ℝ))| := abs_add_le _ _
    _ ≤ |(u n:ℝ)-(U:ℝ)|+|(v n:ℝ)-(V:ℝ)| := by
      simp only [abs_mul, abs_of_nonneg (sub_nonneg.mpr s.property.2), abs_of_nonneg s.property.1]
      apply add_le_add
      · exact mul_le_of_le_one_left (abs_nonneg _) (by linarith [s.property.1])
      · exact mul_le_of_le_one_left (abs_nonneg _) s.property.2
    _ < δ := by linarith

theorem intervalSection_projIcc_grid {n i j k : ℕ}
    (hn : 0 < n) (hij : i ≤ j) (hjn : j ≤ n) (hk : k ≤ j-i) :
    intervalSection (Set.projIcc 0 1 zero_le_one ((i:ℝ)/n))
      (Set.projIcc 0 1 zero_le_one ((j:ℝ)/n))
      (Set.projIcc 0 1 zero_le_one ((k:ℝ)/(j-i:ℕ))) =
      Set.projIcc 0 1 zero_le_one (((i+k:ℕ):ℝ)/n) := by
  have hmem (a b : ℕ) (h : a ≤ b) : (a:ℝ)/b ∈ Set.Icc (0:ℝ) 1 := by
    constructor
    · positivity
    · by_cases hb : b = 0
      · simp [hb]
      · exact (div_le_one (by exact_mod_cast Nat.pos_of_ne_zero hb)).mpr (by exact_mod_cast h)
  apply Subtype.ext
  change (1 - ((Set.projIcc 0 1 zero_le_one ((k:ℝ)/(j-i:ℕ)) : unitInterval):ℝ)) *
    ((Set.projIcc 0 1 zero_le_one ((i:ℝ)/n) : unitInterval):ℝ) +
    ((Set.projIcc 0 1 zero_le_one ((k:ℝ)/(j-i:ℕ)) : unitInterval):ℝ) *
    ((Set.projIcc 0 1 zero_le_one ((j:ℝ)/n) : unitInterval):ℝ) =
    ((Set.projIcc 0 1 zero_le_one (((i+k:ℕ):ℝ)/n) : unitInterval):ℝ)
  rw [Set.projIcc_of_mem zero_le_one (hmem k (j-i) hk),
    Set.projIcc_of_mem zero_le_one (hmem i n (hij.trans hjn)),
    Set.projIcc_of_mem zero_le_one (hmem j n hjn),
    Set.projIcc_of_mem zero_le_one (hmem (i+k) n (by omega))]
  by_cases h : i = j
  · have hk0 : k = 0 := by omega
    simp [h, hk0]
  · have hn' : (n:ℝ) ≠ 0 := by exact_mod_cast hn.ne'
    have hd : ((j:ℝ)-(i:ℝ)) ≠ 0 := by
      exact sub_ne_zero.mpr (by exact_mod_cast Ne.symm h)
    push_cast [Nat.cast_sub hij]
    field_simp
    ring

theorem corridorSectionEnergy_mul_length_eq_intervalIntegral
    (α : ℝ) (lower upper : C(unitInterval, ℝ)) (u v : unitInterval) :
    ((v : ℝ) - u) * continuousBoundaryRealEnergy α (corridorSection lower u v)
      (corridorSection upper u v) =
    ∫ x in (u : ℝ)..(v : ℝ),
      continuousBoundaryDensity α lower upper (Set.projIcc 0 1 zero_le_one x) := by
  let f : ℝ → ℝ := fun x => continuousBoundaryDensity α lower upper (Set.projIcc 0 1 zero_le_one x)
  let c : ℝ := (v : ℝ) - u
  let d : ℝ := u
  have heq : (∫ x in (0 : ℝ)..1, f (d + c * x)) =
      continuousBoundaryRealEnergy α (corridorSection lower u v) (corridorSection upper u v) := by
    rw [intervalIntegral.integral_of_le zero_le_one, ← integral_Icc_eq_integral_Ioc,
      ← integral_subtype measurableSet_Icc (fun x => f (d + c * x))]
    unfold continuousBoundaryRealEnergy
    congr 1
    funext t
    have hpt : d + c * (t : ℝ) = (intervalSection u v t : ℝ) := by
      change (u : ℝ) + ((v : ℝ) - u) * (t : ℝ) =
        (1 - (t : ℝ)) * (u : ℝ) + (t : ℝ) * (v : ℝ)
      ring
    simp only [f, hpt, Set.projIcc_of_mem zero_le_one (intervalSection u v t).property,
      continuousBoundaryDensity, corridorSection, ContinuousMap.coe_mk]
  change c * _ = ∫ x in (u : ℝ)..(v : ℝ), f x
  rw [← heq]
  have h := intervalIntegral.smul_integral_comp_add_mul f (a := (0 : ℝ)) (b := 1) c d
  simp [c, d, smul_eq_mul] at h ⊢
  exact h

theorem exists_integrated_corridorBounds (h : C(unitInterval, ℝ)) (hh : ∀ t, 0 < h t)
    (b C : ℝ) :
    ∃ lower upper : C(unitInterval, ℝ),
      (∀ t, lower t < upper t) ∧
      (∀ t, upper t - lower t = h t) ∧
      lower 0 = b ∧ upper 0 = b + h 0 ∧
      (∀ t : unitInterval, lower t = b + C *
        (∫ s in (0:ℝ)..(t:ℝ), continuousBoundaryDensity 2 lower upper
          (Set.projIcc 0 1 zero_le_one s))) := by
  let density : ℝ → ℝ := fun s => h (Set.projIcc 0 1 zero_le_one s) ^ (-(2:ℝ))
  have hd : Continuous density := (h.continuous.comp continuous_projIcc).rpow_const
    (fun s => Or.inl (hh _).ne')
  let F : ℝ → ℝ := fun t => ∫ s in (0:ℝ)..t, density s
  have hF : Continuous F := intervalIntegral.continuous_primitive
    (fun a b => hd.intervalIntegrable a b) 0
  let l : C(unitInterval,ℝ) := ⟨fun t => b+C*F t,
    continuous_const.add (continuous_const.mul (hF.comp continuous_subtype_val))⟩
  let u : C(unitInterval,ℝ) := l+h
  have hw (t : unitInterval) : u t-l t = h t := by
    simp [u]
  refine ⟨l,u,fun t => sub_pos.mp (by rw [hw]; exact hh t), hw, ?_, ?_, ?_⟩
  · change b + C * F 0 = b
    simp [F]
  · change b + C * F 0 + h 0 = b + h 0
    simp [F]
  · intro t
    change b+C*F t = _
    congr 2
    unfold F
    apply intervalIntegral.integral_congr
    intro x _
    change h (Set.projIcc 0 1 zero_le_one x) ^ (-(2:ℝ)) =
      (u (Set.projIcc 0 1 zero_le_one x) - l (Set.projIcc 0 1 zero_le_one x)) ^ (-(2:ℝ))
    rw [hw]



/-- The energy of an inner corridor converges to that of the original corridor. -/
theorem continuousAt_continuousBoundaryRealEnergy_inner
    (α : ℝ) (lower upper : C(unitInterval, ℝ))
    (hw : ∀ s, lower s < upper s) :
    ContinuousAt (fun ε : ℝ => continuousBoundaryRealEnergy α
      (lower + ContinuousMap.const unitInterval ε)
      (upper + ContinuousMap.const unitInterval (-ε))) 0 := by
  have h := (continuousAt_continuousBoundaryRealEnergy_shift α lower upper hw).comp_of_eq
      (show ContinuousAt (fun ε : ℝ => -2 * ε) 0 by fun_prop) (by ring : -2 * (0 : ℝ) = 0)
  have heq : (fun ε : ℝ => continuousBoundaryRealEnergy α
      (lower + ContinuousMap.const unitInterval ε)
      (upper + ContinuousMap.const unitInterval (-ε))) =
      (fun ε : ℝ => continuousBoundaryRealEnergy α lower
        (upper + ContinuousMap.const unitInterval (-2 * ε))) := by
    funext ε
    simp only [continuousBoundaryRealEnergy, continuousBoundaryDensity, ContinuousMap.add_apply,
      ContinuousMap.const_apply]
    congr 1
    funext s
    congr 1
    ring
  rw [heq]
  exact h
/-- Select an inner section with arbitrarily close reciprocal-width energy,
strictly preserving its start and endpoint, and lying inside nearby sections.
Uses the existing interval-section parameterization. -/
theorem exists_inner_corridorSection
    (α : ℝ) (lower upper : C(unitInterval, ℝ)) (hw : ∀ s, lower s < upper s)
    {v : unitInterval} (q : ℕ → unitInterval) (hq : Tendsto q atTop (𝓝 v))
    {terminal : ℝ} (hl : lower ⊥ < 0) (hu : 0 < upper ⊥)
    (htl : lower v < terminal) (htu : terminal < upper v)
    {η : ℝ} (hη : 0 < η) :
    ∃ ε > 0,
      let l := corridorSection lower ⊥ v + ContinuousMap.const unitInterval ε
      let u := corridorSection upper ⊥ v + ContinuousMap.const unitInterval (-ε)
      (∀ s, l s < u s) ∧ l ⊥ < 0 ∧ 0 < u ⊥ ∧
      l ⊤ < terminal ∧ terminal < u ⊤ ∧
      |continuousBoundaryRealEnergy α l u -
        continuousBoundaryRealEnergy α (corridorSection lower ⊥ v)
          (corridorSection upper ⊥ v)| < η ∧
      (∀ᶠ n in atTop, ∀ s : unitInterval,
        Set.Icc (l s) (u s) ⊆
          Set.Icc (corridorSection lower ⊥ (q n) s)
            (corridorSection upper ⊥ (q n) s)) := by
  let L := corridorSection lower ⊥ v
  let U := corridorSection upper ⊥ v
  have hW (s : unitInterval) : L s < U s := hw (intervalSection ⊥ v s)
  have hbot : intervalSection ⊥ v ⊥ = (⊥ : unitInterval) := by ext; simp [intervalSection]
  have htop : intervalSection ⊥ v ⊤ = v := by ext; simp [intervalSection]
  have hLb : L ⊥ < 0 := by change lower (intervalSection ⊥ v ⊥) < 0; rw [hbot]; exact hl
  have hUb : 0 < U ⊥ := by change 0 < upper (intervalSection ⊥ v ⊥); rw [hbot]; exact hu
  have hLt : L ⊤ < terminal := by change lower (intervalSection ⊥ v ⊤) < terminal; rw [htop]; exact htl
  have hUt : terminal < U ⊤ := by change terminal < upper (intervalSection ⊥ v ⊤); rw [htop]; exact htu
  obtain ⟨ε₀, hε₀, hwidth, -⟩ := ContinuousMap.exists_uniformCorridor_partition_margin
    L U hW hLb le_rfl hUb hLt hUt
  let E := fun ε : ℝ => continuousBoundaryRealEnergy α
    (L + ContinuousMap.const unitInterval ε) (U + ContinuousMap.const unitInterval (-ε))
  have hE : ContinuousAt E 0 := continuousAt_continuousBoundaryRealEnergy_inner α L U hW
  have hE0 : E 0 = continuousBoundaryRealEnergy α L U := by
    simp [E, show ContinuousMap.const unitInterval (0 : ℝ) = 0 by ext; simp]
  have hnear : ∀ᶠ ε : ℝ in 𝓝 0,
      ε < ε₀ ∧ ε < -L ⊥ ∧ ε < U ⊥ ∧
      ε < terminal - L ⊤ ∧ ε < U ⊤ - terminal ∧
      |E ε - continuousBoundaryRealEnergy α L U| < η := by
    have hm := hE.tendsto.eventually (Metric.ball_mem_nhds (E 0) hη)
    filter_upwards [gt_mem_nhds hε₀, gt_mem_nhds (neg_pos.mpr hLb),
      gt_mem_nhds hUb, gt_mem_nhds (sub_pos.mpr hLt),
      gt_mem_nhds (sub_pos.mpr hUt), hm] with ε h₁ h₂ h₃ h₄ h₅ h₆
    exact ⟨h₁,h₂,h₃,h₄,h₅,by simpa [Metric.mem_ball, Real.dist_eq, hE0] using h₆⟩
  obtain ⟨ε,hε,hε₁,hε₂,hε₃,hε₄,hε₅,hεE⟩ := hnear.exists_gt
  refine ⟨ε,hε,?_,?_,?_,?_,?_,hεE,?_⟩
  · intro s
    simp only [ContinuousMap.add_apply, ContinuousMap.const_apply]
    linarith [hwidth s]
  · simp only [ContinuousMap.add_apply, ContinuousMap.const_apply]; linarith
  · simp only [ContinuousMap.add_apply, ContinuousMap.const_apply]; linarith
  · simp only [ContinuousMap.add_apply, ContinuousMap.const_apply]; linarith
  · simp only [ContinuousMap.add_apply, ContinuousMap.const_apply]; linarith
  have hzero : Tendsto (fun _ : ℕ => (⊥ : unitInterval)) atTop (𝓝 ⊥) := tendsto_const_nhds
  filter_upwards [eventually_corridorSection_uniform lower hzero hq ε hε,
    eventually_corridorSection_uniform upper hzero hq ε hε] with n hln hun
  intro s x hx
  have hlow := (abs_lt.mp (hln s)).2
  have hupp := (abs_lt.mp (hun s)).1
  change L s + ε ≤ x ∧ x ≤ U s + (-ε) at hx
  change corridorSection lower ⊥ (q n) s ≤ x ∧ x ≤ corridorSection upper ⊥ (q n) s
  exact ⟨by linarith [hx.1], by linarith [hx.2]⟩

/-- Inclusion of rescaled corridors at the actual integer generations. -/
theorem eventually_inner_corridor_grid_subset
    (lower upper l u : C(unitInterval, ℝ)) (reference horizon : ℕ → ℕ)
    (href : Tendsto reference atTop atTop)
    (hh : ∀ᶠ n in atTop, horizon n ≤ reference n)
    (hin : ∀ᶠ n in atTop, ∀ s : unitInterval,
      Set.Icc (l s) (u s) ⊆
        Set.Icc (corridorSection lower ⊥
          (Set.projIcc 0 1 zero_le_one ((horizon n : ℝ) / reference n)) s)
          (corridorSection upper ⊥
          (Set.projIcc 0 1 zero_le_one ((horizon n : ℝ) / reference n)) s)) :
    ∀ᶠ n in atTop, ∀ k ≤ horizon n,
      Set.Icc (l (Set.projIcc 0 1 zero_le_one ((k : ℝ) / horizon n)))
        (u (Set.projIcc 0 1 zero_le_one ((k : ℝ) / horizon n))) ⊆
      Set.Icc (lower (Set.projIcc 0 1 zero_le_one ((k : ℝ) / reference n)))
        (upper (Set.projIcc 0 1 zero_le_one ((k : ℝ) / reference n))) := by
  filter_upwards [href.eventually (eventually_gt_atTop 0), hh, hin] with n hn hhn h
  intro k hk
  have hg := intervalSection_projIcc_grid (n := reference n) (i := 0)
    (j := horizon n) (k := k) hn (Nat.zero_le _) hhn (by simpa using hk)
  have hz : Set.projIcc 0 1 zero_le_one (((0 : ℕ) : ℝ) / reference n) =
      (⊥ : unitInterval) := by ext; simp
  rw [hz] at hg
  simp only [Nat.sub_zero, Nat.zero_add] at hg
  simpa only [corridorSection, ContinuousMap.coe_mk, hg] using h
    (Set.projIcc 0 1 zero_le_one ((k : ℝ) / horizon n))

end Skorokhod.PathClass.StepCorridor

end
