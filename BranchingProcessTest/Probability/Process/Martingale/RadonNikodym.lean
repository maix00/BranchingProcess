import Probability.Process.Martingale.RadonNikodym
import Mathlib.MeasureTheory.Measure.Dirac.Basic

open MeasureTheory
open scoped ENNReal

-- The density martingale accepts arbitrary preordered times, a finite
-- changed measure, and only a sigma-finite base filtration.
example {Ω T : Type*} [MeasurableSpace Ω] [Preorder T]
    (μ ν : Measure Ω) [IsFiniteMeasure ν] (ℱ : Filtration T ‹MeasurableSpace Ω›)
    [SigmaFiniteFiltration μ ℱ]
    (hac : ∀ t, ν.trim (ℱ.le t) ≪ μ.trim (ℱ.le t)) :
    Martingale (fun t ω =>
      ((ν.trim (ℱ.le t)).rnDeriv (μ.trim (ℱ.le t)) ω).toReal) ℱ μ :=
  martingale_rnDeriv_trim hac

-- Global AC gives UI without requiring that the filtration generate the
-- ambient sigma-algebra, and the index need not be discrete time.
example {Ω T : Type*} [MeasurableSpace Ω] [Preorder T]
    (μ ν : Measure Ω) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (ℱ : Filtration T ‹MeasurableSpace Ω›) (hac : ν ≪ μ) :
    UniformIntegrable (fun t ω =>
      ((ν.trim (ℱ.le t)).rnDeriv (μ.trim (ℱ.le t)) ω).toReal) 1 μ :=
  uniformIntegrable_rnDeriv_trim hac

-- Two globally singular measures still give a density martingale on a
-- coarse filtration. Thus the core result cannot use global AC implicitly.
private lemma coarse_trims_eq (n : ℕ) :
    (Measure.dirac true).trim ((⊥ : Filtration ℕ (⊤ : MeasurableSpace Bool)).le n) =
    (Measure.dirac false).trim ((⊥ : Filtration ℕ (⊤ : MeasurableSpace Bool)).le n) := by
  set_option backward.isDefEq.respectTransparency false in
    apply @Measure.ext Bool (⊥ : MeasurableSpace Bool)
  intro A hA
  change MeasurableSet[⊥] A at hA
  rcases MeasurableSpace.measurableSet_bot_iff.mp hA with rfl | rfl
  · exact measure_empty.trans measure_empty.symm
  · calc
      _ = (Measure.dirac true : @Measure Bool ⊤) Set.univ :=
        trim_measurableSet_eq _ MeasurableSet.univ
      _ = (Measure.dirac false : @Measure Bool ⊤) Set.univ := by simp only [measure_univ]
      _ = _ := (trim_measurableSet_eq _ MeasurableSet.univ).symm

example :
    Martingale (fun n ω =>
      (((Measure.dirac true).trim ((⊥ : Filtration ℕ (⊤ : MeasurableSpace Bool)).le n)).rnDeriv
        ((Measure.dirac false).trim ((⊥ : Filtration ℕ (⊤ : MeasurableSpace Bool)).le n)) ω).toReal)
      (⊥ : Filtration ℕ (⊤ : MeasurableSpace Bool)) (Measure.dirac false) ∧
      ¬(Measure.dirac true : Measure Bool) ≪ Measure.dirac false := by
  constructor
  · apply martingale_rnDeriv_trim
    intro n
    rw [coarse_trims_eq]
  · intro h
    have hz := h (s := {true}) (by simp)
    simp at hz

-- The global criterion neither assumes probability normalization nor
-- introduces an independent measure or a custom uniform-integrability notion.
example {Ω : Type*} [MeasurableSpace Ω] (μ ν : Measure Ω)
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] (ℱ : Filtration ℕ ‹MeasurableSpace Ω›)
    (hgenerate : ⨆ n, ℱ n = ‹MeasurableSpace Ω›)
    (hac : ∀ n, ν.trim (ℱ.le n) ≪ μ.trim (ℱ.le n)) :
    UniformIntegrable (fun n ω =>
      ((ν.trim (ℱ.le n)).rnDeriv (μ.trim (ℱ.le n)) ω).toReal) 1 μ ↔ ν ≪ μ :=
  uniformIntegrable_rnDeriv_trim_iff hgenerate hac

#print axioms MeasureTheory.martingale_rnDeriv_trim
#print axioms MeasureTheory.eLpNorm_rnDeriv_trim
#print axioms MeasureTheory.uniformIntegrable_rnDeriv_trim
#print axioms MeasureTheory.ae_tendsto_rnDeriv_trim
#print axioms MeasureTheory.tendsto_rnDeriv_trim_of_absolutelyContinuous
#print axioms MeasureTheory.withDensity_limitProcess_rnDeriv_trim
#print axioms MeasureTheory.uniformIntegrable_rnDeriv_trim_iff
