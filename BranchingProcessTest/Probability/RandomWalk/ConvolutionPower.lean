module

public import BranchProc.MeasureTheory.Measure.Convolution.Power

open BranchProc

@[expose] public section

open _root_.MeasureTheory _root_.BranchProc.MeasureTheory

#check MeasureTheory.Measure.convPower
#check MeasureTheory.Measure.convPower_zero
#check MeasureTheory.Measure.convPower_succ
example {E : Type*} [AddMonoid E] [MeasurableSpace E]
    (μ : Measure E) [SFinite μ] (n : ℕ) :
    SFinite (BranchProc.MeasureTheory.Measure.convPower (μ := μ) n) := inferInstance

example {E : Type*} [AddMonoid E] [MeasurableSpace E]
    (μ : Measure E) [IsProbabilityMeasure μ] (n : ℕ) :
    IsProbabilityMeasure (BranchProc.MeasureTheory.Measure.convPower (μ := μ) n) :=
  MeasureTheory.Measure.isProbabilityMeasure_convPower μ n
