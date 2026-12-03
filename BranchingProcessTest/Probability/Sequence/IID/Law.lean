module

public import BranchProc.Probability.Sequence.IID.Law

open BranchProc

@[expose] public section

open _root_.MeasureTheory _root_.ProbabilityTheory _root_.BranchProc.ProbabilityTheory

example {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    {P : Measure Ω} {ν : Measure E} {coordinate : ℕ → Ω → E}
    (hindep : iIndepFun coordinate P)
    (hmeasurable : ∀ n, Measurable (coordinate n))
    (hlaw : ∀ n, HasLaw (coordinate n) ν P) :
    HasLaw (fun ω n => coordinate n ω) (iidSequenceLaw ν) P :=
  BranchProc.ProbabilityTheory.iIndepFun.hasLaw_iidSequenceLaw (hindep := hindep) hmeasurable hlaw

example {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    {P : Measure Ω} {ν : Measure E} {coordinate : ℕ → Ω → E}
    (hindep : iIndepFun coordinate P)
    (hmeasurable : ∀ n, Measurable (coordinate n))
    (hlaw : ∀ n, HasLaw (coordinate n) ν P)
    (s : Set (ℕ → E)) (hs : MeasurableSet s) :
    P {ω | (fun n => coordinate n ω) ∈ s} = iidSequenceLaw ν s := by
  exact (BranchProc.ProbabilityTheory.iIndepFun.hasLaw_iidSequenceLaw (hindep := hindep) hmeasurable hlaw).measure_eq hs

#print axioms BranchProc.ProbabilityTheory.iIndepFun.hasLaw_iidSequenceLaw
