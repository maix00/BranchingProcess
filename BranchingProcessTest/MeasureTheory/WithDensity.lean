module

public import BranchProc.MeasureTheory.Measure.WithDensity

open BranchProc

@[expose] public section

open _root_.MeasureTheory _root_.BranchProc.MeasureTheory
open scoped _root_.ENNReal

-- Neither finiteness nor a standard Borel space is needed to transport
-- an observation's density to the information it generates.
example {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    {f : Ω → E} (hf : Measurable f) {g : E → ℝ≥0∞} (hg : Measurable g)
    {μ ν : Measure Ω} (h : ν.map f = (μ.map f).withDensity g) :
    ν.trim hf.comap_le = (μ.trim hf.comap_le).withDensity (g ∘ f) :=
  Measure.trim_comap_eq_withDensity_of_map_eq hf hg h

#print axioms BranchProc.MeasureTheory.Measure.trim_comap_eq_withDensity_of_map_eq
