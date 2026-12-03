module

public import BranchProc.Topology.Cadlag.Skorokhod.Evaluation.Basic

open BranchProc

@[expose] public section

example {E : Type*} [MetricSpace E] (f : CadlagPath unitInterval E)
    (t : unitInterval) (hf : ContinuousAt f t) :
    ContinuousAt (fun g : CadlagPath unitInterval E => g t) f :=
  Skorokhod.continuousAt_apply_of_continuousAt f t hf

#print axioms BranchProc.Skorokhod.continuousAt_apply_of_continuousAt
