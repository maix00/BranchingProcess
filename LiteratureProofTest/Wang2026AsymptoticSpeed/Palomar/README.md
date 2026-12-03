# Original-model research entries: dependency on the mathematical development

Formal candidates are the noncentered original-model L¹ endpoint limit and
asymptotic N-selection speed. They are NOT currently claimed by this directory.
The original Lean workstream owns their mathematical proofs and weakest proved
hypotheses. Do not publish a centered result under that title or assume the
unproved raw/local-ranking full trajectory-law connection.

The centered production results used to audit the future adapters are:

- `EndpointDeviation/Endpoint/Sequence/FirstMoment/Basic.lean`,
  `tendsto_eLpNorm_one_countableRootEndpointMinimum_div_sub_of_spinalWeightTail`:
  `0 ≤ a ≤ 1`, logarithmic-cube time, weak spinal weight tail and leftmost
  positive first moment; includes the separately proved single-root case.
- `Frontier/AsymptoticSpeed/Limit/Speed.lean`: actual selected-population fixed-N
  a.s./L¹ speed and its centered logarithmic-square correction.

Both paths are relative to
`Probability/BranchingRandomWalk/Selection/NSelection/`. These results have
explicit nonempty/boundary/spine-variance and law assumptions. The future
noncentered interface must inherit the proved affine law transport, not merely
substitute constants into a centered theorem.

Place each eventual comparator project below this directory. Challenge imports
only approved base libraries and spells out the actual random model; Solution
reuses production mathematics. A source-specific historical argument remains in
sibling literature modules, independently audited. Formalization contributors,
original academic authors, AI assistance and review status must be separately
recorded from evidence; no external review or authorization is inferred.

Current blockers: final original-model public theorems and adapters; complete
submodule-free check/CI migration; whole-source module-system compliance;
official Linux sandbox verification and metadata schema validation. The local
Mogulskii1974/Palomar fixture tests the mechanics only and is not a formal target.
