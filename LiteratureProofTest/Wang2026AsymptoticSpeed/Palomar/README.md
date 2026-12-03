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

Current blockers: final original-model public theorems and adapters, the
coordinated module/declaration migration, and official Linux-sandboxed
verification. Fixed Git dependencies, module-system source compliance and the
local pipeline fixture are implemented and have passed local validation. The local
Mogulskii1974/Palomar fixture tests the mechanics only and is not a formal target.

## Statement review before creating formal candidates

The intended original-model endpoint statement uses positive affine scaling
`Y = β (X - v*)`, with `β > 0`. For deterministic `0 ≤ a ≤ 1`,
`m_N = floor(N^a)` zero-position roots and `H_N / log(N)^3 → t > 0`, the
quantity to compare is
`(M(N,H_N) - v* H_N) / log N`; its proposed limit is
`(-a + (π²/2) σ_Y² t) / β`. This is an endpoint L¹ limit for every such
horizon sequence, not a supremum over time or functional L¹ path convergence.
The proposed speed correction is
`log(N)^2 (v_N - v*) → π² σ_Y² / (2β)`.
These are specifications to check against the eventual Lean signatures, not
claims that the original-model adapters have already been proved.

Keep the generic fixed-N speed statement separate from the critical tangent
conditions needed for the precise correction. Do not require a neighborhood of
exponential moments or differentiability of log-Laplace merely for readable
notation. Identify each raw-law tail/first-moment premise with its actual affine
image; do not state a centered law as if it were the raw displacement law.
If initial positions are random, state the actual independence and integrability
premises proved by Lean; deterministic-initial-cloud results do not justify
unrestricted random-initial L¹ convergence.

A self-contained Challenge must describe the actual N-selection dynamics. In
particular, a candidate-count description must count every present child of each
parent, retain multiplicities and permit countably infinite offspring. Reading
only the first N raw slots is a different model. Marginal one-cut counts alone
are insufficient to identify a whole transition distribution: use either the
pathwise selection identity given the common offspring noise, or the proved
joint conditional transition law. Preserve the source's adaptation/independence
conditions. No independence between different capacities N is needed for an
endpoint L¹ law transfer. The production raw/ranked trajectory-law bridge,
not a newly assumed equality of those laws, must justify the final adapter.
