# Optional-line compensation and conditional finite-generation mass

Audit updated: 2026-12-01. Pinned Mathlib:
`26573066084e6e2aa8526ea358bc43b66d96f970`.

## Sources and current scope

J. D. Biggins and A. E. Kyprianou, *Measure change in multitype branching*,
*Advances in Applied Probability* 36 (2004), 544–581,
[DOI](https://doi.org/10.1239/aap/1086957585),
[published author PDF](https://warwick.ac.uk/fac/sci/statistics/staff/academic-research/kyprianou/BK2004.pdf),
§14, Lemma 14.1, pp. 577–578; Lemma 14.2, p. 578; Lemma 14.3,
pp. 578–579; Lemma 14.4, p. 579. The published text of Lemma 14.2 explicitly allows non-simple
optional lines. Its proof partitions generation `n` into subtrees rooted on
`L∧n` before taking conditional expectations.

Zhan Shi, *Branching Random Walks*, LNM 2151 (2015), §4.5, proof of Theorem 4.3,
(4.12)–(4.13), [DOI](https://doi.org/10.1007/978-3-319-25372-5), supplies the
fixed-address spine density and ordinary off-spine reproduction argument.
P. Jagers, *General branching processes as Markov fields* (1989), Theorem 4.14,
[DOI](https://doi.org/10.1016/0304-4149(89)90075-6), supplies the optional-line
strong branching framework already implemented by `State.StrongBranching`.

| Result | Production entry and exact boundary |
| --- | --- |
| Full outside-subtree fixed-address density | `LocalBias/Density/Complement.lean`: `pathKernel_complement_fixedAddress` identifies the actual selected-address complement-observation law as the original complement law with density `R_u`; `lintegral_fixedAddress_outside` permits every nonnegative payoff in that full singleton-line past. |
| Arbitrary optional-line many-to-one | `LocalBias/StoppingLine/Optional.lean`: `lintegral_optionalLinePayoff_eq` permits nonnegative payoffs measurable in all of `F_L`. |
| Arbitrary optional-line entrance probability | `lintegral_optionalMass_eq`: `E[W_L] = P_bias(spineHit L)`, and the expected mass is at most one, with equality exactly for almost-sure entrance. The source's simplicity restriction is removed. |
| Conditional continuation normalization | `LocalBias/StoppingLine/Conditional.lean`: `E[∑_(u∈L) R_u W_(m_u)(T_u) ∣ F_L] = ∑_(u∈L) R_u`, with stopped-observable random continuation depths. |
| Finite-generation total mass | `LocalBias/StoppingLine/FiniteGeneration.lean`: `condLExp_totalWeight` proves `E[W_n ∣ F_L] = W_(L∧n)`, including the unexited remainder. The cut is the existing `RootIndexed.Line.truncate`, and its mass is the existing `StoppingLine.mass`. |
| Generation martingale | `LocalBias/StoppingLine/Martingale.lean`: generation-observable random-line membership gives a mean-one nonnegative frozen-mass martingale and an a.s. limit. This statement retains generation observability; an arbitrary optional line need not give a generation-adapted process. |

The original law is a Markov offspring-state kernel on any measurable state
space; child slots are countable with measurable singletons. Local bias is the
existing family-dependent `r(s,ξ,i)` with measurable unit expected sum and
eligible-child support. The original-to-biased identities start at a specified
eligible root. No harmonic function, offspring moment, standard Borel state
space, coverage, bounded line, uniform integrability or global absolute
continuity is assumed. General coefficient continuation interfaces separately
allow arbitrary jointly distributed roots, with explicit nonzero-coefficient
support. These are different scopes, not an implicit extension to arbitrary
initial laws of the single-root density theorem.

## Why full outside information removes simplicity

At a fixed address `u` of depth `n`, `State.complementObservation` records the
history through `n` and every complete other subtree of that generation.
`State.linePast_singleton_eq_comap_complementObservation` identifies this
sigma algebra exactly with the past of the singleton cut `{u}`.

`Density.Complement` applies the existing complete-descendant joint-law theorem.
On the selected-address event, all other current nodes are normal; their
complete erased subtrees have product law `⊗ P_(current state)`. Integrating
those subtrees reduces the test to the existing finite-history fixed-address
induction `lintegral_partialTraj_fixedAddress`. The ancestral factor is unchanged.
There is no second tree construction or density induction.

For any optional `L`, stopped information localizes on `{u∈L}` into that
singleton's complete past. The generic measurable operation is
`Tree.IsOptionalLine.measurable_censored_subset`. Apply the outside density to
that censored payoff, then sum over addresses. The deterministic shared
`StoppingLine.tsum_spineHit_indicator` uses only the antichain and single-ray
properties to identify the indicator of entrance. No default child or finite
entrance time is chosen.

The old generation-observable node and random-line formulas remain useful:
they do not require optionality at all, and active sets need not be antichains.
These hypotheses are not silently identified with arbitrary optionality.
Both interfaces derive their probabilistic step from the same fixed-address
induction, rather than repeating a branching-expectation proof.

## Finite-generation conditional decomposition

With `A = {u∈L : |u|<n}`, the deterministic identity is

`W_n = ∑_(u∈A) R_u W_(n−|u|)(T_u) + U_n`,

where `U_n` is the existing generation weight on addresses with no strict
ancestor in `L`. `Weight/Concatenation.lean` publicly proves the reusable
multiplicative identity `R_(u++v)=R_u R_v(T_u)` without division, positivity,
finite-factor or probability hypotheses. Reindexing over the existing
combinatorial cut and its descendants proves the displayed partition.
The theorem-specific finite-depth algebra stays internal in
`StoppingLine/Lemmas/Truncation.lean`, imported with `import all` only by its
entry. There is no second stopped-mass definition.

`Tree.IsOptionalLine.measurable_censored_no_strict_ancestor` proves that each
birth-observable weight, censored when a strict ancestor has hit the line, is
`F_L`-measurable. Countable summation gives `measurable_unexitedMass`.
The existing `condLExp_addressContinuation`, derived from arbitrary-optional-line
strong branching, normalizes each term in the first sum. Native conditional
nonnegative integration commutes with its countable sum; `U_n` is unchanged.
The remaining sum is identified with the existing `mass` of `L∧n`.
Truncations of arbitrary optional lines are never assumed optional.

## Reuse, ownership and verification

* Normal-root and normal-descendant tree laws are now owned by
  `LocalBias/Tree/Normal.lean`. Harmonic `Spine/Tree/Normal.lean` contains only
  specializations. Its original independent argument is retained in the advisory
  `LiteratureProofTest/Shi2015/NormalTrees.lean`, with recovery revision and
  source correspondence in the citation manifest.
* Generic stopped-information operations belong to `Process/Tree/Line/Information`;
  state observations remain in `BranchingProcess/State/Observation`; bias density
  and mass results remain in `Spine/LocalBias`. The local-bias tree constructor
  is a substantive peer module, and the new `Tree/` subgroup owns its complete
  descendant-law results; it is not a compatibility import shim.
* Native tools reused include `Measure.infinitePi_map_pi`,
  `Measurable.exists_eq_measurable_comp` (only the `ENNReal` target needs its
  existing regularity), `Measure.ext_of_lintegral`, `lintegral_withDensity`,
  `Equiv.tsum_eq`, `Function.Injective.tsum_eq`, `condLExp_tsum`,
  `condLExp_add_left`, and `condLExp_eq_self`.
* `BranchingProcessTest/Branching/OptionalLineCompensation.lean` constructs a cut
  containing the left child exactly when the right grandchild is present.
  It proves optionality and failure of generation simplicity, and now applies
  both the finite-generation total-mass and actual entrance-probability formulas,
  as well as the entire stopped-payoff many-to-one interface.
* Named declarations are audited through `scripts/lean-test-registry.json`;
  literature proofs retain their independent advisory scope.

## Limit identification and line-indexed sampling (2026-12-01)

The published author text was reread at Lemmas 14.3–14.4, pp. 578–579.
The source requires a **simple optional line** for the generation martingale.
Its almost-sure limit dominates full line mass without any preservation
assumption. Equality, convergence in mean, and the closed-martingale identity
all additionally require `E W_L = h(0)`; after the library's initial-weight
normalization this is `E W_L = 1`. Lemma 14.4 imposes the same condition on the
**later** line. The earlier line's mean preservation is derived, not assumed.

The completed general local-bias results are:

* `LocalBias.StoppingLine.ae_mass_le_limitProcess` in `Limit/Generation.lean` proves `W_L.toReal ≤ limitProcess S` a.s. for a
  generation-observable random antichain. `W_L` is finite a.s. by the existing
  entrance bound. Optionality is not separately needed for this interface.
* `tendsto_eLpNorm_one_truncatedMass`, `ae_limitProcess_eq_mass`,
  `ae_tendsto_truncatedMass_of_mean_one`, and `truncatedMass_eq_condExp` prove
  Lemma 14.3(i)–(ii) and identify the native a.s. limit under the explicit mean
  assumption. `condExp_totalWeight_eq_generation_condExp` proves (iii), with
  the original generation path and its canonical tree-law map explicit.
* `tendsto_eLpNorm_one_truncateMass` in `Limit/Convergence.lean` removes generation
  observability for **L¹ convergence of cut mass** at arbitrary optional lines.
  This does not assert that their truncations are optional or generation-adapted.
* `condExp_optionalMass` in `Limit/Sampling.lean` proves Lemma 14.4 for arbitrary optional
  lines: `L′≼L` and `E W_L=1` imply `E[W_L∣F_L′]=W_L′`. The helper mathematical
  result `lintegral_optionalMass_mono` obtains `E W_L≤E W_L′≤1` from inclusion
  of spine-entrance events. `martingale_optionalMass` uses the existing
  `Tree.IsOptionalLine.filtration` on an arbitrary index preorder.

The new `Limit/` grouping keeps the seven existing subject-level peers intact.
Its entries are complete reusable limit and sampling theorems, not single-proof
helpers, and therefore do not belong under `Lemmas/`. Tactical and law-readback
helpers are private. `Spine/StoppingLine/Limit.lean` only instantiates
`LocalBias.ofWeight`; it contains no second density, line-mass definition or
probabilistic proof. Existing harmonic martingale definitions remain unchanged.

### Shared limiting argument and native API audit

Write `A_n=∑_(k<n) generationMass_k.toReal`, `S_n=W_(L∧n).toReal`, and
`Y=W_L.toReal`. The deterministic partial-sum results now belong to `Mass`:
`0≤A_n≤S_n`, `A_n≤Y`, and `A_n→Y` whenever full mass is finite. For any optional
line, `FiniteGeneration.condLExp_totalWeight` gives `E S_n=1`. For a
random generation-observable line this instead follows from its existing native
martingale, with no optionality premise. Both limiting entries use the **same**
`MeasureTheory.tendsto_eLpNorm_one_of_lower_approximation`, which assumes an
arbitrary measure, integrable `X_n,Y`, a common nonnegative lower approximation
`A_n→Y`, and convergence of their means. Its proof is

`∫|X_n−Y| ≤ ∫X_n + ∫Y − 2∫A_n → 0`,

with native dominated convergence for `A_n`. Neither monotonicity nor a
probability measure is imposed by this analytic theorem. It belongs to
`MeasureTheory/Integral/Convergence/LowerApproximation.lean`, outside probability
and branching layers. No duplicate Scheffé
argument is maintained at either branching entry. Generation a.s. identification
then uses native uniqueness of limits in measure; closing the martingale uses
`Martingale.eq_condExp_of_tendsto_eLpNorm`.

For sampling, finite-generation conditional expectations are nested with
`condExp_condExp_of_le`. Native `tendsto_setIntegral_of_L1′` passes the tower
identity to the line masses, and `ae_eq_condExp_of_forall_setIntegral_eq` identifies
the limit. The nonnegative-to-Bochner conversion is the native `toReal_condLExp`,
with integrability derived from normalization. No conditional Fatou theorem,
new conditional-law interface or sigma-algebra was reimplemented.

### Exact hypothesis boundary and regression

The public sampling and expected-mass monotonicity signatures now require
ancestral precedence only **almost surely under the original path law**.
The pointwise proof is private proof support. Given `L≼M` a.s., use the existing
optional supremum `J=L∨M`. It is pointwise after `L` and equals `M` a.s.; its
mass therefore agrees with `W_M` under the original law. Apply pointwise
sampling to `(L,J)` and use native AE congruence of conditional expectations.
The conditioning information `F_L` is unchanged. In particular no original-law
null set is transferred to the full biased law, whose global AC is not assumed.
The native **line-family filtration** still takes pointwise family order;
weakening pairwise sampling does not magically make nonmonotone raw sigma
algebras into a filtration. No old pointwise public alias is retained.

Mean preservation is not automatic. The root line precedes the empty line, but
root mass is one and empty-line mass is zero. Thus optional sampling cannot hold
for all optional lines after deleting the later mean assumption. The required
regression `OptionalSpinalCompensationExamples.empty_line_sampling_fails` proves
this failure for every original Markov tree law and every conditioning sigma
algebra, using the actual existing `mass` definition. Both cuts are deterministic
and optional. This is a counterexample to dropping the assumption uniformly,
not a claim that mean preservation is necessary for every individual convergence
identity. In the deterministic one-child unit-bias model, empty-line truncations
are identically one, whereas full empty-line mass is zero; even UI of those
truncations alone would not identify their limit with the empty-line mass.
The latter model interpretation is mathematical commentary; the formal regression
is the stated root/empty conditional-expectation failure.

The existing cut which includes the left child depending on the right grandchild
is still proved optional and not simple. A new regression applies the arbitrary-
optional `L¹` theorem directly to that cut under an explicit mean-one premise;
no generation-observable replacement is manufactured. All new public declarations
and harmonic specializations are registered in the central reviewed axiom list.

Expected mass one implies UI of each **generation-truncation sequence** by its
proved L¹ convergence. It does not imply UI of an entire **line-indexed mass
martingale** merely because every line has mean one: ordinary generation lines
already give the usual possible non-UI density martingale. Nor is deterministic
coverage of all address rays imposed; the exact expectation criterion remains
almost-sure entrance of the distinguished ray under the biased law.

## Dissection and source classification completed in this stage

A. E. Kyprianou, *Martingale convergence and the stopped branching random walk*,
Probability Theory and Related Fields 116 (2000), 405–419,
[DOI](https://doi.org/10.1007/s004409900036), was checked in the preserved
published PDF: Definition 3, pp. 409–410; Lemma 5, pp. 410–411; Theorem 6,
pp. 411–413; Corollaries 7–8, p. 413; Theorem 9, p. 414. Biggins–Kyprianou
(2004), Lemma 14.3, p. 578, and Theorem 6.1 / Lemma 6.2, p. 557, were reread
as well. These are distinct results; a fixed-line limit is not a line-family limit.

### Simple optional-line truncation

`State.isOptionalLine_truncate_of_isSimple` proves the full classification
assertion of Biggins–Kyprianou Lemma 14.3 **in the canonical state observation
model**, for arbitrary root, child and measurable state types. It needs no
probability law, countability, independence, generation bound on `L`, or moment.
The generic `Tree.measurableSet_truncate_mem` separately preserves generation
observability for any native filtration, so the resulting cuts are simple too.

For a deterministic test line `ℓ`, the new combinatorial identity is

`L∧n ≼ ℓ ↔ L ≼ {u∈ℓ : |u|<n}`.

The right event is optional-line measurable in the past of the shortened test
line, but that past is generally larger than `F_ℓ`. Generation observability
supplies the missing step: erase every state after generation `n` to `none`.
Membership of all relevant ancestors is unchanged. The erasure map, from
`F_ℓ`, is measurable into the past of the shortened test line: it preserves
permitted earlier reproduction observations and makes every later observation
constant. Pulling back the event gives its `F_ℓ` measurability. The erasure is
private proof support, not a new random process or model. No lattice
intersection/distributivity identity for arbitrary sigma algebras is assumed.

This compatibility of observations is why the result belongs to
`BranchingProcess/State/Observation`, rather than being claimed for an arbitrary
unrelated `past` family. `Process/Tree/Line/Truncation` retains its general
ancestral-information subclass and the native generation-observability lemma.
Each is a different natural scope, with no duplicate line construction.

The simplicity condition cannot just be ignored. For example, in a full binary
state tree with independent nondegenerate child-state coins, let `C` depend on
the state at address `(right,right,left)` and put `L={left}` on `C`, `L=∅`
otherwise. This is optional because `C` lies outside the left subtree. But
`L∧2 ≼ {left,(right,right)}` iff `C`; that test line's past excludes reproduction
at `(right,right)`, so cannot observe `C`. Thus the truncated line is not
optional. This is an explicit mathematical counterexample; the required Lean
regressions separately retain the established non-simple optional example and
check the simple-cut theorem's actual generation-information signature.

### Exact weighted dissection predicate and limiting identity

`LocalBias.StoppingLine.IsL1Dissecting B L μ` has the source's inclusive
convention:

`E_μ[ generationMass B (complement (descendantClosure L)) n ] → 0`.

It is defined for an arbitrary measure on the existing state tree, without
introducing a second mass, population, line or biased law. Descendant closure
includes the line itself. Hence the summands are precisely generation nodes
with no ancestor in `L`, **including themselves**, as in source Definition 3.
This is not ordinary almost-sure dissection of the realized tree.

The existing `unexitedMass B L n`, in contrast, only excludes **strict**
ancestors. The reusable deterministic identity now in `Mass.lean` is

`unexitedMass_n = generationMass_L,n + generationMass_(D_Lᶜ),n`.

For any arbitrary optional line, finite-generation conditional normalization
then proves the two exact expectation identities

`E unexitedMass_n = 1 − ∑_(k<n) E generationMass_L,k`,

`E generationMass_(D_Lᶜ),n = E unexitedMass_(n+1)`.

The second is an **expectation** identity, not pointwise equality of those
random variables. Monotone summation and the existing `mass_eq_tsum_generation`
give `E unexitedMass_n → 1−E W_L`. No generation adaptation is used. Thus source
weighted dissection is equivalent to `E W_L=1`. Composing with the already
proved optional-line entrance identity gives exactly Corollary 7:

`IsL1Dissecting ↔ E W_L=1 ↔ P_bias(spineHit L)=1`.

Expected mass at most one is still the original entrance theorem, not a second
implementation. The proof uses native `lintegral_finsetSum`, `lintegral_tsum`,
continuous finite ENNReal subtraction, native AE congruence and existing cut
algebra. `measurable_generationMass` is owned by the general mass module and
replaces the former generation-limit module's specialized measurability proof.

### Increasing line families: completed scope and next obligations

`martingale_mass_of_isL1Dissecting` instantiates the existing native
`Tree.IsOptionalLine.filtration` on any index preorder. For a countable sequence,
`ae_tendsto_mass_of_isL1Dissecting` proves a finite a.s. mass limit, by mean-one
nonnegative martingale convergence. Ordinary almost-sure dissection and escape
to infinity are unnecessary for these assertions alone. Harmonic versions only
instantiate `LocalBias.ofWeight`; no separate predicate or proof is maintained.
The non-preserving part is now proved as well: `condLExp_optionalMass_le`
and `condExp_optionalMass_le` give the conditional mass inequality with only
original-law a.s. ancestral order. Localize an earlier-line event by pasting each
line with the empty line, apply the existing spine-entrance monotonicity to the
pasted lines, and use native conditional-expectation uniqueness. The optional
supremum handles a.s. order without transporting null sets to the biased law.
`supermartingale_optionalMass` and `ae_tendsto_optionalMass` then use native
nonnegative supermartingale convergence. No expected-mass or UI premise is added.
Harmonic inequalities and convergence are applications of `LocalBias.ofWeight`.

For Biggins–Kyprianou Theorem 6.1, `Limit/Increasing.lean` now proves
`ae_eq_limits_of_truncateMass_tendsto`. Its separate premises are optionality,
generation-observable membership (the source's simplicity), increasing order,
mean one at each line, and a.s. cut approximation at each fixed generation.
The ordinary and line limits are specified by a.s. convergence; no choice of
limit representatives is built into the conclusion. Integrability of both
limits follows from native Fatou for their first norms. The line limit already
exists by the new supermartingale convergence theorem, and the ordinary
nonnegative density martingale already has its convergence tools.

The proof follows §14.2, p. 579: two conditional Fatou inequalities imply
`v≤u` and `E[u∣G∞]≤v`; integrating the latter and combining gives `u=v` a.s.
`MeasureTheory.ae_eq_limits_of_condExp_exchange` owns this argument outside the
tree model. `condExp_map_comp` transports the existing tree-law conditional
identity to the native generation path filtration; it applies to any measurable
observation, without invertibility or standard Borel assumptions. Neither
approximating sequence needs global UI, and the stopped information need not
exhaust the complete information. Conditional projections of one fixed
integrable variable use Mathlib's Lévy upward convergence.

For source Lemma 6.2, the generic conditional-projection step is proved as
`ae_tendsto_condExp_of_vanishing_upper_error`: if
`E[f∣G_j]≤f+R_j` and `R_j→0` a.s., then `E[f∣G_j]→f` a.s. The error need not
be integrable. The remaining model obligation is to derive this error bound
and its vanishing from **per-node weighted escape**, with countably many nodes
in each fixed generation. This is not claimed proved merely by exposing the
fixed-generation approximation premise.

Without any escape/information condition, identifying the two limits is false.
A concrete general-local-bias example is a one-child chain whose child's state
is a fresh fair coin and whose local factor is `2` for state `true`, `0` for
state `false`. The domain is all states, and the expected factor is one at
every parent. Its ordinary density is `2^n` while the first `n` coins are true,
then zero; the probability all coins are true is `lim 2^(−n)=0`, so its ordinary
limit is zero a.s. The constant root-line family is optional, increasing,
weighted-dissecting, and has mass identically one. It therefore has a different
limit. This is a mathematical counterexample and dependence audit, not a claim
that a full Lean model for this example has been added. The already formalized
root/empty example continues to show why expected-mass preservation itself
cannot be dropped.

Remaining dependencies, in order:

1. Derive the exact per-node weighted-escape criterion of Biggins–Kyprianou
   Lemma 6.2, including the countable dominated summation step. The fixed-
   generation approximation limit-identification theorem itself is now proved.
2. Connect ordinary a.s. dissection and shifted-line partition assumptions when
   using Kyprianou Lemma 4; they are not interchangeable with arbitrary optionality.
3. Address Kyprianou Theorem 9's additive log-moment/strict-drift iff only after
   those dependencies. General state kernels have no intrinsic additive drift.

Continuous-time life-history models are not asserted by this discrete state
realization. No thesis source or PDF was changed.
