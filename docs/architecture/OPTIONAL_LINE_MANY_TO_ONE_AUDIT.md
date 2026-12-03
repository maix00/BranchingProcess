# Optional-line compensation and conditional finite-generation mass

Audit updated: 2026-12-01. Pinned Mathlib:
`26573066084e6e2aa8526ea358bc43b66d96f970`.

Current supercritical positive-weight survival reduction: see
[POSITIVE_WEIGHT_SURVIVAL_AUDIT.md](POSITIVE_WEIGHT_SURVIVAL_AUDIT.md).
Current stopping-line converse and observation boundary: see
[STOPPING_LINE_CRITERION_AUDIT.md](STOPPING_LINE_CRITERION_AUDIT.md).
Current ordinary-iff and covering-line closure: see
[HOMOGENEOUS_CRITERION_AUDIT.md](HOMOGENEOUS_CRITERION_AUDIT.md). Earlier
dated entries below retain their historical scope.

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
`BranchProc.MeasureTheory.tendsto_eLpNorm_one_of_lower_approximation`, which assumes an
arbitrary measure, integrable `X_n,Y`, a common nonnegative lower approximation
`A_n→Y`, and convergence of their means. Its proof is

`∫|X_n−Y| ≤ ∫X_n + ∫Y − 2∫A_n → 0`,

with native dominated convergence for `A_n`. Neither monotonicity nor a
probability measure is imposed by this analytic theorem. It belongs to
`BranchProc/MeasureTheory/Integral/Convergence/LowerApproximation.lean`, outside probability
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
`BranchProc.MeasureTheory.ae_eq_limits_of_condExp_exchange` owns this argument outside the
tree model. `condExp_map_comp` transports the existing tree-law conditional
identity to the native generation path filtration; it applies to any measurable
observation, without invertibility or standard Borel assumptions. Neither
approximating sequence needs global UI, and the stopped information need not
exhaust the complete information. Conditional projections of one fixed
integrable variable use Mathlib's Lévy upward convergence.

### Lemma 6.2: node escape and countable dominated summation

Biggins–Kyprianou (2004), Lemma 6.2, p. 557, proof §14.1, p. 579, uses
**increasing arbitrary optional lines**, not necessarily simple. It does not
assume `E W_Lj=1`. Fix a generation `n`. With `r_a` the existing ancestral
local-density product, the implemented hypothesis is, for every `|a|<n`,

`1_{a∈L_j} r_a → 0` a.s. under the **original** `State.pathKernel Q`.

The theorem uses real values of these nonnegative terms. Each finite generation
has expectation one, so its total ENNReal weight is finite a.s.; each address
weight is therefore finite a.s. The real and ENNReal zero-limit formulations
are equivalent on this full-measure set. In the harmonic case these products
are `H(S(a))/H(S(root))`; the fixed positive finite initial normalizer does not
change the escape condition. `ae_addressWeight_supported` already identifies
nonzero weights with eligible realized endpoints under the original law, so
using all potential addresses does not impose positive weights on absent nodes.

`Limit/Escape.lean` proves the deterministic public
`tendsto_generationMass_of_weighted_escape` first. For each fixed realized tree
and generation `k`, native `ENNReal.summable_toReal` and Tannery's theorem apply
with dominating summand `r_a`, whose sum is the finite generation weight.
No finiteness of the set of children is needed. Countable intersections put all
node-escape statements and fixed-generation finiteness on one original-law
full-measure event. Finite summation over `k<n` then gives

`R_j := ∑_(k<n) generationMass(B,L_j,k) → 0` a.s.

The existing deterministic frozen-mass decomposition gives

`W_(L_j∧n) ≤ W_n + R_j`.

This inequality does not require simplicity or mean preservation. The existing
`condExp_totalWeight` identifies its left side with `E[W_n∣F_(L_j)]`.
`ae_tendsto_condExp_of_vanishing_upper_error` then proves convergence to `W_n`:
Lévy upward gives convergence to `E[W_n∣G∞]`; the upper error bounds this by
`W_n`, and equal integrals force equality. Native conditional projections of a
**fixed integrable** `W_n` are used; no UI of the generation or line masses is
assumed. The complete model theorem is
`ae_tendsto_truncateMass_of_weighted_escape`. The implemented family index is
`j : ℕ`; no separate real-parameter path-regularity/cofinal-extension theorem is
asserted by this entry.

`ae_eq_limits_of_weighted_escape` composes this with the previously proved
Theorem 6.1. Only this final identification additionally requires simplicity
and mean preservation of each line. Integrability of both given a.s. limits is
derived by that earlier theorem. There is one state process, one cut construction
and one limit-identification proof, not another realization or harmonic proof.

The escape condition is **not transferred to the biased spinal measure**.
Finite-history absolute continuity does not imply global absolute continuity;
line membership and its asymptotic escape can depend on arbitrarily late
outside-subtree information. All conditional expectations, a.s. intersections,
finite-weight statements and limit comparisons in this proof are under the
original law. The biased spine is only the existing interpretation of expected
line mass; it is not the measure used for this escape premise.

An unweighted sufficient condition is that every fixed node is eventually
absent from the lines. Kyprianou's stronger minimum-depth condition
`∀n, ∃j₀, ∀j≥j₀, ∀a∈L_j, |a|≥n` implies this. Weighted escape also allows a
zero-weight node to remain forever. Conversely, escape alone says nothing about
expected-mass preservation: the empty-line family satisfies it and its cuts are
exactly the ordinary generation lines, although its full mass is zero. The
required regression `WeightedEscapeExamples.empty_line_cut_approximates` checks
this case with countably infinite slots and no finite-offspring assumption.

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

### Ordinary dissection and conditional shifted-line scope

Kyprianou (2000), Definition 2, p. 409, concerns the realized population. For a
fixed random line `L`, put `A_L(n)=Z_n\D_L`, with inclusive descendant closure.
Ordinary a.s. dissection means that a.s. there is a finite generation after
which `A_L(n)` is empty. Prefix closure makes coverage of one entire generation
propagate to later generations. Weighted `L¹` dissection instead means
`E[∑_(a∈A_L(n)) r_a]→0`; the source explicitly distinguishes these conditions
(pp. 409–410). Neither should be silently inferred from the other. Increasing
to infinity, defined on p. 408 by the minimum line depth tending to infinity,
is a property of a *family of lines*, not ordinary dissection of one line.
Lemma 6.2 needs weighted node escape, not any of these stronger coverage claims.

For ordered realized lines `Q≼L`, `L` is partitioned by
`L(v)={u∈L : v is an ancestor of u}`, `v∈Q`. Exhaustion follows from precedence;
uniqueness follows from the antichain property of `Q`, already encoded in
`RootIndexed.IsLine.eq_of_common_descendant`. Removing the prefix gives
`L^[v]={w : v++w∈L}`. This deterministic partition alone does **not** show that,
conditionally on `F_Q`, `L^[v]` is a stopping line of the fresh subtree rooted
at `v`, nor that it is a.s. dissecting there.

Kyprianou Lemma 4 (Chauvin 1991, Lemma 2.4), p. 409, assumes both lines are
ordinary a.s. dissecting and uses the paper's specified ancestral/life-information
stopping convention. After freezing the information at `Q`, the shifted rule must be
observable in the appropriate ancestral past of that fresh subtree. Our general
optional-line strong branching law gives the conditional subtree laws, but does
not impose that measurability on an arbitrary future rule. Such a rule may use
future information in another fresh branch. The source itself warns that
Lemma 4 fails for Jagers' broader stopping-line convention. No unrestricted
shifted-line conditional-dissection theorem is claimed by the new escape result.

The information convention needs an explicit translation before using that
source lemma: its `G_u=σ(Ω_v : v≤u)` includes `u`'s own life space `Ω_u`.
In our state realization, the *arrival state* at `u` is determined by the
parent's reproduction, whereas `u`'s own reproduction is its full child-state
family `offspringStates u`. They are not the same observation. The repository's
`ancestralPast` uses strict ancestors' reproduction information plus initial
information. Consequently this audit does not assert that Kyprianou's literal
Definition 1 is equivalent to that predicate, or that own-life measurability
automatically implies the repository's optionality tests. Observation containment
and the shifted-rule measurability must be established for the actual model.
The new Lemma 6.2 result instead assumes the already defined optionality directly
and does not depend on that unproved source-convention identification.

### Theorem 9: exact additive assumptions and remaining independent theorem

Kyprianou (2000), Theorem 9, p. 414, inherits the introduction's single-root
homogeneous i.i.d. reproduction in `R^d`, supercritical offspring mean `E #Ξ>1`,
and a.s. finite family size (pp. 405–406). It requires `0<m(θ)<∞` and a finite
weighted projected first moment
`θ·∇m(θ)=-E∑ (θ·ζ_i) exp(-θ·ζ_i)`; no unproved analytic differentiation or
neighbourhood exponential-moment premise is substituted. The line family is as
in Corollary 8: increasing, ordinary a.s. dissecting, and tending to infinity in
minimum depth. Its log-moment and strict-drift conditions are

`E[W_1 log⁺W_1]<∞`, `D=log m(θ)-(θ·∇m(θ))/m(θ)>0`.

These belong to the homogeneous additive specialization, not arbitrary state
kernels. Put `A_i=exp(-θ·ζ_i)/m(θ)`. The joint one-step bias has density `A_i`,
so its log selected-weight mean is `E_bias log A_I=-D`, while its expected
`log⁺W_1` is `E[W_1 log⁺W_1]`. The existing tilted-family marginal and integral
identities in `BranchingRandomWalk/Spine/Tilted/FamilyChild.lean` already supply
the bias-transfer infrastructure; no second joint law should be introduced.

The missing independent result is the ordinary Biggins martingale-convergence
criterion (Theorem 1, p. 406, attributed to Biggins 1977a and Lyons 1997), which
connects those conditions to mean convergence/nontriviality of the ordinary
additive martingale. Current RN/UI equivalences identify UI with a property of
the complete biased law; they do not prove it from the displayed moment and
drift. The spine random-walk law of large numbers, control of weighted sibling
immigration, and the converse/nontriviality argument must be checked or proved
before claiming the iff. The bounded-offspring Galton–Watson growth theorem
used elsewhere is not a replacement for this weighted theorem.

The source's supercriticality and positive exponential weights also matter for
the necessary direction: in a one-child zero-displacement model, `m=1`,
`W_n=1`, mean convergence holds but `D=0`. This model violates the source's
supercriticality assumption, so it is a boundary example for weakening, not a
counterexample to the cited theorem. This example is mathematical scope analysis,
not a claimed new fully formalized branching model. It shows that deleting all
nondegeneracy conditions is invalid, not that the source's exact offspring-mean
condition is the weakest possible replacement. With general local bias, even a
deterministic two-child process may put weight one on one child and zero on the
other; its density is again identically one and its selected log weight is zero.
Thus physical supercriticality alone is insufficient once zero local weights
are allowed. Any weighted generalization of the iff must handle or exclude this
conserved single-positive-weight case explicitly, rather than copy the source's
assumptions without checking their role.

Remaining dependencies are the conditional shifted-line measurability/dissection
statement under its proper ancestral rules, and the independent ordinary
additive log-moment/drift criterion. Lemma 6.2's countable summation and its
fixed-generation approximation are now proved without either dependency.

Continuous-time life-history models are not asserted by this discrete state
realization. No thesis source or PDF was changed.

## 2026-12-02: Lyons inputs, corrected source and exact remaining bridge

The checked version is Russell Lyons, *A Simple Path to Biggins' Martingale
Convergence for Branching Random Walk*, in *Classical and Modern Branching
Processes* (1997), pp. 217–222, author-corrected version dated 20 April 2012:
https://rdlyons.pages.iu.edu/pdf/biggins3.pdf. Its original theorem permits a
countably infinite offspring family (`L=∞`, p. 1), unlike the a.s. finite-family
assumption in Kyprianou (2000). No finite-offspring restriction is added to the
new inputs. The theorem statement on p. 2 assumes a finite weighted derivative;
its first remark distinguishes the directions and allows an extended derivative
in parts of the proof, while the necessity implication needs an additional
exclusion of a negative-infinite signed derivative. The current SLLN corollary
covers integrable log increments, matching Kyprianou's finite projected-moment
scope; it does not claim that this is necessary for every extended-mean
sufficient-direction extension. The exact normalized quantities used for sign checks are
`A_i=exp(-θ·ζ_i)/m(θ)`, `Y=∑A_i`, and the selected log-weight `log A_I`.
The mean of that log-weight is `-D` with the previously defined Kyprianou `D`;
this identity fixes the drift sign directly from the weights.

The author also supplied an erratum dated 18 April 2012:
https://rdlyons.pages.iu.edu/errata/biggins.pdf. It corrects the reciprocal-density
process near the end of the proof from a martingale to a **supermartingale**, since
the original density can be zero (see also Harris–Roberts, *Measure changes with
extinction*, *Statistics & Probability Letters* 79(8), 1129–1133, cited there).
The present implementation uses the already proved full RN/mixture decomposition
and singularity criteria; it does not introduce a false reciprocal martingale.

### Completed growth and summability inputs

`BranchProc/Probability/Sequence/Growth.lean` proves
`ae_eventually_abs_le_mul_nat_of_identDistrib`: for identically distributed
integrable `X_n`, `|X_n|≤εn` eventually a.s., for each fixed `ε>0`. The proof
uses Mathlib's `tsum_prob_mem_Ioi_lt_top` on `|X_0|/ε`, transfers the tail
probabilities through identical laws, and applies the first Borel–Cantelli lemma.
Independence is unnecessary. Applying this to `max(log |Y_n|,0)` yields
`ae_eventually_abs_le_exp_mul_nat_of_integrable_logPlus`. Only that logarithmic
moment is required; the amplitudes themselves need not be integrable.

The deterministic owner
`BranchProc/Analysis/Asymptotics/Sequence/ExponentialSeries.lean` proves summability of
`exp(S_n)Y_n` from `S_n/n→a`, eventual `|Y_n|≤exp(bn)` and `a+b<0`. It compares
with Mathlib's summable exponential series, without a ratio-test or positivity
assumption on amplitudes. The probability owner composes it with the growth
bound to prove a.s. absolute summability for `a<0`. Its second entry calls native
`strong_law_ae`, needing only pairwise independent identically distributed
integrable increments of negative mean. Neither amplitude independence nor
independence between amplitudes and increments is imposed. These are the exact
sequence-level inputs to the sufficient direction on corrected p. 5.

Required regressions include completely dependent repeated amplitudes, the
failure of the total-family series bound at zero drift with unit amplitudes,
and a constant unit density that is UI despite zero log-weight. The last is a
scalar degeneracy witness, not a claimed newly instantiated branching model.
It explains why the total-family upper bound is a sufficient route, not a
necessary characterization: a conserved single-positive-weight lineage has zero
sibling immigration even though the total-family-weight series may diverge.

### Completed biased-growth implication

`LocalBias.mutuallySingular_iff_limsup_totalWeight_eq_top` transfers the native
RN singularity criterion to the existing complete biased tree marginal.
`Density/AddressGrowth.lean` then proves
`ae_limsup_totalWeight_eq_zero_of_addressWeight_limsup_top`. For **any** chosen
address at each generation, its nonnegative weight is at most the total weight.
Infinite limsup under the actual biased tagged-tree law therefore gives infinite
total-density limsup under its existing erased marginal, hence singularity and
zero original density limit. Address selection need not be measurable or define
a ray; the measurable total-density event suffices for the law transport.
The genuine observed spine prefixes are an instance. This is the domination
and measure-change step in corrected (5), (7), p. 4, without a parallel tree law.
The second public criterion
`ae_limsup_totalWeight_eq_zero_of_familyWeight_limsup_top` handles an entire
weighted offspring family at selected parents, using
`addressWeight_mul_tsum_stepWeight_le_totalWeight` in `Weight/Concatenation`:

`r_u ∑_i r(u,i) ≤ W_(n+1)` for `|u|=n`.

That deterministic bound reuses the existing snoc factorization and native
injective sum comparison; it allows zero/infinite weights and arbitrary child
index types without probability assumptions. It is the form needed when a
large family, rather than one selected child weight, drives the infinite-log-
moment necessity argument. Both growth criteria share the same private
biased-marginal transport and native RN singularity proof.

### Source directions still not certified

The full iff remains open. Needed next are: identify the actual homogeneous
spine increments and family observations with the one-step biased law and their
joint sequence law; prove the conditional sibling-immigration decomposition of
`E_bias[W_n | spine family and selected-index information]`; combine its finite envelope with
conditional Fatou and the existing RN finiteness criterion. Correlation between
a selected displacement and its family is allowed and must be retained.
In particular the conditioning observation must retain the chosen indices (or
an equivalent family representation with the distinguished child identified),
so the displayed ancestral products are measurable in it. Recording only raw
unselected family lists does not establish that measurability. Lyons' shorthand
for the conditioning information must be made explicit in the model-level
instantiation; no formula with the smaller information is certified here.
The converse additionally needs the infinite-log-moment Borel–Cantelli direction,
positive log-drift growth and the zero-drift oscillation/Chung–Fuchs step under
precise nondegeneracy. Native SLLN itself is already available; the missing step
is identifying the actual homogeneous spinal increments/family observations
and their expectations with its hypotheses. For the critical oscillation step,
the source assumes a finite first weighted projected moment, not a finite
variance, so a CLT proof with an added variance hypothesis would not complete
the source theorem. None follows merely by declaring global UI. Existing
local joint-bias, tree density, state-path law and RN results are reused, rather
than a second Lyons spinal construction. No complete Biggins or Theorem 9 claim
is made by the new independent inputs.

### Zero ordinary limit and line limits: checked scope

For simple mean-preserving increasing optional lines satisfying weighted escape,
`ae_eq_limits_of_weighted_escape` already gives the zero-line-limit subcase by
setting the ordinary a.s. limit to zero. A separate public alias would duplicate
that theorem. The minimum-depth escape condition audited above implies the
node escape premise. This existing assertion adds no global UI requirement.
For arbitrary **non-mean-preserving** lines, that theorem cannot be applied by
silently supplying `E W_Lj=1`. The missing separate step is a generation-wise
upper conditional bound on full line mass (followed by one conditional Fatou
and Lévy-upward argument); this more general zero-limit result is not yet
certified. Eventual a.s. escape with a sample-dependent threshold must not be
replaced unnoticed by one deterministic threshold valid a.s. for every later line.

All additions are Lean, required tests or Lean-internal documentation. No thesis
source, PDF, dependency pin or main-branch merge is part of this stage.


## 2026-12-02: conditional normal immigration on the actual biased tree

### Completed source step and information

Lyons (1997), corrected author version of 20 April 2012, p. 5, conditions on
the spinal offspring information to bound the expected total density by
spinal prefix products and sibling contributions. The production proof now
uses the **existing** role-valued `State.generationPathLaw` with reproduction
kernel `LocalBias.reproductionKernel Q B`. No replacement tree law is introduced.

`State.firstEntranceLine A` specializes the existing ancestry-minimal first-entry
line to a measurable set of inherited states. Its optionality uses strict
ancestors' reproduction, including birth-state information but not the entering
node's own reproduction. Empty/non-exhaustive lines are allowed. A regression
contains first-entry nodes in generations one and two, while the all-true
infinite address never enters.

`LocalBias.normalEntranceLine B` is first entry into present normal states.
The stopped information is that of the **role-valued** process, not the erased
generation filtration. The complete subtree formula, for every fixed node `u`
and nonnegative stopped-dependent measurable `g`, is

```
E_hat[1_(u in L) g(x,erase(T_u)) | F_L]
  = 1_(u in L) integral g(x,t) d(State.treeKernel Q normalState_u).
```

The more general `condLExp_normalSubtree` also handles any optional line whose
tested boundary node is normal. The actual first-normal specialization derives
normality from its definition. Both reuse `State.condLExp_on_optionalLine` and
`treeKernel_normal_map`, rather than reproving strong branching. The payoff may
read **all** stopped information; it is not restricted to a finite collection
of generation observations.

### Original weights under biased reproduction

`LocalBias.comap` pulls density data back through state observation, including
the entire offspring family. `stepWeight_comap`, `addressWeight_comap` and
`totalWeight_comap` identify its existing weights with those on observed states.
This is deterministic data transport. In particular **no admissibility of
`B.comap erase` under biased reproduction is claimed**; it generally fails.

`lintegral_totalWeight_le_one` extends original-law normalization to arbitrary
optional root states. For an eligible root the old equality theorem is reused;
for an absent/ineligible root every positive-generation weight is zero. The
proof transports the measurable eligibility event, not a singleton root event,
so no measurable-singleton hypothesis on states has been added.

Consequently `condLExp_immigrationContinuation_le` bounds weighted continuations
by their stopped-observable coefficients, without an eligible-root premise.
`condLExp_immigrationAddressContinuation_le` derives the measurability of the
actual erased ancestral coefficient from the existing boundary-weight theorem
and comap coherence; it does not assume a compensator or UI.

`condLExp_totalWeight_le_immigrationMass` in `Density/Immigration.lean` combines those
actual terms using native conditional monotone summation and the existing
`StoppingLine/Lemmas/Truncation` partition:

```
E_hat[W_n(erase(T)) | F_L] <= mass_(L truncate n)(B.comap erase,T).
```

The right-hand side is the sum of ancestral weights on the first-normal line
strictly before `n`, plus the stopped-observable unexited generation mass.
It includes roots born exactly at generation `n` in that remainder. The initial
role-valued single-root law is arbitrary. All local-density admissibility is
under original `Q`, with no offspring moments, harmonicity, finite families,
line coverage, generation observability or expectation preservation assumed.

### Exact remaining bridge to the Biggins criterion

The bound above now proves the actual conditional normal-immigration step,
replacing the earlier status that this conditional-law step was wholly missing.
It does **not** yet identify the truncated mass with

```
R_spine,n + sum_(k<n) R_spine,k sum_(i != chosen_(k+1)) A_(k,i).
```

That identification must use the actual unique distinguished ray and normal
absorption, keeping siblings born in the last generation. One must also
identify the homogeneous joint family/selected-index observations with the
laws and log moments required by the already proved discounted-series theorem.
A conditional Fatou/local-finiteness argument then links the finite random
bound to the existing native RN/UI criterion. These assembly obligations remain;
the full sufficient Biggins direction is not certified by successful compilation
of the conditional estimate alone.

In the homogeneous normalized additive source model, the sufficient argument
uses `E_P[Y log+ Y] < infinity` and strictly negative selected log-factor drift,
with its original normalization/support and first-moment hypotheses. The log
moment is a biased-family log moment, not `E_hat Y < infinity`. The general
state-kernel model does not automatically have identical or independent spinal
observations; these properties must be established before invoking the sequence
results. No extra second moment is needed for the completed conditional step.
The necessary direction, critical oscillation/nondegeneracy, and non-mean-
preserving line-zero-limit argument remain as listed in the preceding audit.

No maintained source proof was replaced by another source route in this stage;
the new conditional theorem is derived from the existing general strong
branching result. Thesis sources, PDFs and dependency pins remain untouched.


Production verification: `python3 scripts/check.py --public-api --output-dir
.lake/immigration-final` passed with 12,119 production build tasks, 169 required
Lean regressions, the axiom allowlist audit, import boundaries and Mathlib style
checks (1,866 owned production modules). Measured wall times were 28.41s tooling,
22.84s incremental production build, 8.14s visualizer validation, 267.54s required
regressions, 6.07s imports and 4.10s style. Logs and timing reports remain ignored
under `.lake/`; this record does not count pending remote CI as passed.
The summed child CPU time was 571.42s; total full-check wall time was
337.33s, on Lean v4.36.0-rc2 and pinned Mathlib
`26573066084e6e2aa8526ea358bc43b66d96f970`. The independent advisory command
`python3 scripts/check.py --scope literature --output-dir
.lake/immigration-literature` also passed all ten preserved reference proofs
(54.05s wall time). The registry diff only adds the new test; existing entries
and expected axiom inventories are unchanged.


## 2026-12-02: actual sibling series and the sufficient UI direction

### New completed chain

The previous stage's actual conditional-density upper bound now connects to
an **identified** sibling immigration sum, rather than an assumed abstract
compensator. All probability assertions remain on the existing
`LocalBias.treeKernel Q B hB (some (Sum.inr s))` and its canonical generation
image. Let `P_hat` denote this tagged law and `P` the original `Q` tree law.
Let `R_n` be `spineWeight B defaultChild n` and `Y_n` be
`spineFamilyWeight B defaultChild n` on this same tagged tree.

1. `RootIndexed.Line.rayBoundary` is the existing first entrance into the
   complement of one ray at each root. `mem_rayBoundary_iff` identifies its
   nodes as `prefix(f_r,k) ++ [i]`, `i != f_r(k)`. Its descendant closure is
   exactly the complement of the rays. The generation weight identity uses
   native injective `tsum_eq`; it allows zero/infinite weights and arbitrary
   root and child types.
2. `mass_truncate_rayBoundary` proves the deterministic identity
   `cutMass_n = R_n + sum_(k<n) R_k sum_(i!=f_k) r_(k,i)`.
   `mass_truncate_normal_eq_rayBoundary` equates first-normal and first-exit
   weighted cuts when the nonzero ancestral products have present endpoints
   and distinguished nodes form the ray. Nonzero weight propagates to every
   prefix by the existing product concatenation identity. None of these
   deterministic results assumes a probability law or normalization.
3. `ae_biasedTree_addressWeight_supported` derives that endpoint-support
   premise by transferring the original supported address event through
   `treeKernel_finiteHistory`. The transfer is local AC of **finite histories**;
   global AC is not assumed. The existing actual unique-ray observation
   supplies the distinguished carrier. This proves
   `ae_immigrationMass_eq_spineSiblingSum` on the actual biased tree, including
   siblings born exactly at depth `n`. Dropping the selected-child subtraction
   gives `ae_immigrationMass_le_spineFamilySum` with full family weights.
4. `ae_spineWeights_finite` bounds both `R_n` and `R_n Y_n` by finite-generation
   total densities. `ae_spineWeight_ne_zero` transfers positivity through the
   **fixed-address joint density** and the actual observed chosen address.
   Consequently `ae_spineFamilyWeight_ne_top` derives `Y_n < infinity` a.s.
   without assuming `E_hat Y_n < infinity`. Thus the real-valued logarithms do
   not hide infinite family weights via ENNReal `toReal`.
5. `spineLogIncrement` is the successive difference of log observed prefix
   products, and `sum_spineLogIncrement` telescopes it exactly.
   `ae_spineLogIncrement_eq_log_stepWeight` identifies it with the log of the
   actual selected one-step original local factor. All positivity/finiteness
   needed for the logarithm identity is derived, not added as a moment premise.

### Sufficient criteria, with exact assumptions

`uniformIntegrable_totalWeight_of_spineSeries` requires only the existing
admissible local bias and

```
sup_n R_n < infinity,       sum_n R_n Y_n < infinity   P_hat-a.s.
```

The common upper bound need not have a finite expectation. It applies the
previous actual conditional density estimate, then the two general native-CE
extensions in `NonnegativeLimit.lean`: finite conditional nonnegative mean
implies a finite variable, and a common finite conditional bound implies finite
lower limit. They need only a sub-sigma algebra with sigma-finite trimmed
measure; no integrability or measurability of the bounding variable is assumed.
The proof of finiteness uses native `condLExp_smul` with an infinite multiplier
on the infinity event, native conditional monotonicity, and the integral identity.

`condLExp_map_comp` transports the nonnegative conditional expectation through
the existing measurable tree-to-generation observation. It needs only
sigma-finiteness of the **conditioned image measure**, deriving pullback
sigma-finiteness by native `SigmaFinite.of_map`. It assumes neither a finite
base measure nor a finite payoff integral. This extends the existing owner
`ConditionalExpectation/Map.lean`; it does not create another process law.
Native `ae_tendsto_totalWeight` turns the finite lower limit under the biased
law into a finite limit, and the existing RN decomposition and
`uniformIntegrable_totalWeight_iff` yield global AC/UI. No reciprocal-density
martingale is incorrectly assumed; Lyons' corrected supermartingale issue is
already covered by the native extended-density convergence theorem.

`uniformIntegrable_totalWeight_of_negative_spineSlope` derives the series
premises from these **actual-observation** assumptions:

```
log(R_n)/n -> a < 0                   P_hat-a.s.,
Law_P_hat(Y_n) = Law_P_hat(Y_0),
E_hat[log+ Y_0] < infinity.
```

The amplitudes may be dependent on each other and on every prefix. The proof
applies the already verified discounted-series theorem, compares real prefix
and weighted-family terms, and uses native summability of nonnegative `ofReal`
series. Finite prefixes and products are derived as above.

`uniformIntegrable_totalWeight_of_negative_spineMean` replaces the slope
premise with integrability, identical distributions and pairwise independence
of the actual `X_n = spineLogIncrement B defaultChild n`, with
`E_hat X_0 < 0`. Native SLLN plus the telescoping identity supplies the slope.
Only the `Y_n` marginals and logarithmic moment are needed; there is no
independence condition on `Y_n`, or between `Y_n` and `X_n`. A required
regression composes this theorem with the existing RN equivalences to prove
`E_P[limsup W_n] = 1`, the source sufficient-direction terminal-mass conclusion.

### Source correspondence and remaining boundary

The chain follows Lyons (1997), *A Simple Path to Biggins' Martingale
Convergence for Branching Random Walk*, corrected author version of
20 April 2012, p. 5, proof of (iv) ⇒ (iii),
https://rdlyons.pages.iu.edu/pdf/biggins3.pdf. The conditioning is the existing
stopped information of the first-normal line in the **role-valued** tree; it
retains the chosen-address information needed by the products. Equality of
that sigma-algebra with one generated by raw unselected family lists is not
assumed or claimed.

The new public sufficient criteria are **not a claim that arbitrary
state-dependent kernels have i.i.d. spinal increments or stationary family
weights**. Those hypotheses are explicit in their signatures. Their automatic
instantiation from a homogeneous additive BRW offspring law (including the
original-law `E[Y log+Y]` to biased `E_hat[log+Y]` identification and the drift
integral in the source notation) remains a separate model-law bridge. There
is no extra second moment, positive exponential moment, or biased first family
moment hidden in the generic proof. The finite-log-increment mean version
covers the finite-first-projected-moment source setting; an extended negative
infinite drift case is not certified by silently invoking the finite-mean SLLN.

The full converse, its critical oscillation/nondegeneracy distinction, and the
non-mean-preserving optional-line zero-limit assertion remain open. Therefore
neither the complete Biggins iff nor Kyprianou Theorem 9 is marked finished.
The source's ordinary physical supercriticality is not silently used to rule
out single-positive-weight degeneracy in a general local-bias model.

No pre-existing source proof was replaced or removed: the new source step is
assembled from the one production strong-branching proof, existing density
identities, native CE/RN/SLLN and the existing generic discounted series. The
renamed formerly private one-child product step is now the public
`addressWeight_tree_snoc`; its old private name is not retained as an alias.

### Placement and verification scope

Deterministic ray exits remain in `BranchProc/Combinatorics/UlamHarris/Line/RayBoundary`;
weight observations and deterministic mass identities are in
`Spine/LocalBias/Weight/Immigration`; actual-law identities and UI criteria are
in `Density/{Immigration,UniformIntegrability}`. These are complete reusable
results, so none is placed under `Lemmas`. Existing result-specific cut
partition support remains under its original `StoppingLine/Lemmas` owner.
Direct file counts are seven in `UlamHarris/Line`, four in `LocalBias/Weight`,
and eight in `LocalBias/Density`; no second support grouping is introduced.
Only Lean, required regressions and Lean-internal documentation are changed.
Thesis sources, PDFs and dependency pins remain frozen; main is not merged.


Verification passed with `python3 scripts/check.py --public-api --output-dir
.lake/spine-sufficiency-final`: 12,125 production build tasks, 169 required Lean
regressions (including 39 reviewed declarations in the immigration regression),
central axiom audit, import boundaries and Mathlib style checks. The separate
`python3 scripts/check.py --scope literature --output-dir
.lake/spine-sufficiency-literature` passed all ten preserved literature proofs.
Full-check wall time was 447.14s and summed child CPU time was 867.25s. Advisory wall time was 109.43s.
Measured step wall times (seconds): tooling 25.27, build 198.63, visualizers 2.31, regressions 211.41, imports 5.60, style 3.68.
Toolchain: `leanprover/lean4:v4.36.0-rc2`; Mathlib `26573066084e6e2aa8526ea358bc43b66d96f970`. The existing local build cache was retained; no dependency pin or cache-download policy was changed.
