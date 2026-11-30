# Adapted-node many-to-one and generation-truncated mass

Audit date: 2026-11-23. Mathlib revision:
`26573066084e6e2aa8526ea358bc43b66d96f970`.

## References and exact scope

J. D. Biggins and A. E. Kyprianou, *Measure change in multitype branching*,
*Advances in Applied Probability* 36 (2004), 544–581,
[DOI:10.1239/aap/1086957585](https://doi.org/10.1239/aap/1086957585),
[published author PDF](https://warwick.ac.uk/fac/sci/statistics/staff/academic-research/kyprianou/BK2004.pdf),
was checked in its published form, particularly §6 and §14, pp. 577–579.
The existing local source copy supplied the full proofs when the author site
was temporarily unavailable. Zhan Shi, *Branching Random Walks* (2015),
§4.3, Lemma 4.1, [DOI:10.1007/978-3-319-25372-5](https://doi.org/10.1007/978-3-319-25372-5),
supplies the ordinary generation-martingale specialization.

A simple optional line satisfies `{u ∈ L} ∈ F_|u|`. This allows decisions to
use other branches in the current generation. It is stronger than optionality
alone and weaker than deciding membership from the node's own ancestral
states. `Tree.IsOptionalLine.IsSimple` records this condition relative to an
explicit native generation filtration, on the existing optional-line object.

| Source | Completed formalization |
| --- | --- |
| Biggins–Kyprianou, Lemma 14.1 | General-state adapted-node many-to-one without a line or optionality assumption; its generation-observable random-line corollary includes nonnegative generation-history payoffs; `E[W_L]=P_spine(spine meets L)≤1`, with equality to one exactly when entrance has probability one. |
| Biggins–Kyprianou, Lemma 14.3, mass recursion and martingale assertion | The frozen boundary mass `S_n = ∑_(k<n) A_k + U_n` is a native nonnegative generation martingale, has expectation one and converges almost surely to the native filtration limit process. |
| The combinatorial cut used in Lemma 14.3 | `mass_truncate` identifies `W_(L_n)=∑_(k<n) A_k+U_n` with the already implemented `RootIndexed.Line.truncate`. No second cut definition is introduced. |
| Shi, Lemma 4.1 | The ordinary ancestral generation-density martingale is derived from the empty-line case of the stopped-mass theorem. Its independent density-consistency proof was removed. |

The mean-harmonic weight is measurable and may vanish or be infinite outside
its eligible region. The root has finite positive weight. The existing
ancestral product `addressWeight` retains the eligibility check at every
parent; returning from a zero-weight state never restores ancestral mass.
State spaces are arbitrary measurable spaces and child slots are countable
with measurable singletons. No moment beyond the mean-harmonic normalization,
bounded depth, coverage or uniform integrability is used for the completed
statements. Initial state is a specified eligible root, as in these source
statements; arbitrary joint root laws remain available in the separate strong
branching theorem.

## Proof and reuse

The fixed-address identity is applied before summing over addresses and
generations, as in the calculation proving Lemma 14.1. The general public
identity accepts arbitrary nonnegative generation-measurable node payoffs;
there is no active-set, line, antichain or optionality assumption.
The local-bias line-payoff entry restricts this identity to node-membership
indicators and finite-history payoffs, without a line assumption. It contains
no further density induction. The old harmonic line-payoff helper is removed;
no alias is retained. Only the mass-to-entrance corollaries
use the random-line antichain property. They require generation-observable
membership, without separately assuming optionality for any line past.
The earlier private line-specific fixed-address proof was removed.
The countable sum on the distinguished tree has at most one surviving term,
since a line is an antichain and the distinguished vertices lie on one ray.
This proves the entrance-probability identity without a finite entrance-time
assumption. The right side is the same complete distinguished-tree law;
for a simple rule depending on other branches it cannot be replaced just by
the marginal Doob state-chain law.

For the mass recursion, `A_n` is boundary mass at depth `n` and `U_n` is mass
with no strict ancestor on the line. At every generation event `B`,

`∫_B A_n + ∫_B U_(n+1) = ∫_B U_n`.

The existing generation densities give this conditional mean-conservation
identity by splitting the distinguished ray into entrance at `n` and
continued non-entrance. Freezing the earlier `A_k` yields the same one-step
recursion as Lemma 14.3. Every selected generation sum is dominated by
`totalWeight`; its mean-one identity gives the required integrability.
Mathlib's native set-integral martingale criterion and L¹-bounded
submartingale convergence theorem then supply the martingale and its limit.
No conditional expectation, martingale, tree law or spine process is redefined.

The pinned sources and official Mathlib documentation were compared:

| Operation | Native API used |
| --- | --- |
| Doob–Dynkin factorization | [`Measurable.exists_eq_measurable_comp`](https://leanprover-community.github.io/mathlib4_docs/Mathlib/MeasureTheory/Function/FactorsThrough.html); the Standard Borel target here is only `ENNReal`, not the state or history space. |
| Nonnegative sums and regrouping | `lintegral_tsum`, `Equiv.tsum_eq`, `List.equivSigmaTuple`, `tsum_sigma'`, `tsum_eq_sum`. |
| Finite real integration | `integrable_toReal_of_lintegral_ne_top`, `integral_toReal`, `integrable_finsetSum`, `integral_add`. |
| Martingale identification | [`martingale_of_setIntegral_eq_succ`](https://leanprover-community.github.io/mathlib4_docs/Mathlib/Probability/Martingale/Basic.html), `Martingale.setIntegral_eq`. |
| Convergence | [`Submartingale.ae_tendsto_limitProcess`](https://leanprover-community.github.io/mathlib4_docs/Mathlib/Probability/Martingale/Convergence.html), with `eLpNorm_one_eq_lintegral_eNorm` and `ofReal_integral_norm_eq_lintegral_eNorm`. |

Mathlib's `densityProcess` concerns a particular countably generated kernel
disintegration construction. It does not supply a state-tree line or its mass.
Here the existing complete distinguished tree and its fixed-address densities
are reused directly. The already proved arbitrary-optional-line strong branching
law remains the basis for the pending conditional formula below; an ancestral
stopping-time interface is not substituted for it.

## Ownership and visibility

* `State/Observation/History.lean`: ordinary finite-tree observation and its
  native filtration, independent of probability and spine bias.
* `Process/Tree/Line/Optional.lean`: simple observability relative to an
  explicitly supplied filtration, without a branching model.
* `Spine/LocalBias/StoppingLine/Mass.lean`: the single reusable line-mass
  construction, deterministic regrouping and truncation identities, for arbitrary
  local density products; no harmonic-only mass definition remains.
* `Spine/LocalBias/ManyToOne.lean`: all-depth adapted-node compensation and
  generation-history compensation. The harmonic history theorem specializes it.
* `Spine/LocalBias/StoppingLine/ManyToOne.lean`: line payoff compensation and
  mass/entrance corollaries. It keeps the same biased tree, not just its state path.
* `Spine/LocalBias/StoppingLine/Martingale.lean`: the single frozen-mass proof.
  All its recursion, measurability and domination helpers are private in this
  module; no helper is exposed solely to cross a file boundary.
* `Spine/StoppingLine/{ManyToOne,Martingale}.lean`: harmonic mathematical
  specializations, with no repeated mass definition or probabilistic proof.

The general line subject has three direct modules, the harmonic subject two.
The former harmonic `Mass` and `Lemmas/Truncation` modules were removed without
compatibility aliases. This proof fits in a single martingale entry, so there is
no reason to make its helpers module-visible or create another `Lemmas/` chain.
Reusable mass constructions and identities remain outside `Lemmas/`.

## Remaining obligations

The source's statements have different hypotheses and are tracked separately:

1. Lemma 14.2's conditional identity at an arbitrary optional line is still
   open. Neither adapted-node many-to-one nor the generation-martingale
   assertion is claimed to prove it.
2. Full optionality of the generation truncations for simple lines, the
   identification of the almost-sure limit with `W_L`, and L¹ convergence
   under `E[W_L]=1` remain to be connected. An empty line has `W_L=0` while
   `E[S_n]=1`, so omitting expectation preservation would be incorrect.
3. Lemma 14.4 and the martingale indexed by increasing mean-preserving lines
   in Theorem 6.1 remain open. The proved martingale is indexed by generations
   truncating one line, not by arbitrary successive optional lines.
4. The BRW first-entry field formula now follows from the generic adapted-node
   identity through `Tree/Density/PathPayoff`, complete field-law transport,
   and identification of the observed spine with the auxiliary IID walk.
   See [the law-transport audit](MANY_TO_ONE_LAW_TRANSPORT.md).
   No replacement BRW process or second generic spine law was added.

`ae_truncatedMass_eq` additionally identifies the real martingale with the
real value of the actual combinatorial truncated-line mass almost surely.
Finiteness follows from domination by the normalized generation densities.

The regression checks the ordinary martingale with zero-weight return branches,
its line-weight guard, simple-line entrance at a non-covering depth-two cut,
and the distinction between zero full empty-line mass and unit expected
truncated mass. Public conclusions have explicit axiom reports.

## Validation

The complete 11,969-job library build, all 150 Lean tests, 32 Python tests,
Mathlib style lint over 1,794 modules and the strengthened import-boundary
audit passed. Explicit public theorem reports use only `propext`,
`Classical.choice` and `Quot.sound`.


## Nonnegative conditional integration

`State.condLExp_descendantTrees_optionalLine` integrates a measurable
nonnegative payoff `g(x, trees)` against the already identified
`State.descendantTreesKernel`. Its first input is measured in the stopped
sigma-algebra. The index set of the tested family is arbitrary; each chosen
address has countable range, lies on the line, and the choices are injective.
No integrability is required. The empty tested family is allowed even when
the optional line is empty. This does not assert the existence of a selector
on an empty line, or replace the localized identities for random cardinality.

The only measure-theoretic addition is
`ProbabilityTheory.HasCondDistrib.condLExp_eq` in
`Probability/Kernel/ConditionalExpectation.lean`. It integrates the native
conditional distribution of an a.e. measurable pair. Assumptions: an s-finite
ambient measure, a measurable observation `X`, sigma-finite `P.trim` on the
sigma-algebra generated by `X`, an s-finite supplied kernel, and a measurable
nonnegative payoff. Finite measures automatically meet the trimmed
sigma-finiteness requirement. There is no standard-Borel assumption on either
value space and no regular conditional-distribution existence claim.

The pinned Mathlib revision `26573066084e6e2aa8526ea358bc43b66d96f970`
was searched for `HasCondDistrib`, conditional Lebesgue integration, and
kernel comp-products. Its `HasCondDistrib` supplies the joint law but no
nonnegative conditional-integration method. The proof reuses native
`MeasureTheory.ae_eq_condLExp`, `Measure.setLIntegral_compProd`, and
`lintegral_map'`; conditional expectation, kernels, and process laws are
not redefined. Official online API checked:
[ConditionalLExpectation](https://leanprover-community.github.io/mathlib4_docs/Mathlib/MeasureTheory/Function/ConditionalLExpectation.html).
This is the nonnegative integration of the same strong-branching kernel in
Jagers–Lagerås (2008), §2.3; the full Biggins–Kyprianou Lemma 14.2 identity
listed above remains a separate open assembly obligation.

Regression coverage includes an infinite payoff on an empty tested family,
with no global selector from the optional line. Both new declarations have
explicit axiom reports checked by the test runner.


### Localization to one boundary-membership event

`State.condLExp_on_optionalLine` proves, for a deterministic address `u`,

```
E[1_(u ∈ L) g(x,T_u) | F_L]
  = 1_(u ∈ L) ∫ g(x,t) P_(stateAt u)(dt).
```

The payoff may depend measurably on the stopped information, may be infinite,
and requires no moment assumption. No selector or countable enumeration of the
line is used. The proof restricts the existing generation-path measure to
`E={u∈L}`, identifies the supplied native subtree conditional law there from
the already proved localized bounded-test identities, applies
`HasCondDistrib.condLExp_eq`, and uses native conditional Lebesgue expectation
uniqueness to return to the ambient measure. The censored boundary state is
only a measurable kernel argument outside `E`; it defines no new process.

This completes the nonnegative subtree conditional-integration ingredient in
Biggins–Kyprianou Lemma 14.2. The required generation-weight decomposition and
its identification with `StoppingLine.mass` on the canonical state-tree law
remain open. Regression coverage localizes an infinite payoff to a random
line that is empty on one initial-state cell and has two different depths on
the complementary cell. An explicit axiom report is registered for this result.


## Assumption review after generalization

The published Lemma 14.1 assumes a simple optional line. The public node-payoff
identity needs only generation measurability; antichain and optionality are
absent. Line mass uses an antichain to identify the spinal sum with a single
hit. Generation observability suffices for its payoff measurability. The
frozen-mass martingale proof likewise uses generation observability and the
antichain property, not optionality relative to an independently supplied
line-past family. Its public signatures were weakened accordingly, and the
ordinary density martingale is still derived from the empty-line case.

This does not prove that generation observability is necessary for a
many-to-one identity on a line. Removing that remaining restriction for
arbitrary optional lines requires extending the fixed-address density to
information outside the complete descendant subtree, including later states
of other branches. No counterexample or necessity result is claimed.
The regression suite applies the payoff theorem to a set containing both
a root and its child, which cannot be an antichain.


## Local-bias line generalization (2026-11-30)

Rechecked the published Biggins–Kyprianou PDF, §14, Lemmas 14.1 and 14.3,
pp. 577–579. Shi, *Branching Random Walks* (2015), Chapter 4, Theorem 4.3,
(4.12)–(4.13), supplies the fixed-address induction already generalized to
`LocalBias`; the supplied Fudan *Branching random walk* notes (Fall 2023),
p. 21, use the corresponding finite-depth spinal law. Those finite-depth
identities are summed on the line; they do not by themselves assert a
conditional decomposition at an arbitrary optional-line past.

Let `r(s,ξ,i)` be the existing local density and `R_u` its guarded ancestral
product. The new principal line formula is

`E_Q[∑_(u∈L) R_u g_u(H_|u|)] = E_bias[∑_(u∈L∩spine) g_u(erase H_|u|)]`.

It is a direct restriction of `LocalBias.lintegral_adaptedPayoff_eq`; it needs
neither optionality nor an antichain. With an antichain the spinal indicator sum
is exactly the entrance indicator, so `E_Q[W_L] = P_bias(hit L) ≤ 1`.
A family-dependent local factor need not telescope to `h(child)/h(parent)`.
Accordingly the single mass object now accepts `LocalBias`, and every harmonic
entry passes `LocalBias.ofWeight h`. No finite offspring mean, moment, bounded
line, ray coverage, standard Borel state space, or UI condition is added.
Measurability of line mass and the spine-hit event only requires measurable
node membership; their observational statements no longer require an antichain.

The frozen-mass recursion is unchanged: boundary mass at generation `n` plus
unexited mass at `n+1` has the same conditional mean as unexited mass at `n`.
Only local density normalization and support are used, through the common
fixed-address identities. The root belongs to the eligible domain and the
ordinary offspring kernel remains Markov where the whole tree is constructed.
The finite-history tuple compensation theorem is an address-preserving
presentation of the same summed fixed-address density; its harmonic former
summation proof was removed. It does not construct a second path law.

Reviewed the pinned Mathlib revision `26573066084e6e2aa8526ea358bc43b66d96f970`
and existing sources. The same native `lintegral_tsum`, `tsum_sigma'`,
`martingale_of_setIntegral_eq_succ`, `integral_toReal`, and
`Submartingale.ae_tendsto_limitProcess` are reused. No native definition or
conditional-probability existence theorem is reimplemented. The ordinary
`State/StrongBranching` API is already state-kernel general and unchanged.

The complete historical harmonic line-mass proof, including mass definitions,
finite-history summation and local conservation helpers, is retained independently
in `LiteratureProofTest/BigginsKyprianou2004/LineMass`, recovered from root
`44520e4e` / published `2f27a923987d95595a30a897063a59f6c39b5119`.
Its manifest explicitly distinguishes the historical density-based recursion
from literal transcription of the source's conditional-reproduction proof.
Production and required tests do not import that advisory route.

Required regressions cover a genuinely family-dependent bias, a mixed-depth
non-covering line, arbitrary generation-observable membership, and the empty-line
normalization distinction. Existing harmonic zero-weight-return tests now use
the generic mass construction. BRW first-entrance already reaches the general
adapted-payoff identity through the existing law transport; its separate
first-hit sum turns disjoint events into the auxiliary IID hitting probability
and is not a repeated branching density argument. Its assumptions are unchanged.

No result here removes generation observability for arbitrary optional lines.
In particular the full conditional statement of Lemma 14.2 and limit
identification in the remaining-obligations section are not declared completed.


## Removing generation observability from conditional continuation (2026-11-30)

The exact old uses were checked in production:

1. `LocalBias.StoppingLine.lintegral_linePayoff_eq` uses `hsimple` only to
   make `F_u(T)=1_(u∈L(T)) g_u(H_|u|(T))` measurable at generation `|u|`.
   This is what permits the existing finite-history compensation theorem.
2. In `martingale_truncatedMass`, the `hma`/`hmb` observations use it to
   prove adaptation in the *generation* filtration. The private
   `lintegral_generation_test` also factors its indicator through that history.
   Merely deleting it would leave both obligations unproved. A conditional
   identity given `F_L` does not assert generation adaptation of these variables.

`LocalBias/StoppingLine/Conditional` instead invokes the existing
`State.condLExp_on_optionalLine`, which conditions a whole actual descendant
subtree on the optional-line information. Local-bias normalization gives

`E[1_(u∈L) C_u W_(m_u)(T_u) | F_L] = 1_(u∈L) C_u`.

Here `C_u` is any nonnegative stopped-measurable coefficient, `m_u` any
stopped-measurable finite integer depth (not necessarily bounded), and nonzero
coefficients have present eligible inherited states almost surely. Initial roots
may have any joint law and the root set is arbitrary. Coefficients may be
infinite; no integrability, standard Borel hypothesis or selector from an empty
line is required. The countable-family theorem uses native `condLExp_tsum`;
there is no second conditional-law proof. No injectivity is imposed on a tested
family because both sides count the same coefficients, including repetitions.

The actual-density interface derives its data rather than adding unproved
boundary hypotheses. `measurable_addressWeight_ancestralPast` in `LocalBias/Weight/Ancestral`
proves by the existing address recursion that its factors use only strict
ancestors' reproduction information, even when a density reads an entire family.
The existing `Tree.IsOptionalLine.measurable_boundary_state` censors this product
outside boundary membership to obtain `measurable_boundaryWeight`.
`LocalBias.ae_addressWeight_supported` derives eligible endpoint support from
the existing fixed-address density formula: its nonnegative weighted integral
on the ineligible endpoint event is zero. This is not a second probabilistic
support induction. Consequently an eligible single-root original process has

`E[∑_(u∈L) R_u W_(m_u)(T_u) | F_L] = ∑_(u∈L) R_u`

for an arbitrary optional line. This is a conditional boundary-continuation
mass decomposition, using the actual original generation-path law identified
with the existing `State.treeKernel`; no new branching process or mass law is
constructed. General correlated-root laws remain covered by the coefficient
interface with its explicit support condition.

The regression constructs an optional cut which includes a left child according
to the next generation's state on the right branch, or is empty. It formally
proves that this cut is not simple in `Filtration.piLE`, by two paths with the
same first-generation history and different right-branch futures. The complete
actual-density conditional formula applies to it without an `IsSimple` premise.
This is a structural example about the canonical information, not a claim that
simplicity is necessary for every particular process or every version modulo
null sets.

The resulting formula is the normalized subtree-mean ingredient of
Biggins–Kyprianou (2004), Lemma 14.2, p. 578. The displayed source formula
`E[W_n | F_L] = W_(L_n)` additionally requires the deterministic decomposition
of `W_n` over cut ancestors and an observable uncut remainder; that assembly is
not silently equated with the new continuation formula. Likewise, ordinary
strong branching does not alone identify the *biased whole-tree* law outside
a fixed descendant subtree. The unrestricted entrance-probability many-to-one
identity still requires this complementary-information density extension.
No counterexample to that possible extension is claimed; the generation
condition is retained in the existing finite-history entry until it is proved.

Pinned Mathlib `26573066084e6e2aa8526ea358bc43b66d96f970` provides
`condLExp_tsum`, `measurable_from_prod_countable_left`, `lintegral_const_mul`,
`lintegral_eq_zero_iff` and the existing native conditional expectation.
The only probabilistic input is the already proved arbitrary-optional-line
strong branching law; its implementation and the old simple-line theorem
are not duplicated or given stronger assumptions. All supporting calculations
are private/local, while the complete measurable-density and conditional-mass
interfaces remain outside `Lemmas/`. The line subject has four direct modules.

The ancestral-information observation is in `LocalBias/Weight/Ancestral`, not
in the core `Weight` module: the latter and finite-history many-to-one must not
acquire a dependency on line information. `Weight.lean` remains its substantive
core construction interface beside the semantic observation directory. The
import-boundary checks enforce this separation; no boundary rule is relaxed.
