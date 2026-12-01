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

Ancestral precedence in the sampling signatures is pointwise on canonical
state-tree realizations, as in the existing stopped-information monotonicity
interface. An extension allowing only almost-sure precedence would need an
appropriate completed-information or null-modification argument and is not
claimed here. This is an explicit interface boundary, not a necessity claim.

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

## Next dependency: Kyprianou (2000)

A. E. Kyprianou, *Martingale convergence and the stopped branching random walk*,
Probability Theory and Related Fields 116 (2000), 405–419,
[DOI](https://doi.org/10.1007/s004409900036), was checked in the preserved
published PDF: Definition 3, pp. 409–410; Lemma 5, pp. 410–411; Theorem 6,
pp. 411–413; Corollaries 7–8, p. 413; Theorem 9, p. 414.

1. Theorem 6 and Corollary 7's expected-mass/entrance core already have the
   stronger general local-bias optional-line owner. A remaining adapter must
   identify the source's **L¹-dissection** (vanishing expected unexited mass)
   with this criterion. Check the convention carefully: `unexitedMass n`
   excludes strict ancestors, whereas the source's `A_L(n)` also excludes the
   node itself. Its generation-line contribution must be removed before an
   exact formula is claimed. This is a missing identification, not a second
   random-line definition.
2. Corollary 8's mean-one martingale part now follows from
   `martingale_optionalMass` once the dissection criterion is transported.
   The non-preserving supermartingale case needs a conditional mass inequality;
   it is not asserted by the new equality theorem. The source's almost-sure
   dissection and its descendant-line partition requirement are distinct from
   arbitrary optionality; its Lemma 4 explicitly warns about this distinction.
3. Increasing-line convergence to the **ordinary generation limit**, and
   Theorem 9's iff involving the additive model's log moment and strict drift,
   remain open. The new finite-generation truncation limit identifies `W_L`
   for one line, not a limit over an increasing family of lines. Those results
   require the appropriate information exhaustion, escape/coverage and UI
   hypotheses; none is silently supplied by mean one at every line.

One additional source assertion remains separate: the general optionality of
`L∧n` for a **simple optional** `L` is still only implemented for the ancestral-
observable subclass in `Process/Tree/Line/Truncation.lean`. The new limit and
sampling proofs do not assume it and do not close that classification assertion.

These are the next source-specific obligations. Continuous-time life-history
models remain outside this discrete state-kernel realization. No thesis source
or PDF was changed in this work.
