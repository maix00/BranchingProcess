# Optional-line compensation and conditional finite-generation mass

Audit updated: 2026-11-30. Pinned Mathlib:
`26573066084e6e2aa8526ea358bc43b66d96f970`.

## Sources and current scope

J. D. Biggins and A. E. Kyprianou, *Measure change in multitype branching*,
*Advances in Applied Probability* 36 (2004), 544–581,
[DOI](https://doi.org/10.1239/aap/1086957585),
[published author PDF](https://warwick.ac.uk/fac/sci/statistics/staff/academic-research/kyprianou/BK2004.pdf),
§14, Lemma 14.1, pp. 577–578; Lemma 14.2, p. 578; Lemma 14.3,
pp. 578–579. The published text of Lemma 14.2 explicitly allows non-simple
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

## Separate remaining obligations

The two gaps named in this task are closed by the entries above. This does not
by itself identify the a.s. limit of generation-truncated mass with `W_L`, or
prove every line-indexed optional-sampling theorem: expectation preservation and
appropriate limiting hypotheses must still be established for those statements.
Continuous-time life-history models are also outside this canonical discrete
state-kernel construction. No production theorem claims those extensions.
