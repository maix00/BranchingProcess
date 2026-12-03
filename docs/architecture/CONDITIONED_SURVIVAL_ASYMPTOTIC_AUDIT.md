# Conditioned-walk survival normalizer: source and remaining proof

Audit date: 2026-12-03. Source baseline: `59727f737`; pinned Mathlib:
`26573066084e6e2aa8526ea358bc43b66d96f970`.
The survival asymptotic remains open. The subsequent bounded implementation
adds the formal ordinary generating-function identity described below; it does
not claim an analytic or Tauberian conclusion.

## Object and exact source statement

Let the original iid increment law be ν, set S₀ = 0, and write

\[
 C_n=\{S_1\ge0,\ldots,S_n\ge0\},\qquad
 q_n=\mathbb P_\nu(C_n),\qquad
 T_1=\inf\{j\ge1:S_j<0\}.
\]

Then qₙ = Pν(T₁ > n). This is the normalizer under the **original** law;
under the finite-horizon law conditioned on Cₙ, that event has probability one.
The strict descending time corresponds to nonnegative survival. Replacing
`< 0` by `≤ 0` changes the object when sums can be zero.

The published reference is Caravenna–Chaumont, *Invariance principles for
random walks conditioned to stay positive*, Ann. Inst. H. Poincaré Probab.
Statist. 44(1) (2008), 170–190, DOI 10.1214/07-AIHP119,
[Lemma 2.1, (2.1)–(2.3), p. 175](https://chaumont.pages.math.cnrs.fr/rpdfiles/carcha.pdf).
Its hypothesis is uncentered attraction Sₙ/aₙ ⇒ Y₁, where Y is stable of
index α ∈ (0,2] and ρ = P(Y₁ ≥ 0) ∈ (0,1). Put β := 1 − ρ.
For the strict descending ladder process (Tₖ,Hₖ), it obtains normings b,c with

\[
 b\in RV_{1/\beta},\quad c=a\circ b\in RV_{1/(\alpha\beta)},\qquad
 V(x):=\sum_{k\ge0}\mathbb P(H_k\le x)\sim C_1c^{-1}(x),\quad
 q_n\sim\frac{C_2}{b^{-1}(n)},\quad C_1,C_2>0.
\]

The inverses here are the source's compatible monotone normings, not
independently chosen scales. In particular q is regularly varying with index
−β = ρ − 1. This regular-variation statement, its calibrated equivalent above,
and the joint normalization qₙV(aₙ) are distinct obligations. Merely proving
regular variation of index −1/2 must not be reported as proving an equivalent
with a fixed multiple of n⁻¹ᐟ². A polynomial lower bound is weaker still.
Finite-horizon meander convergence, source (3.3), is also a separate statement.

## Source proof and conventions that must survive translation

Lemma 2.1 first uses attraction of the ladder pair: T₁ has positive-stable
index β, and H₁ has index αβ. Its proof cites joint ladder-variable results
and then renewal/tail Tauberian theorems (Bingham–Goldie–Teugels §§8.2, 8.8;
Feller Vol. II §XIII.6). At αβ = 1 the height limit is the unit point mass,
not a nondegenerate stable law. This includes the Gaussian case α = 2,
ρ = 1/2; excluding this endpoint would discard the finite-variance application.

A precise cited ladder source is Doney, *Spitzer's condition and ladder
variables in random walks*, Probab. Theory Relat. Fields 101 (1995),
577–580, DOI 10.1007/BF01202785,
[Theorems 1–2, pp. 578–579](https://link.springer.com/content/pdf/10.1007/BF01202785.pdf).
Theorem 2 concerns strict **ascending** times; apply it to the reflected walk
for descending times and check the zero-event convention. Its displayed
non-lattice/lattice-span-one convention must be handled by the appropriate
version or rescaling, not added to a general iid public interface as a new
aperiodicity assumption. Its norming letters differ from those in Lemma 2.1.
Theorem 1 identifies pointwise and Cesàro sign limits; the implication from
Spitzer's condition to ladder-time attraction is an additional fluctuation
result, not a consequence of the CLT alone.

## Existing owners and their actual conclusions

Paths below are relative to the library root. Unless qualified otherwise,
random-walk modules belong to `BranchProc.ProbabilityTheory.RandomWalk`.

| Existing owner | Available result and boundary |
| --- | --- |
| `BranchProc/Probability/Process/RandomWalk/Fluctuation/FiniteVarianceSignLimit.lean` | `tendsto_positivePartialSumProbability_half`, `tendsto_nonnegativePartialSumProbability_half` and the Cesàro strict-sign version, from centered positive finite variance. These give sign limits, not survival rates. |
| `Fluctuation/Ladder/Descending/LocalTime.lean` under the same random-walk path | `measure_survival_eq_firstDescendingLadderTime_gt` identifies the exact survival event and first strict descending time. |
| `Fluctuation/Ladder/Descending/FiniteVariance.lean` | `measure_firstDescendingLadderTime_eq_top_zero_of_centeredSecondMoment` gives a.s. finite T₁. The unit-variance survival-to-zero result is also proved; neither gives a rate. |
| `Fluctuation/Ladder/Descending/StableAttraction.lean` | `firstDescendingLadderTimeTailReal_regularVariation_of_stableAttraction` proves tail regular variation **assuming attraction of the law of T₁ itself** and a.s. finiteness. Its attraction input is not an assumption on ν. |
| `BranchProc/Probability/Distributions/Stable/Attraction/NormingRatios/Tauberian.lean` | Native stable-attraction tail tools already include `IsInDomainOfAttractionAlong.tendsto_twoSidedTail_div_cosineDefect`. Reuse these for tail normalization once ladder attraction is proved; do not rebuild stable tail analysis. |
| `BranchProc/Analysis/Asymptotics/RegularVariation/{AsymptoticInverse,MonotoneDensity}.lean` | Inverse-scale transfer and continuous monotone-density tools exist. They are not a discrete power-series Karamata theorem. |
| `Fluctuation/SparreAndersen/Survival/Recurrence.lean` | `measureReal_nonnegative_endpoint_recurrence` is a finite coefficient recurrence. Its formal generating-function consequence is now proved in the sibling `GeneratingFunction.lean`; analytic evaluation and coefficient asymptotics remain open. |
| `Fluctuation/Ladder/Descending/RenewalFunction.lean` | V is defined as an ENNReal sum, with measurability, monotonicity and counting identities. Finiteness, renewal asymptotics and killed-walk harmonicity are not established by those definitions. |
| `BranchProc/Probability/Process/RandomWalk/Kernel/Markov/Stopping.lean` and `BranchProc/Probability/Sequence/IID/Blocks/StoppingTime.lean` | Native strong Markov/fresh-block tools already exist, without moments. Reuse them for ladder regeneration. |
| `BranchProc/Probability/Process/RandomWalk/FunctionalLimit/Conditioned/Meander/FiniteVariance.lean` | `tendstoInDistribution_survivalConditionedPath_meander_of_centeredSecondMoment` is proved. It does not provide the missing normalizer or the infinite-horizon V-transform. |

The ladder-time real-valued map sends infinity to zero. Tail transport is
therefore used only after a.s. finiteness. Likewise, replacing an extended
ladder stopping time by `untopD 0` does not automatically give a stopping time:
the infinity event need not be observable at time zero. Establish prefix
stopping measurability and use finite-cell/truncation arguments with the existing
native interfaces. Do not introduce a second filtration or restart construction.

## Minimal remaining proof chain and stopping point

1. **First missing mathematical bridge:** derive attraction of the first
   strict descending ladder-time law from original iid increment assumptions.
   In the finite-variance case the sign limit and a.s. finiteness are already
   available; the Spitzer/ladder-attraction step is not. In the general stable
   case derive the needed sign and oscillation/finiteness facts as well.
   Follow the cited fluctuation/ladder proof, checking strict versus weak
   conventions, rather than assuming the desired ladder-law attraction.
2. Apply the existing ladder tail theorem at index β ∈ (0,1), then transfer
   the real tail back to integer qₙ using the existing exact event identity.
   This closes regular variation only after step 1. To obtain source (2.3)
   with the *same* norming b, also identify its tail constant and inverse scale,
   reusing the existing stable-tail and regular-variation owners.
3. Only for the full Lemma 2.1/joint conditioning normalization, add the
   height/renewal branch, its αβ = 1 relative-stability case and compatible
   c = a ∘ b. Do not make the entire height theory a prerequisite for the
   time-tail-only result. A full infinite-horizon conditioned-walk interface
   additionally needs finite positive V and its killed-kernel harmonicity.

A natural weaker eventual interface is a sign/Spitzer-condition theorem, with
finite variance and stable attraction derived as applications. This remains a
prospective interface. The finite recurrence now gives the **formal** identity

\[
 \sum_{n\ge0}q_nX^n
 =\exp\left(\sum_{n\ge1}\frac{\mathbb P(S_n\ge0)}n X^n\right).
\]

`BranchProc.ProbabilityTheory.RandomWalk.nonnegativeSurvival_generatingFunction` in
`BranchProc/Probability/Process/RandomWalk/Fluctuation/SparreAndersen/Survival/GeneratingFunction.lean`
proves this for every probability increment law, with nonnegative inequalities
on both sides, no moments and no lattice restrictions. It follows the existing
finite coefficient proof of Bauer–Godrèche–Luck (1999), (2.1)–(2.2), Appendix A
(A.7)–(A.8), DOI 10.1023/A:1004636216365. The universal coefficient-to-exponential
step is `BranchProc.PowerSeries.mk_eq_exp_subst_of_convolution` in
`BranchProc/Algebra/PowerSeries/Exponential.lean`, over any characteristic-zero field.
Formal differential uniqueness only requires an additively torsion-free
commutative semiring; exponential substitution uses a commutative rational
algebra. Both reuse native Mathlib power series and the chain rule.
The probability specialization reuses the finite recurrence: with Q = ∑qₙXⁿ
and H = ∑ₙ≥₁pₙXⁿ/n it gives Q′ = QH′, Q(0) = 1 and H(0) = 0.
Native exponential substitution solves that equation; formal coefficient
induction proves uniqueness. There is no second composition proof or replacement
of the ladder model.

**Remaining:** the equality is in native `PowerSeries`, not an equality of real
`tsum` values at 0 ≤ z < 1. Convergence/evaluation and the discrete Tauberian
implication are not proved by formal substitution. Searches of the pinned
Mathlib and owned sources found no matching public Wiener–Hopf/ladder-attraction
or discrete power-series Tauberian entry directly closing step 1. No new
Tauberian, height/renewal or survival-asymptotic framework is started this round.
The closed Mogulskii path-class rates do not supply this half-line normalizer:
its path starts on the boundary and the required polynomial normalization is
not the positive-energy two-sided small-deviation rate already proved.

**Stopping point:** the formal generating-function bridge is complete, but
step 1 and the calibrated asymptotic are not closed. No target conclusion is moved
into a hypothesis and no new parallel API is introduced. Future reusable ladder
results belong under `RandomWalk/Fluctuation/Ladder`; conditioned-law applications
reuse that owner. Any generic Tauberian result belongs in analysis. Single-file
support remains private; only nonreusable cross-file support belongs in the
owner's single `Lemmas` grouping. The reusable algebraic bridge stays outside
`Lemmas`; the probability entry stays beside the recurrence. No new probability-law definitions are added.

## Verification scope

The initial audit-only commit `85c06632` passed the prose-only check with an
empty build plan. That result does not certify the subsequent Lean addition.
The implementation regression
`BranchingProcessTest/Probability/RandomWalk/SurvivalGeneratingFunction.lean`
checks all-zero increments (atoms at zero must survive) and a signed rational
coefficient example; it audits all four new public declarations against the
shared axiom registry. Full required verification is run for the public addition.
Thesis sources, PDFs, dependency pins and main remain unchanged.

Final required command:
`python3 scripts/check.py --scope full --output-dir .lake/survival-generating-function-final-required`.
All six steps returned exit 0: 67 tooling tests, the full 12,399-task build,
visualizer validation, all 187 Lean regressions and their axiom audits, import
boundaries, and Mathlib style checks on 1,974 production modules. The earlier
`.lake/survival-generating-function-required` attempt failed after a signature
change during its run left the new natural-coefficient test reading the old
compiled interface. The affected modules were rebuilt, the regression passed,
and the entire required command above was rerun on the final Lean sources;
no heartbeat limit or mathematical assumption was increased.

Independent advisory command:
`python3 scripts/check.py --scope literature --output-dir .lake/survival-generating-function-literature`
returned exit 0 for all 17 registered literature-proof entries. This does not
claim a new analytic generating-function or ladder-attraction proof.

## Bounded follow-up: analytic evaluation on the unit interval

Baseline: `3bed80055898e5186699ddd66a6bdbd16cc5b1e2` (same pinned Mathlib).
The follow-up inspection does **not** complete analytic evaluation. It changes
no Lean declaration and starts no Tauberian or new power-series framework.

Write Q(z) = ∑ₙ≥₀qₙzⁿ and H(z) = ∑ₙ≥₁pₙzⁿ/n. Since both finite-event
probabilities lie in [0,1], for 0 ≤ z < 1 the absolute terms of both series
are bounded by zⁿ (with the zeroth H coefficient zero). Thus geometric
comparison supplies their convergence. Convergence of the two displayed
series alone is not a Lean justification for applying a ring homomorphism
to every formal series or interchanging exponential substitution and summation.

### Pinned APIs and the exact mismatch

- `Mathlib/RingTheory/PowerSeries/Evaluation.lean` defines `eval₂`, `aeval`
  and `eval₂_eq_tsum`. Its multiplicative evaluation theory requires a
  complete separated algebra with `IsLinearTopology S S`: a neighborhood basis
  of ideals. The usual real topology is not such a topology. The condition
  `|z| < 1`, even though powers of z tend to zero, does not discharge this
  hypothesis. Do not use that evaluator by introducing a false topology instance
  or silently evaluating only at z = 0.
- `Mathlib/Analysis/Analytic/OfScalars.lean` already owns the native analytic
  scalar series: `FormalMultilinearSeries.ofScalars`, `ofScalarsSum`,
  `ofScalars_sum_eq` and `coeff_ofScalars`. Together with
  `FormalMultilinearSeries.le_radius_of_bound` in `ConvergenceRadius.lean`,
  these provide a suitable existing representation and radius bounds.
  They are not the same type as ring-theoretic `PowerSeries`.
- `Mathlib/Analysis/Calculus/FDeriv/Analytic.lean` supplies
  `FormalMultilinearSeries.hasFDerivAt_sum`. Alternatively,
  `hasDerivAt_tsum_of_isPreconnected` in `Calculus/SmoothSeries.lean`
  justifies differentiation from summable derivative majorants.
- `Mathlib/Analysis/Normed/Ring/InfiniteSum.lean` supplies
  `tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm` for the needed
  analytic Cauchy product. `IsOpen.is_const_of_deriv_eq_zero` in
  `Calculus/MeanValue.lean` supplies uniqueness after differentiation.

No directly applicable theorem identifying the real sum of the existing
formal exponential substitution with `Real.exp` was found in these pinned
sources or the owned library. This is a missing **interface proof**, not an
obstruction to the mathematical identity or evidence that the reference is wrong.
In particular, do not add `|H(z)| < 1`: the exponential has infinite radius,
and this extra condition is neither necessary nor supplied by the model.

### Smallest remaining analytic chain

For each fixed |z| < 1, choose |z| < r < 1. The bounds on the coefficients
control the derivative series uniformly on (-r,r) by multiples of the
summable series (n+1)rⁿ. Using the native analytic tools above, identify

\[
 Q'(z)=\sum_{n\ge0}(n+1)q_{n+1}z^n,\qquad
 H'(z)=\sum_{n\ge0}p_{n+1}z^n.
\]

Extract Q′ = QH′ formally from the already proved exponential identity using
native formal differentiation, then use the absolutely convergent Cauchy
product to obtain this equality for the real derivatives. Finally,

\[
 \frac{d}{dz}\bigl(Q(z)e^{-H(z)}\bigr)=0,\qquad
 Q(0)e^{-H(0)}=1
 \quad\Longrightarrow\quad Q(z)=e^{H(z)}\quad (|z|<1).
\]

This is the same logarithmic-derivative step as Bauer–Godrèche–Luck,
Appendix A, (A.8) and (A.2), with an integrating factor avoiding any need to assume
Q(z) is nonzero before the identity is established. A future implementation
should reuse native scalar series and the existing formal identity; it must
not repeat the finite composition proof, introduce a second series object,
or take these derivative identities or analytic evaluation as hypotheses of
the final probability theorem. The analytic bridge belongs in analysis if
independently reusable; its random-walk specialization stays with the current
survival generating-function entry. The bounded follow-up stops here, before
implementing this additional interface chain.

Follow-up verification:
`python3 scripts/check.py --output-dir .lake/survival-analytic-evaluation-audit`
returned exit 0 with an empty command plan for this Markdown-only change;
`git diff --check` passed. No Lean rebuild or new proof is claimed for this audit.
