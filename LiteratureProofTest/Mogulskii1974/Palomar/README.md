# Mogul'skii Palomar preparation

Status: dependency staging only; no verified Challenge/Solution pair or registry submission.
Base: `aba5d25be680b6aa8078cdd02c2a129f9b9ee6a0`.

This directory owns independent statements and comparison entries for published
results. Its sibling literature modules preserve reference-specific proof routes.
Production mathematics remains in its mathematical owners; neither production nor
ordinary regressions may depend on a Palomar Challenge. A proved adapter can be
shared only when it stays in production and the Challenge does not import it.
Challenge placeholders are never evidence for the zero-unapproved-axiom audit.

Until a dedicated Lake project and explicit targets are verified, retain statement
drafts with a non-`.lean` extension. The root literature globs recursively include
Lean files, while Palomar scans every regular Lean file in the submitted snapshot,
even files not reached by Solution. Selecting one comparator does not exempt the
rest of the repository from that scan. Do not add an unfinished Challenge to the
ordinary literature registry or weaken its axiom policy.

## Reversible dependency experiment

Run `python3 LiteratureProofTest/Mogulskii1974/Palomar/prepare.py NEW_DIRECTORY`.
It exports committed source only, refuses an existing destination, removes the
submodule declaration and replaces both direct requirements by fixed Git pins.
The source checkout and its Lake files are unchanged. The export has no Git history
and is not a submission-ready repository. Its manifest preserves transitive pins.

- Lean: `v4.36.0-rc2`, above the official minimum `v4.35.0-rc2` checked 2026-12-03.
- Canonical Mathlib: `26573066084e6e2aa8526ea358bc43b66d96f970`.
- BrownianMotion fork: `baaa2468da869e15e1654cbe416e55a5dc9d08b5`.
  That commit changes only its dependency manifest relative to parent `8fd8dc5`;
  it aligns Mathlib/importGraph/batteries. A complete upstream ancestry comparison
  and exported build remain required; this observation does not certify the fork.
- Root Apache-2.0 LICENSE exists in this standalone repository. The older
  dissertation checkout's nested-license finding does not apply to this base.

The canonical Mathlib SHA is publicly retrievable with the matching toolchain.
Do not upgrade Mathlib merely to introduce Palomar. Tau Ceti snapshot
`759adc0d1492c0df6b270bb4bf3de2269ed7ae7a` uses `v4.37.0-rc1`; it is unnecessary
for the proposed statement and is not included.

## Candidate and remaining work

Prefer the existing Theorem 3 centered finite-variance continuous-corridor rate as
an explicitly labelled first entry, not as a claim to cover general Theorem 4.
Use `centeredFiniteVariance_sourceRelativeContinuousBoundaryProbabilityRate` in
`Probability.Process.RandomWalk.SmallDeviation.Mogulskii.Stable.Discrete.FromIncrementLaw.Normal.ContinuousBoundary`.
The independent statement must spell out iid real increments, zero mean, finite
positive second moment, width tending to infinity and negligible against sqrt(n),
strictly separated continuous boundaries containing zero initially, and the
terminal-left path convention. Its rate is minus pi squared times variance/2
multiplied by the integral of inverse squared corridor width.

Before adding a comparator: express that event using only Mathlib definitions;
prove its equality to the production terminal-left event, including the endpoint;
compile Solution and inspect transitive axioms. Do not silently replace relative
path classes by measurable arbitrary sets. General Theorem 4 is a later independent
entry requiring the exact stable-attraction, index-one centering and relative-M
approximation definitions. No source-specific argument is copied into Solution.

The scanned base has 2,228 owned Lean files, 202 without a `module` line in the first
12 lines (179 required tests, 15 production, seven literature tests, one script).
This textual precheck is not Lean's header parser. A thin wrapper naming the
unmodified substantive repository does not bypass Palomar's whole-source checks.

Next: verify the exported pinned build and fork provenance, port source visibility
where required, then create a separate nested project here with explicit Challenge,
Solution, comparator and honest v0.4 metadata. Metadata must state provenance,
automation and unreviewed scope; do not invent a reviewer or authorization record.
No extra CI gate is needed for the production library.

Official rules checked: https://palomar-registry.org/how-to-submit and
https://github.com/PalomarRegistry/PalomarPolicy/blob/main/CONTRIBUTING.md .
