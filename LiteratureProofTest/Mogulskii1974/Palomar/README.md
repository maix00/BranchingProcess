# Local Palomar pipeline fixture

Formal submission priority is the original N-BRW L¹ endpoint limits and speed
results, not Mogulskii. This directory is retained only as a verified local
pipeline fixture under its actual bibliographic owner.

`FiniteVariance/` contains `.lean.in` source templates, comparator configuration,
v0.4 metadata and a materializer. Run `python3
LiteratureProofTest/Mogulskii1974/Palomar/FiniteVariance/materialize.py`, then build
Challenge and Solution separately in `.lake/palomar-candidate`. The deliberate
Challenge hole never enters ordinary literature globs or axiom regressions.
Solution calls the production continuous-corridor theorem after proving exact
equality of the explicitly stated event, including its terminal-left endpoint.
No mathematical proof was duplicated or replaced.

The local comparator accepted equal types, the Solution proof and the three
standard axioms. macOS cannot run its Linux `bwrap` sandbox; the local invocation
used `--inadvisably-no-sandbox` and is not an official Palomar verification.
Logs reside under `.lake/palomar-*`. No submission has been made.

The preparation branch uses canonical Mathlib fixed at
`26573066084e6e2aa8526ea358bc43b66d96f970` and BrownianMotion fixed at
`baaa2468da869e15e1654cbe416e55a5dc9d08b5`, both on Lean `v4.36.0-rc2`.
The BrownianMotion fork commit changes only its dependency manifest relative to
`8fd8dc52830cdd07cf9cc8eadd533e284425fa6f`. The canonical Mathlib SHA is publicly
retrievable; no Mathlib upgrade was made. Root Apache-2.0 LICENSE is present.
The initial export experiment has been removed; the root Lakefile/manifest
are the single dependency interface. The fixture materializer only creates its
independent local comparison project.

The 202 legacy module headers and their visibility/import dependencies have
been migrated. All 2,228 tracked Lean sources passed the native header audit,
line cap and symlink checks. Full required checks (193 tests), the 17 independent
literature checks, and the fixture's v0.4 metadata schema validation passed.
CI now materializes fixed Git dependencies before restoring their build caches.

Remaining release obligations: complete the original-model research Challenges
and their proved model adapters, coordinate the BranchProc root/declaration move,
and obtain official Linux-sandboxed verification. Selecting a nested
project or naming a thin wrapper does not exempt its substantive source from
Palomar's whole-repository source requirements.

Official policy checked 2026-12-03:
https://palomar-registry.org/how-to-submit and
https://github.com/PalomarRegistry/PalomarPolicy/blob/main/CONTRIBUTING.md .
