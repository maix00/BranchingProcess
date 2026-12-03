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
The old `prepare.py` is the initial read-only export experiment, not a release
packager or a way around whole-source checks.

Remaining release obligations: port the 202 missing module headers with correct
visibility; migrate CI vendor paths before integrating the dependency layout;
complete the original research Challenges and model-to-statement adapters;
validate metadata schema and the Linux sandboxed comparator. Selecting a nested
project or naming a thin wrapper does not exempt its substantive source from
Palomar's whole-repository source requirements.

Official policy checked 2026-12-03:
https://palomar-registry.org/how-to-submit and
https://github.com/PalomarRegistry/PalomarPolicy/blob/main/CONTRIBUTING.md .
