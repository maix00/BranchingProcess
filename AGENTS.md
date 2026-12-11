# Working in Core

Read [CONTRIBUTING.md](CONTRIBUTING.md), the [abstraction review](docs/development/ABSTRACTION_REVIEW.md),
[module conventions](docs/development/MODULE_CONVENTIONS.md) and [verification guide](docs/development/VERIFICATION.md).
These are authoritative; this file is an entry point, not a second specification.

1. Read the exact reference statement and proof before formalizing it.
2. Search pinned Mathlib, Core and the Research source reproductions. Core never imports Research.
3. Compare objects, hypotheses, quantifiers and conclusions before choosing an existing result.
4. Reuse the most general applicable proof; generalize only for a real mathematical need.
   Preserve displaced reference arguments in Research and state source differences explicitly.
5. Follow the module conventions for source attribution, AI contribution and Research metadata links.
   Choose the semantic owner, namespace and public interface before adding modules.
   Keep local helpers private; use `Lemmas/` only for non-reusable proof support.
6. Compile affected entries and check actual callers and axioms. Run full checks when the
   authoritative verification guide requires them; never report an unfinished check as passed.

For example, a countable-index MRCA theorem already covers natural indices: instantiate it,
do not prove it again. For real x <= y, the opposite bound -y <= -x follows by reversing
order: check the dual interface before copying an upper-bound proof into a lower-bound file.

Do not add assumptions that restate the target, parallel implementations, compatibility
aliases or process-only audit documents. Do not modify frozen thesis sources or PDFs.
