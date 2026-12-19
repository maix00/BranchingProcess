# Third-party notices

Mathlib and BrownianMotion are external pinned Git dependencies with their own
licences and attribution. Source adaptations retain their module headers and
`docs/third_party/LeanLevy/` provenance. The repository split adds no third-party
mathematical code and does not change existing author credits.

### BrownianMotion Lean 4.37 compatibility pin

The BrownianMotion fork pin is a narrow downstream compatibility patch to
upstream revision `8fd8dc52830cdd07cf9cc8eadd533e284425fa6f`. It supports the
dependency closure imported by BranchingProcess:
`BrownianMotion.Choquet.Capacity` and
`BrownianMotion.Gaussian.BrownianMotion`, with Lean 4.37.0 and Mathlib
`b19a33db3379b26e9dd8e640ee93c4f0548fca0a`.
The pin is not a standalone port of the complete BrownianMotion umbrella
target; other modules are outside this compatibility patch.
