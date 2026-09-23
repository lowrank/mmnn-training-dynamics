# Adapted determinant budget checkpoint (2026-09-23)

`InitializationKernelAdaptedChordGridScaledFactorialBudgetSlack.lean` closes the
scalar determinant-error calibration: a common tolerance
`a ≤ min 1 (d / 10000000000)` bounds the six zero-Taylor-error terms, and a
finite Taylor degree then meets the determinant budget. A second theorem
selects the source and kernel meshes automatically from the remaining
profile-deviation and energy-tail bounds.

The named Lake target builds under Lean 4.34.0-rc2. Its three declarations
use only standard axioms. This is not the unconditional manuscript theorem.
The next quantitative step is to prove the profile-deviation and energy-tail
bounds simultaneously at logarithmic rank, with a failure budget small enough
to survive the endpoint-grid cardinality factor.
