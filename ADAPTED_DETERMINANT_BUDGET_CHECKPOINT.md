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

## Logarithmic-rank slack follow-up

`InitializationLogarithmicRankSourceProfileSlack.lean` now gives fixed positive
relative-band parameters whose profile deviation is eventually below any
specified positive tolerance. The new
`InitializationKernelAdaptedChordGridScaledFactorialLogarithmicSlack.lean`
combines this with the compiled width-energy decay and the mesh/degree
selector above. For every positive reference determinant floor and every
sufficiently large width, finite meshes and a Taylor degree satisfy the
adapted determinant comparison budget. The amplitude functions may vary with
width.

Both named targets build and their five declarations use only standard
axioms. The remaining probability problem is to choose the Gaussian entry
budget and relative-band charge so that the endpoint-grid union bound has
the manuscript inverse-logarithmic rate. The reference determinant floor
must also be inserted into this schedule theorem; the unconditional main
theorem remains open.

## Fixed endpoint grid

`InitializationKernelAdaptedChordGridFixedResolution.lean` now selects the
endpoint grid from the uniform positive reference determinant floor. Its
resolution is independent of width and satisfies the exact `1600 / N` mesh
condition in the compactified fifth-singular-margin theorem. Therefore the
endpoint-grid cardinality is a fixed factor: the per-node `20 / n` cosine
charge is not inflated by an `n²` grid. The named target builds and both
declarations use only standard axioms. Probability-rate calibration remains
open.

`InitializationKernelAdaptedChordGridCosineRate.lean` separately proves that
the exact fixed-grid cosine-image charge, including its `((N+1)^2)` factor,
is eventually below every inverse-logarithmic tail tolerance. This removes
the only `1/n` term from the unresolved rate ledger. Its named target builds
and both declarations use only standard axioms.

`InitializationKernelAdaptedChordGridScaledFactorialHoeffdingRate.lean`
normalizes the exact source and weighted-sine terms in the calibrated
factorial node charge to their exponential-width forms. By reusing the
earlier adapted-grid rate theorem, it proves their sum remains below every
inverse-logarithmic tolerance after multiplication by the fixed endpoint-
grid cardinality. The named target builds and all three declarations use
only standard axioms. The full combined failure budget, including Gaussian
entry and relative-band charges, has not yet been closed.
