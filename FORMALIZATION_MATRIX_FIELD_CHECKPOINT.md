# Initialized matrix-field checkpoint (2026-09-25)

The following named Lean 4.34.0-rc2 targets passed local `.olean` builds with
only the standard axioms (`propext`, `Classical.choice`, `Quot.sound`) and no
`sorryAx`:

- `InitializationPostKickMatrixFieldFiniteGridPositiveVarianceTail`: a
  conditional finite-grid Gaussian union at one strictly positive variance
  cap, valid even when an exact site variance is zero.
- `InitializationPostKickMatrixFieldUniformBallPositiveVarianceTail`: a
  deterministic fine-grid transfer and the resulting uniform hidden-ball tail.
- `InitializationPostKickMatrixFieldConcreteUniformTail`: specializes the
  variance and row-norm assumptions to the manuscript's measurable outer-row
  fourth-moment event.
- `InitializationPostKickFineGridEntropyCalibration`,
  `InitializationPostKickFineGridGaussianCharge`,
  `InitializationPostKickFineGridVarianceCharge`, and
  `InitializationPostKickMatrixFieldGaussianThreshold`: bound the paired-grid
  cardinality by `n^(15r)` under explicit mesh/radius conditions and choose an
  explicit Gaussian threshold of order `sqrt(log n / r)` whose grid charge is
  at most the requested inverse-logarithmic tolerance.

This is **not** the manuscript's full uniform initialized-field lemma. The
first vector field remains to be assembled; the amplitude-shell inverse-log
tail and the scheduled radius/mesh conditions still need to be joined to the
concrete matrix-field probability theorem. The target-ridge, common-event,
and stopped-trajectory conclusions of the main theorem remain open. Named
target verification does not certify the current dirty worktree or a full
project build.
