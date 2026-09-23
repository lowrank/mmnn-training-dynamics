# CI recovery checkpoint (2026-09-23)

The changed-file CI run for `a1d9c63` failed in
`InitializationFiniteGaussianSynthesisNormTail.lean`: the proof referenced
`norm_sq_le_covarianceBound_add_mul_finiteRankCovarianceResolvent_quadratic`,
which existed only in uncommitted local changes to
`FiniteSourceRidgeQuadraticSpectral.lean`.

The repaired proof uses the already committed ridge-shift inverse theorem to
show that the covariance resolvent of the zero map at ridge `1` is the
identity. This gives the exact norm-square comparison without importing the
uncommitted lemma. The changed target builds under Lean 4.34.0-rc2, and its
declaration uses only standard axioms. Hosted CI has not yet been rerun on
this repair.
