# Reusable mathematical scaffolds

Scaffolds are grouped by mathematical subject rather than manuscript order.
They have generic mathematical hypotheses and do not encode an initialization
event or a GD trajectory. MMNN-specific event and schedule adapters stay outside
this directory, even when several paper modules reuse them.

## Probability / concentration

Import `MMNNTrain.Scaffold.Probability.Concentration.HilbertBernstein` for
the Hilbert norm-cosh estimates and the Chernoff conversion to a Bernstein tail.
The tail theorem `measureReal_norm_ge_le_of_cosh_mgf_bernstein` takes the
integrability and cosh-MGF estimate as explicit hypotheses; it must not be
described as the whole independent-increments Bernstein theorem on its own.

Import `MMNNTrain.Scaffold.Probability.Concentration.HilbertBernsteinProduct`
for `hilbertBernstein_coshNormSum_pi_integrable_and_bound`, which iterates a
uniform one-coordinate cosh integral bound over a finite product law.

## Analysis / inequalities

Import `MMNNTrain.Scaffold.Analysis.Inequalities.FiniteHilbertRpow` for
`sqrt_sum_sq_rpow_le_card_mul_sum_rpow`: for nonnegative coordinates and
`p ≥ 2`, the Euclidean norm to power `p` is bounded by the cardinality factor
times the sum of coordinate powers. The finite-product specialization reuses
the generic result.

The declaration namespace remains `MMNNTrain`; moving modules does not rename
their public mathematical declarations. Existing theorem statements and proofs
are preserved. No compatibility Lean files were added at the old locations.

The remaining generic modules are grouped under Analysis, LinearAlgebra,
OperatorTheory/Ridge, and Probability/{Conditioning,Concentration,Gaussian,SmallBall}.
All local scaffold imports stay inside this directory. Model-dependent helpers
live under Model/MathematicalAdapters instead.
Prefer a Mathlib theorem when one already supplies the needed statement.

See [README.md](../../README.md) for the taxonomy,
companion merges, and verification status.

The paper-to-declaration index is [PAPER_THEOREM_INDEX.md](../../PAPER_THEOREM_INDEX.md).
