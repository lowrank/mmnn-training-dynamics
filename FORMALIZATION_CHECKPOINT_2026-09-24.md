# Formalization checkpoint — 2026-09-24

Lean toolchain: `leanprover/lean4:v4.34.0-rc2`. This checkpoint concerns the
compactified chord-jet Gaussian-field route in `MMNN_GD.tex`. It does **not**
claim that the manuscript's main theorem is formalized.

## Verified components

- All ten compactified chord source tests are jointly continuous. The
  corresponding frozen coefficient fields have continuous chart representatives
  and explicit endpoint derivatives through total order three. The extra
  commuting mixed-partial edge needed by the rectangle estimate is also
  proved. The actual selected coefficient energy integrates over the full
  product chart with a width-free bound.
- The normalized-source `L²` lift of a jointly continuous scalar field has
  derivative equal to the lift of its jointly continuous pointwise partial
  derivative. This supplies the one-dimensional section-differentiation tool.
- A dimension-free vector-valued `H¹ → C⁰` interval inequality, an iterated
  rectangle estimate under explicit section hypotheses, and a product-chart
  Fubini identity are proved.
- The actual phase-exposed normal tensor jet is conditionally Gaussian. Its
  covariance operator is exactly the environment-selected projected tensor
  Gram, with operator norm bounded by coefficient energy divided by `3r`.
  The normal conditional kernel is also identified as the projection of the
  independent flat outer-weight Gaussian product law.
- A finite Hilbert Gaussian Chernoff result converts column mass at most
  `3K` and covariance operator norm at most `K/r` into a `6K` squared-norm
  tail of at most `exp(-r)`.

The named Lean targets for these additions passed local targeted `lake build`
checks without `sorry`; printed axiom audits for the new principal results
show only `propext`, `Classical.choice`, and `Quot.sound`.

## Remaining closure path

1. Construct the actual finite synthesis from the normal outer-weight matrix
   into the chart `L²` ten-jet and prove its exact column-energy identity and
   conditional covariance bound in that Hilbert space.
2. Instantiate the rectangle estimate on that concrete jet, including both
   first-derivative fields, to obtain the deterministic `H³ → C¹` inequality
   with a dimension-independent constant.
3. Transfer the finite Chernoff tail from the independent Gaussian source to
   the actual conditional normal field, then combine it with the chart
   embedding and the manuscript's endpoint interpolation.
4. Integrate the resulting uniform-field event into the existing
   fixed-endpoint score, post-kick, and stopped-dynamics ledgers. Audit the
   final theorem for remaining conditional hypotheses and nonstandard axioms.

The earlier polynomial-grid union bound does not close the desired
inverse-log score estimate. The chart-field route above is intended to avoid
that loss; until steps 1–4 are verified, the final theorem remains open.
