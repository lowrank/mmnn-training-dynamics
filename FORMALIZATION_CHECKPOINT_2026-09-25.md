# Formalization checkpoint — 2026-09-25

`InitializationLowerCutoffFineRadiusCap.lean` sharpens the exposed lower-cutoff
finite-rank Gaussian amplitude radius from the earlier `n^(1/40)` cap to
`n^(1/100)` on the canonical logarithmic-rank and direct-Taylor schedules.
The proof uses the existing subpower bounds for rank, degree, and the Gaussian
logarithmic quantile. Combining this sharper radius with the already proved
adaptive cutoff-band Hilbert–Schmidt estimate gives the deterministic product
bound `20 * n^(-1/400)`. This is the scale required to make the small-sector
field summand shrink despite its amplitude factor.

The edited module passed `lake env lean` and its named `:olean` build under
Lean 4.34.0-rc2. All three new declarations report only `propext`,
`Classical.choice`, and `Quot.sound`; there are no `sorry` or `admit` terms.
The small-sector event-to-field transfer and its probability budget remain
open, as do the negligible-map summand and the final stopped-dynamics assembly.

`InitializationAdaptiveCutoffBandSmallFieldBound.lean` now proves that
event-to-field transfer. The exact cutoff-band vector is the strict-high
complement of the exposed lower-cutoff amplitude, so its Euclidean norm is at
most the lower radius. The existing source approximation, high-source,
residual, and outer-row bounds then give a pointwise small-field estimate.
A second theorem instantiates it on the actual Cauchy environment and exposed
four-bound event. Finally, a measured-event reduction charges a strict
small-field exceedance only to failure of those two already named events.
The new target passes direct Lean checking and its named `:olean` build on
4.34.0-rc2, with only standard axioms and no `sorry`. Its two failure terms
still need their explicit calibrated ledger and canonical rate absorption;
no full first-kick or end-to-end theorem is claimed.
