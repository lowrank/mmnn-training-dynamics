# Chord-jet coefficient paths (2026-09-25)

`MMNNTrain/InitializationFrozenHiddenTaylorChordJetCompleteMixedPaths.lean`
proves the two alternate mixed endpoint-derivative paths for the actual
source-integrated frozen chord coefficients by endpoint symmetry and an
interval-integral change of variables. Its `ChordCoefficientJet3AllPaths`
record packages all derivative edges among the ten coordinates through total
order three, without adding analytic assumptions. The named Lean 4.34.0-rc2
`.olean` target passed locally; all six declarations in the file passed the
standard-axiom audit, and the source has no `sorry`.

This is a derivative-identity milestone, not the chart-wide Gaussian tail.
The coefficient field still needs its smooth `L²` chart lift, a verified
two-dimensional `H³ → C¹` bound, covariance identification, and the resulting
uniform conditional tail before the manuscript's analytic event is closed.
