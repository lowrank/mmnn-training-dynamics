# Chord-jet coefficient paths (2026-09-25)

`MMNNTrain/InitializationFrozenHiddenTaylorChordJetCompleteMixedPaths.lean`
proves the two alternate mixed endpoint-derivative paths for the actual
source-integrated frozen chord coefficients by endpoint symmetry and an
interval-integral change of variables. Its `ChordCoefficientJet3AllPaths`
record packages all derivative edges among the ten coordinates through total
order three, without adding analytic assumptions. The named Lean 4.34.0-rc2
`.olean` target passed locally; all six declarations in the file passed the
standard-axiom audit, and the source has no `sorry`.

This is a derivative-identity milestone, not a new chart-wide Gaussian-tail
theorem. The existing `CompactifiedChartJetH3ToC1`,
`InitializationFrozenHiddenTaylorChordJetSampledRectangle`,
`InitializationFrozenHiddenTaylorChordJetActualL2Synthesis`, and
`InitializationFrozenHiddenTaylorChordJetSampledNormIdentity` modules already
provide the chart `L²` lift, the two-dimensional `H³ → C¹` estimate, and the
sampled-field norm identification. The scheduled exact-score endpoint tail is
also present in `InitializationFrozenHiddenTaylorChordJetScheduledExactScoreSmallTail`.
The remaining work is to connect these analytic events to the literal final
stopped-dynamics and empirical ridge hypotheses, not to reprove the chart lift.
