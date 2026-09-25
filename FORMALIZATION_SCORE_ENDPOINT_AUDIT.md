# Exact-score endpoint tail audit (2026-09-25)

The final paragraph of `FORMALIZATION_ROADMAP.md` describes the old
inverse-logarithmic fixed-endpoint tail as unable to survive a polynomial
endpoint net. That is no longer the current proof boundary.

The tracked module
`InitializationFrozenHiddenTaylorChordJetScheduledExactScoreSmallTail.lean`
proves `exists_eventually_compactifiedExactScoreEndpointSmallEvent_le_chordJetNineLogTail`:
for logarithmic rank with `R ≥ 2`, the *uniform compactified-endpoint*
small-score event has eventual failure at most `9 (log n)^(-D)` at an explicit
positive score radius. It uses the chart-jet Gaussian and shared-energy route
rather than multiplying the older fixed-node inverse-log bound by a
polynomial grid size. `InitializationChordJetDiskScoreRadiusAlignment.lean`
transfers this result to the disk-scheduled score radius. A local named
`.olean` replay of that alignment target passed under Lean 4.34.0-rc2.

This closes the cited polynomial-net obstruction as a current task. It does
not by itself provide the final common initialization event, empirical
target-ridge, or stopped-trajectory certificate. The separate chart
Hilbert-field synthesis work should be assessed against the already tracked
score theorem before being counted as a dependency of that theorem.
