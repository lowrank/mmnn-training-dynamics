# Critical path to the finite-width first-hitting theorem

This is the short entry point for the active proof. `MMNN_GD.tex`, Theorem
`thm: main`, is the target; a compiled conditional certificate is not the
unconditional theorem. The large roadmap and status logs are historical
work records, not a reliable list of current open lemmas.
See `PAPER_STATEMENT_MAP.md` for the 39 named LaTeX statements and their
current Lean proof boundaries.

| Layer | Already formalized | Current closure needed |
| --- | --- | --- |
| Deterministic dynamics | Candidate-segment tube induction, stopped descent, geometric decay, and certificate-to-hitting theorem (`StoppedCandidateRegion`, `StoppedTrajectoryRegion`, `MainTheorem`) | Instantiate their numerical hypotheses for the exact initialized run. |
| Initialized fields | Whole-ball first and matrix Gaussian tails and their common measurable event (`InitializationPostKickCombinedFieldGoodEvent`); chart-jet uniform exact-score tail | Transfer the initialized caps through the adaptive first update and prove a sharp ballwise Jacobian/Hessian budget. |
| Entry and ridge | Exact first-update identities, normalized-target `E ≤ 2` implication on the mixed-kernel sharp-energy event, analytic-net safe-ridge estimates, source-residual transport | Prove a scheduled high-probability mixed point-score bound and its `1/16` amplitude-correction scale; then close the low-spectral residual package and chord, parametrix, mesh, and movement inequalities on one event. |
| Final ledger | Selected horizon and many logarithmic scalar comparisons | Choose one compatible exponent schedule, intersect the concrete events, and state the theorem with the LaTeX quantifiers. |

The immediate critical lemmas are the sharp initialized-ball
`NetworkJacobianEnergyBound`/Hessian estimates at the inverse-width step and
the scheduled mixed point-score tail needed by the existing normalized-target
`E ≤ 2` theorem. The geometric fact that accepted
steps and candidate segments stay in the tube is already proved; do not
reprove it. The empirical-to-population ridge transfer also already exists;
the remaining issue is satisfying its quantitative hypotheses.

## File-count audit and consolidation rule

At the start of the 2026-09-25 audit there were 2,287 files (about 335,500
source lines) under `MMNNTrain/`, of which 2,226 were tracked and 61 untracked.
The umbrella `MMNNTrain.lean` transitively imported
1,130 local modules; the current refined safe-core headline transitively
imported 1,176. These counts describe source-file granularity, **not** the
number of mathematical theorems proved or the fraction of the main proof done.
The desired long-term active source layout is fewer than about 200 cohesive
modules, but reaching it requires consolidating imports that are currently on
the verified path; deleting only orphan files cannot achieve it safely.

Until consolidation, use existing files for closely related lemmas. Add a
new Lean file only when it closes a named downstream premise or isolates a
substantial reusable theorem; do not add another conditional wrapper merely
to rename assumptions. Before moving or deleting any established module,
check its reverse imports and preserve its declarations and proof status.
Verify only changed modules and their necessary import targets, serially,
under Lean 4.34.0-rc2. Keep unrelated dirty or untracked files untouched.
