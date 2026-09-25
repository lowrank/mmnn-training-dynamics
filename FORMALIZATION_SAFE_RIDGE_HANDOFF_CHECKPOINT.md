# Safe-ridge and stopped-ball handoff (2026-09-25)

Four independent bridges were gathered and checked locally with Lean
4.34.0-rc2 after fixing elaboration errors; their `#print axioms` output lists
only `propext`, `Classical.choice`, and `Quot.sound`, and their sources contain
no `sorry` or `admit`.

* `InitializationPostKickCombinedFieldGoodEvent.lean` also extends the concrete
  whole-ball unit-direction matrix-field cap to arbitrary directions by
  quadratic homogeneity. The site may depend on the initialization sample.
* `InitializationPostKickSafeRidgeExactScoreJointLogLedger.lean` intersects the
  existing safe-ridge/projected-row event (failure at most `3δ`) with the
  uniform exact-score non-small event (failure at most `9δ`), giving a common
  event of failure at most `12δ`, where `δ = (log n)^(-D)`.
* `InitializationPostKickSafeRidgeSharpSourceTransport.lean` uses the proved
  initial source-output alignment and lower residual shell to supply the
  relative-residual premise of the sharp empirical-ridge stopped-ball tangent
  bound, subject to its explicit movement inequality.
* `InitializationPostKickMatrixFieldBallHiddenTransport.lean` combines the
  initialized matrix-field cap with the adaptive amplitude fourth-moment
  bound along a hidden segment already known to lie in the declared ball.
  It supplies the quadratic premise of the existing source-`L²` hidden
  response transport theorem, with coefficient `T + H + MΔ`.

These are not an unconditional first-hitting theorem. The chord lower/upper
events, parametrix-defect and mesh budgets, residual movement calibration,
stopped-trajectory scalar inequalities, and final common-event probability
assembly still have explicit hypotheses. The empirical-to-population ridge
lemma itself already exists; the missing work is to discharge these concrete
premises at the manuscript's schedules and instantiate the literal run.
