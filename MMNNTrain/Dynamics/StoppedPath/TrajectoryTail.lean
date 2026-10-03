import MMNNTrain.Dynamics.StoppedPath.Trajectory

/-!
The post-entry trajectory interface with the PL condition split into time zero
and the strictly later tail.  This matches the separate first-kick analysis
without weakening the exact descent or schedule requirements.
-/

namespace MMNNTrain

/-- The scheduled trajectory conditions whose only missing time-zero field is
the PL inequality.  A first-kick theorem supplies that one field, while the
analytic stopped-path argument must establish `pl_succ` uniformly. -/
structure ScheduledTrajectoryTailConditions
    (loss gradientSq : ℕ → ℝ)
    (etaKick etaInfinity hessianBound nmu : ℝ) : Prop where
  loss_nonneg : ∀ t, 0 ≤ loss t
  gradientSq_nonneg : ∀ t, 0 ≤ gradientSq t
  etaInfinity_pos : 0 < etaInfinity
  etaInfinity_lt_kick : etaInfinity < etaKick
  hessian_nonneg : 0 ≤ hessianBound
  nmu_nonneg : 0 ≤ nmu
  stability : 2 * etaInfinity * hessianBound ≤ 1
  rate_le_one : etaInfinity * nmu / 2 ≤ 1
  taylor_descent : ∀ t,
    loss (t + 1) ≤ loss t -
      learningRate etaKick etaInfinity (t + 1) *
        (1 - hessianBound * learningRate etaKick etaInfinity (t + 1) / 2) *
          gradientSq t
  pl_succ : ∀ t, nmu * loss (t + 1) ≤ gradientSq (t + 1)

/-- Add a certified time-zero PL inequality to recover the complete scheduled
trajectory conditions. -/
theorem ScheduledTrajectoryTailConditions.toScheduledTrajectoryConditions
    {loss gradientSq : ℕ → ℝ}
    {etaKick etaInfinity hessianBound nmu : ℝ}
    (conditions :
      ScheduledTrajectoryTailConditions loss gradientSq etaKick etaInfinity hessianBound nmu)
    (hzero : nmu * loss 0 ≤ gradientSq 0) :
    ScheduledTrajectoryConditions loss gradientSq etaKick etaInfinity hessianBound nmu := by
  refine {
    loss_nonneg := conditions.loss_nonneg
    gradientSq_nonneg := conditions.gradientSq_nonneg
    etaInfinity_pos := conditions.etaInfinity_pos
    etaInfinity_lt_kick := conditions.etaInfinity_lt_kick
    hessian_nonneg := conditions.hessian_nonneg
    nmu_nonneg := conditions.nmu_nonneg
    stability := conditions.stability
    rate_le_one := conditions.rate_le_one
    taylor_descent := conditions.taylor_descent
    pl := ?_ }
  intro t
  cases t with
  | zero => simpa using hzero
  | succ t => simpa only [Nat.succ_eq_add_one] using conditions.pl_succ t

/-- The tail interface and a time-zero PL inequality give the usual explicit
first-hitting conclusion. -/
theorem ScheduledTrajectoryTailConditions.captureBy_paperHorizon_of_pl_zero
    {loss gradientSq : ℕ → ℝ}
    {etaKick etaInfinity hessianBound nmu epsilon : ℝ}
    (conditions :
      ScheduledTrajectoryTailConditions loss gradientSq etaKick etaInfinity hessianBound nmu)
    (hzero : nmu * loss 0 ≤ gradientSq 0)
    (hepsilon : 0 < epsilon) (hentry : epsilon < loss 0) (hnmu : 0 < nmu) :
    HitsBy loss epsilon (paperHorizon (loss 0) epsilon (etaInfinity * nmu / 2)) :=
  (conditions.toScheduledTrajectoryConditions hzero).captureBy_paperHorizon
    hepsilon hentry hnmu

/-- A first-kick capture-or-PL alternative plus later-time trajectory control
gives the exact first-hitting conclusion without requiring the tail analysis
to reprove the time-zero PL bound. -/
theorem ScheduledTrajectoryTailConditions.captureBy_paperHorizon_of_entry_alternative
    {loss gradientSq : ℕ → ℝ}
    {etaKick etaInfinity hessianBound nmu epsilon : ℝ}
    (conditions :
      ScheduledTrajectoryTailConditions loss gradientSq etaKick etaInfinity hessianBound nmu)
    (hentry : loss 0 ≤ epsilon ∨ nmu * loss 0 ≤ gradientSq 0)
    (hepsilon : 0 < epsilon) (hnmu : 0 < nmu) :
    HitsBy loss epsilon (paperHorizon (loss 0) epsilon (etaInfinity * nmu / 2)) := by
  rcases hentry with hcaptured | hzero
  · exact ⟨0, Nat.zero_le _, hcaptured⟩
  · by_cases hcaptured : loss 0 ≤ epsilon
    · exact ⟨0, Nat.zero_le _, hcaptured⟩
    · exact conditions.captureBy_paperHorizon_of_pl_zero hzero hepsilon
        (lt_of_not_ge hcaptured) hnmu

end MMNNTrain
