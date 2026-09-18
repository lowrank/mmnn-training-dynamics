import MMNNTrain.InitializationDirectTaylorH10ActualCovarianceHighShellStoppedBallPL
import MMNNTrain.InitializationPostEntryTailConditions

/-!
The scheduled direct-Taylor actual-covariance tail on one declared candidate
ball.  Descent and positive-time PL are derived from containment; containment
itself remains the only dynamic input.
-/

namespace MMNNTrain

noncomputable section

namespace RealTrigPolynomial

/-- The ballwise PL coefficient attached to the actual direct-Taylor
covariance margin. -/
def initializationDirectTaylorH10ActualCovarianceHighShellBallPLConstant
    (target : RealTrigPolynomial) (n r : ℕ)
    (B W covarianceHighRadius covarianceComplementRadius expansion d beta radius : ℝ) : ℝ :=
  (n : ℝ) *
    (2 * ((initializationDirectTaylorH10ActualCovarianceMargin
      target n r B W covarianceHighRadius covarianceComplementRadius expansion d *
      (1 - beta) ^ 2 - 2 * beta) - 2 * ((r : ℝ) * W * ((n : ℝ) + 1) * radius)))

/-- The uniform curvature envelope on the first-kick entry ball followed by a
post-entry radius. -/
def initializationDirectTaylorH10ActualCovarianceHighShellBallCurvature
    (target : RealTrigPolynomial) (n r : ℕ) (B A W expansion radius : ℝ) : ℝ :=
  populationLossLineUniformCurvatureQuadraticConstant n
    (B + (etaKick n r expansion * Real.sqrt (fullEntryGradientNormSqCap target n r B A W) +
      radius) + (n : ℝ) *
        (A + (etaKick n r expansion * Real.sqrt (fullEntryGradientNormSqCap target n r B A W) +
          radius)) + target.coefficientSum)
    (A + (etaKick n r expansion * Real.sqrt (fullEntryGradientNormSqCap target n r B A W) +
      radius))
    ((r : ℝ) * W ^ 2)

/-- Candidate-ball containment turns the common direct-Taylor event into the
complete scheduled descent and positive-time PL tail. -/
theorem initializationDirectTaylorH10ActualCovarianceHighShellGoodEvent_scheduledTail
    (target : RealTrigPolynomial) {n r M : ℕ} (hn : n ≠ 0)
    (B A W H strictTau expansion covarianceHighRadius covarianceComplementRadius : ℝ)
    {d : ℝ} (hd : 0 ≤ d)
    (delta sourceTau projectionHighRadius amplitudeRadius residualFloor alpha beta radius : ℝ)
    (etaInfinity : ℝ)
    (hB : 0 ≤ B) (hA : 0 ≤ A) (hW : 0 ≤ W) (hH : 0 ≤ H)
    (hdelta : 0 < delta) (hsourceTau : 0 < sourceTau)
    (halpha : 0 ≤ alpha) (hbeta : 0 ≤ beta) (hbeta_lt_one : beta < 1)
    (hetaInfinity : 0 < etaInfinity) (hetaInfinity_lt_kick : etaInfinity < etaKick n r expansion)
    (hradius : 0 ≤ radius)
    (hinitialBudget : projectionHighRadius + (delta + sourceTau) * amplitudeRadius ≤
      alpha * residualFloor)
    (htransport :
      alpha * (B + (n : ℝ) * A + target.coefficientSum) +
          2 * fullEntryResidualL2StoppedBallMovementCap n r A W
            (etaKick n r expansion * Real.sqrt (fullEntryGradientNormSqCap target n r B A W) +
              radius) ≤
        beta * (residualFloor -
          fullEntryResidualL2StoppedBallMovementCap n r A W
            (etaKick n r expansion * Real.sqrt (fullEntryGradientNormSqCap target n r B A W) +
              radius)))
    (hmargin : 0 ≤ initializationDirectTaylorH10ActualCovarianceMargin
      target n r B W covarianceHighRadius covarianceComplementRadius expansion d)
    (hcurvature : 0 ≤ initializationDirectTaylorH10ActualCovarianceHighShellBallCurvature
      target n r B A W expansion radius)
    (hstability : 2 * etaInfinity *
      initializationDirectTaylorH10ActualCovarianceHighShellBallCurvature
        target n r B A W expansion radius ≤ 1)
    (hrate : etaInfinity *
      initializationDirectTaylorH10ActualCovarianceHighShellBallPLConstant
        target n r B W covarianceHighRadius covarianceComplementRadius expansion d
          beta radius / 2 ≤ 1)
    {z : InitializationCoordinate n r → ℝ}
    (hz : z ∈ initializationDirectTaylorH10ActualCovarianceHighShellGoodEvent target n r M
      B A W H strictTau covarianceHighRadius covarianceComplementRadius d delta sourceTau
        projectionHighRadius amplitudeRadius residualFloor)
    (hcandidate : ∀ t : ℕ, ∀ s ∈ Set.Icc 0 1,
      trainableEuclideanDistance
        ((initializedPopulationGradientRun target (etaKick n r expansion) etaInfinity z)
          .postEntryTrajectory 0)
        ((initializedPopulationGradientRun target (etaKick n r expansion) etaInfinity z)
          .postEntryCandidateSegment t s) ≤ radius) :
    ScheduledTrajectoryTailConditions
      (initializedMMNNPostEntryLoss target (etaKick n r expansion) etaInfinity z)
      (initializedMMNNPostEntryGradientSq target (etaKick n r expansion) etaInfinity z)
      (etaKick n r expansion) etaInfinity
      (initializationDirectTaylorH10ActualCovarianceHighShellBallCurvature
        target n r B A W expansion radius)
      (initializationDirectTaylorH10ActualCovarianceHighShellBallPLConstant
        target n r B W covarianceHighRadius covarianceComplementRadius expansion d
          beta radius) := by
  apply initializedMMNNPostEntry_scheduledTrajectoryTailConditions_of_descent_pl
    target (etaKick n r expansion) etaInfinity
    (initializationDirectTaylorH10ActualCovarianceHighShellBallCurvature
      target n r B A W expansion radius)
    (initializationDirectTaylorH10ActualCovarianceHighShellBallPLConstant
      target n r B W covarianceHighRadius covarianceComplementRadius expansion d beta radius)
    z hetaInfinity hetaInfinity_lt_kick hcurvature (by positivity) hstability hrate
  · intro t
    have hdescent :=
      fullEntryEvent_initializedPopulationGradientRun_postEntry_step_le_of_stoppedBall
        target B A W H (etaKick n r expansion) etaInfinity radius hB hA hW hetaInfinity
        hetaInfinity_lt_kick z hz.1.1.1.1 t (hcandidate t)
    simpa only [initializationDirectTaylorH10ActualCovarianceHighShellBallCurvature,
      initializedMMNNPostEntryLoss, initializedMMNNPostEntryGradientSq,
      initializedPopulationGradientRun, exactPopulationGradientRun,
      concreteScheduledMMNNRun, ScheduledMMNNRun.postEntryLossTrace,
      ScheduledMMNNRun.postEntryTrajectory, ScheduledMMNNRun.lossTrace, populationLossTrace,
      Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hdescent
  · intro t
    let run := initializedPopulationGradientRun target (etaKick n r expansion) etaInfinity z
    have hendpoint : trainableEuclideanDistance (run.postEntryTrajectory 0)
        (run.postEntryTrajectory (t + 1)) ≤ radius := by
      have hcandidateOne := hcandidate t 1 ⟨zero_le_one, le_rfl⟩
      change trainableEuclideanDistance (run.postEntryTrajectory 0)
        (run.postEntryCandidateSegment t 1) ≤ radius at hcandidateOne
      rw [run.postEntryCandidateSegment_one t] at hcandidateOne
      exact hcandidateOne
    have hpl := initializationDirectTaylorH10ActualCovarianceHighShellGoodEvent_ball_pl
      target hn B A W H strictTau expansion covarianceHighRadius covarianceComplementRadius hd
      delta sourceTau projectionHighRadius amplitudeRadius residualFloor alpha beta radius
      etaInfinity
      hB hA hW hH hdelta hsourceTau halpha hbeta hbeta_lt_one
      (hetaInfinity.le.trans hetaInfinity_lt_kick.le) hradius hinitialBudget htransport hmargin
      hz (run.postEntryTrajectory (t + 1)) (by simpa only [run] using hendpoint)
    simpa only [initializationDirectTaylorH10ActualCovarianceHighShellBallPLConstant,
      initializedMMNNPostEntryLoss, initializedMMNNPostEntryGradientSq, run,
      ScheduledMMNNRun.postEntryLossTrace, ScheduledMMNNRun.postEntryTrajectory,
      ScheduledMMNNRun.lossTrace, populationLossTrace] using hpl

end RealTrigPolynomial

end

end MMNNTrain
