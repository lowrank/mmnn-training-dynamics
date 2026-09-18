import MMNNTrain.InitializationPostEntryTailConditions
import MMNNTrain.InitializationPostKickStrictReferenceDeterminantHighShellStoppedBallPL

/-!
The strict-reference/direct-Taylor tail assembled on one declared candidate ball.

The remaining dynamic hypothesis is literal candidate-ball containment.  Both
the Taylor-descent and the positive-time PL fields are deterministic outputs.
-/

namespace MMNNTrain

noncomputable section

namespace RealTrigPolynomial

/-- The ballwise PL constant from the strict-reference determinant margin. -/
def initializationPostKickStrictReferenceDeterminantHighShellBallPLConstant
    (target : RealTrigPolynomial) (n r : ℕ)
    (B W fullRadius complementRadius expansion d beta radius : ℝ) : ℝ :=
  (n : ℝ) *
    (2 * ((initializationPostKickReferenceDeterminantMargin
      target n r B W fullRadius complementRadius expansion d * (1 - beta) ^ 2 -
      2 * beta) - 2 * ((r : ℝ) * W * ((n : ℝ) + 1) * radius)))

/-- The uniform quadratic curvature bound on the decoded-entry ball reached
by the first kick followed by a post-entry radius. -/
def initializationPostKickStrictReferenceDeterminantHighShellBallCurvature
    (target : RealTrigPolynomial) (n r : ℕ) (B A W expansion radius : ℝ) : ℝ :=
  populationLossLineUniformCurvatureQuadraticConstant n
    (B + (etaKick n r expansion * Real.sqrt (fullEntryGradientNormSqCap target n r B A W) +
      radius) + (n : ℝ) *
        (A + (etaKick n r expansion * Real.sqrt (fullEntryGradientNormSqCap target n r B A W) +
          radius)) + target.coefficientSum)
    (A + (etaKick n r expansion * Real.sqrt (fullEntryGradientNormSqCap target n r B A W) +
      radius))
    ((r : ℝ) * W ^ 2)

/-- The four-charge high-shell event supplies the entire scheduled trajectory
tail once every actual post-entry candidate segment lies in the declared
ball.  Its descent and positive-time PL fields are derived, not assumed. -/
theorem initializationPostKickStrictReferenceDeterminantHighShellGoodEvent_scheduledTail
    (target : RealTrigPolynomial) {n r M : ℕ} (hn : n ≠ 0)
    (B A W H strictTau expansion fullRadius complementRadius : ℝ) {d : ℝ} (hd : 0 ≤ d)
    (delta sourceTau highRadius amplitudeRadius residualFloor alpha beta radius etaInfinity : ℝ)
    (hB : 0 ≤ B) (hA : 0 ≤ A) (hW : 0 ≤ W) (hH : 0 ≤ H)
    (hdelta : 0 < delta) (hsourceTau : 0 < sourceTau)
    (halpha : 0 ≤ alpha) (hbeta : 0 ≤ beta) (hbeta_lt_one : beta < 1)
    (hetaInfinity : 0 < etaInfinity) (hetaInfinity_lt_kick : etaInfinity < etaKick n r expansion)
    (hradius : 0 ≤ radius)
    (hinitial_budget : highRadius + (delta + sourceTau) * amplitudeRadius ≤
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
    (hmargin : 0 ≤ initializationPostKickReferenceDeterminantMargin
      target n r B W fullRadius complementRadius expansion d)
    (hcurvature : 0 ≤ initializationPostKickStrictReferenceDeterminantHighShellBallCurvature
      target n r B A W expansion radius)
    (hstability : 2 * etaInfinity *
      initializationPostKickStrictReferenceDeterminantHighShellBallCurvature
        target n r B A W expansion radius ≤ 1)
    (hrate : etaInfinity *
      initializationPostKickStrictReferenceDeterminantHighShellBallPLConstant
        target n r B W fullRadius complementRadius expansion d beta radius / 2 ≤ 1)
    {z : InitializationCoordinate n r → ℝ}
    (hz : z ∈ initializationPostKickStrictReferenceDeterminantHighShellGoodEvent
      target n r M B A W H strictTau fullRadius complementRadius delta sourceTau highRadius
        amplitudeRadius residualFloor d)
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
      (initializationPostKickStrictReferenceDeterminantHighShellBallCurvature
        target n r B A W expansion radius)
      (initializationPostKickStrictReferenceDeterminantHighShellBallPLConstant
        target n r B W fullRadius complementRadius expansion d beta radius) := by
  apply initializedMMNNPostEntry_scheduledTrajectoryTailConditions_of_descent_pl
    target (etaKick n r expansion) etaInfinity
    (initializationPostKickStrictReferenceDeterminantHighShellBallCurvature
      target n r B A W expansion radius)
    (initializationPostKickStrictReferenceDeterminantHighShellBallPLConstant
      target n r B W fullRadius complementRadius expansion d beta radius)
    z hetaInfinity hetaInfinity_lt_kick hcurvature (by positivity) hstability hrate
  · intro t
    have hdescent :=
      fullEntryEvent_initializedPopulationGradientRun_postEntry_step_le_of_stoppedBall
      target B A W H (etaKick n r expansion) etaInfinity radius hB hA hW hetaInfinity
      hetaInfinity_lt_kick z hz.1.1.1.1 t (hcandidate t)
    simpa only [initializationPostKickStrictReferenceDeterminantHighShellBallCurvature,
      initializedMMNNPostEntryLoss, initializedMMNNPostEntryGradientSq,
      initializedPopulationGradientRun, exactPopulationGradientRun,
      concreteScheduledMMNNRun, ScheduledMMNNRun.postEntryLossTrace,
      ScheduledMMNNRun.postEntryTrajectory, ScheduledMMNNRun.lossTrace, populationLossTrace,
      Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hdescent
  · intro t
    let run := initializedPopulationGradientRun target (etaKick n r expansion) etaInfinity z
    have hendpoint : trainableEuclideanDistance (run.postEntryTrajectory 0)
        (run.postEntryTrajectory (t + 1)) ≤ radius := by
      have hcandidate_one := hcandidate t 1 ⟨zero_le_one, le_rfl⟩
      change trainableEuclideanDistance (run.postEntryTrajectory 0)
        (run.postEntryCandidateSegment t 1) ≤ radius at hcandidate_one
      rw [run.postEntryCandidateSegment_one t] at hcandidate_one
      exact hcandidate_one
    have hpl := initializationPostKickStrictReferenceDeterminantHighShellGoodEvent_ball_pl
      target hn B A W H strictTau expansion fullRadius complementRadius hd
      delta sourceTau highRadius amplitudeRadius residualFloor alpha beta radius etaInfinity
      hB hA hW hH hdelta hsourceTau halpha hbeta hbeta_lt_one
      (hetaInfinity.le.trans hetaInfinity_lt_kick.le) hradius hinitial_budget htransport hmargin
      hz (run.postEntryTrajectory (t + 1)) (by simpa only [run] using hendpoint)
    simpa only [initializationPostKickStrictReferenceDeterminantHighShellBallPLConstant,
      initializedMMNNPostEntryLoss, initializedMMNNPostEntryGradientSq, run,
      ScheduledMMNNRun.postEntryLossTrace, ScheduledMMNNRun.postEntryTrajectory,
      ScheduledMMNNRun.lossTrace, populationLossTrace] using hpl

end RealTrigPolynomial

end

end MMNNTrain
