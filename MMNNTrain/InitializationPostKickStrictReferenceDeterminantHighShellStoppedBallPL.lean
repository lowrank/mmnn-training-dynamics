import MMNNTrain.InitializationFullEntryPostEntryBallBridge
import MMNNTrain.InitializationPostKickStrictReferenceDeterminantHighShellGoodEvent
import MMNNTrain.InitializationPostKickStrictReferenceDeterminantStoppedBallPL

/-!
The direct-Taylor high shell transported through a post-kick stopped ball.

This is a deterministic tail reduction: the high-shell event supplies the
initial residual ratio, while the stopped ball supplies its later transport.
-/

namespace MMNNTrain

noncomputable section

namespace RealTrigPolynomial

/-- On the four-charge first-kick event, the direct-Taylor high shell yields
the target-local PL inequality throughout a declared post-entry ball.  The
only remaining tail work is to close that ball and its displayed scalars. -/
theorem initializationPostKickStrictReferenceDeterminantHighShellGoodEvent_ball_pl
    (target : RealTrigPolynomial) {n r M : ℕ} (hn : n ≠ 0)
    (B A W H strictTau expansion fullRadius complementRadius : ℝ) {d : ℝ} (hd : 0 ≤ d)
    (delta sourceTau highRadius amplitudeRadius residualFloor alpha beta radius etaInfinity : ℝ)
    (hB : 0 ≤ B) (hA : 0 ≤ A) (hW : 0 ≤ W) (hH : 0 ≤ H)
    (hdelta : 0 < delta) (hsourceTau : 0 < sourceTau)
    (halpha : 0 ≤ alpha) (hbeta : 0 ≤ beta) (hbeta_lt_one : beta < 1)
    (hetaKick : 0 ≤ etaKick n r expansion) (hradius : 0 ≤ radius)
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
    {z : InitializationCoordinate n r → ℝ}
    (hz : z ∈ initializationPostKickStrictReferenceDeterminantHighShellGoodEvent
      target n r M B A W H strictTau fullRadius complementRadius delta sourceTau highRadius
        amplitudeRadius residualFloor d)
    (hhighFull : ‖sourceInitialAmplitudeL2HilbertEuclideanContinuousLinearMap
      (nonAmplitudeEnvironmentTuple n r z)
      (initializationActualStrictEnvironmentHigh (n := n) (r := r) M strictTau z).2‖ ≤
        fullRadius + complementRadius)
    (parameters : TrainableParameters n r)
    (hball : trainableEuclideanDistance
      ((initializedPopulationGradientRun target (etaKick n r expansion) etaInfinity z).postEntryTrajectory 0)
        parameters ≤ radius) :
    (n : ℝ) *
        (2 * ((initializationPostKickReferenceDeterminantMargin
          target n r B W fullRadius complementRadius expansion d * (1 - beta) ^ 2 -
          2 * beta) - 2 * ((r : ℝ) * W * ((n : ℝ) + 1) * radius))) *
          populationLoss (decodeInitialization z).1 parameters target.eval ≤
      trainableNormSq
        (populationGradient (decodeInitialization z).1 parameters target.eval) := by
  let eta := etaKick n r expansion
  let center := (initializedPopulationGradientRun target eta etaInfinity z).postEntryTrajectory 0
  let totalRadius := eta * Real.sqrt (fullEntryGradientNormSqCap target n r B A W) + radius
  rcases hz with ⟨⟨⟨hzhigh, hzfull⟩, hzcomplement⟩, hzdet⟩
  have hzstrict : z ∈ initializationPostKickStrictReferenceDeterminantGoodEvent target n r M
      B A W H strictTau fullRadius complementRadius d :=
    ⟨⟨⟨hzhigh.1, hzfull⟩, hzcomplement⟩, hzdet⟩
  have hlower : z ∈ initializationFullEntryResidualL2LowerShellEvent
      target B A W H residualFloor :=
    ⟨hzhigh.1, hzhigh.2.2.2⟩
  have hinitial : z ∈ initialTargetProjectionRelativeResidualEvent target alpha :=
    fullEntryDirectTaylorHighResidualShellEvent_subset_initialTargetProjectionRelativeResidualEvent
      target B A W H delta sourceTau highRadius amplitudeRadius residualFloor alpha
      hH hW hn hdelta hsourceTau halpha hinitial_budget hzhigh
  have hfirst : trainableEuclideanDistance (decodeInitialization z).2 center ≤
      eta * Real.sqrt (fullEntryGradientNormSqCap target n r B A W) := by
    dsimp only [center]
    exact fullEntryEvent_trainableEuclideanDistance_initial_to_postEntry_zero_le
      target B A W H eta etaInfinity hB hA hW hetaKick z hlower.1
  have hball_center : trainableEuclideanDistance center parameters ≤ radius := by
    simpa only [center, eta] using hball
  have hball_initial : trainableEuclideanDistance (decodeInitialization z).2 parameters ≤
      totalRadius := by
    calc
      trainableEuclideanDistance (decodeInitialization z).2 parameters ≤
          trainableEuclideanDistance (decodeInitialization z).2 center +
            trainableEuclideanDistance center parameters :=
        trainableEuclideanDistance_triangle _ _ _
      _ ≤ totalRadius := by
        dsimp only [totalRadius]
        exact add_le_add hfirst hball_center
  have hrelative :
      ‖residualL2 (decodeInitialization z).1 parameters target.continuous_eval -
          target.targetL2StarProjection
            (residualL2 (decodeInitialization z).1 parameters target.continuous_eval)‖ ≤
        beta * ‖residualL2 (decodeInitialization z).1 parameters target.continuous_eval‖ := by
    apply initializationLowerShell_relativeTargetProjectionResidual_of_fullEntryCap
      target B A W H residualFloor totalRadius alpha beta hB hA hW halpha hbeta z hlower
    · change ‖residualL2 (decodeInitialization z).1 (decodeInitialization z).2
          target.continuous_eval -
          target.targetL2StarProjection
            (residualL2 (decodeInitialization z).1 (decodeInitialization z).2
              target.continuous_eval)‖ ≤
        alpha * ‖residualL2 (decodeInitialization z).1 (decodeInitialization z).2
          target.continuous_eval‖ at hinitial
      exact hinitial
    · simpa only [totalRadius, eta] using htransport
    · exact hball_initial
  apply initializationPostKickStrictReferenceDeterminantGoodEvent_populationGradient_pl_on_ball
    target hn B A W H strictTau expansion fullRadius complementRadius hd hzstrict
    hhighFull radius beta hW hradius hmargin hbeta hbeta_lt_one parameters
  · simpa only [center, eta, initializedPopulationGradientRun, exactPopulationGradientRun,
      concreteScheduledMMNNRun, ScheduledMMNNRun.postEntryTrajectory,
      populationGradientTrajectory, learningRate_zero, Nat.zero_add] using hball
  · exact hrelative

end RealTrigPolynomial

end

end MMNNTrain
