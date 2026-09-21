import MMNNTrain.InitializationFullEntryResidualL2StoppedBallRelativeTransport
import MMNNTrain.InitializationFullEntryPostEntryBallBridge
import MMNNTrain.InitializationPostKickStrictReferenceDeterminantEntry

/-!
Transport of an initialized lower-shell target-projection condition to the
literal residual produced by the first kick.
-/

namespace MMNNTrain

noncomputable section

namespace RealTrigPolynomial

/-- An initialized lower-shell relative target-projection condition survives
the literal first kick under the explicit full-entry residual movement budget. -/
theorem initializationLowerShell_hasInitializationPostKickRelativeTargetResidual
    (target : RealTrigPolynomial) {n r : ℕ}
    (B A W H expansion etaInfinity residualFloor alpha beta : ℝ)
    (hB : 0 ≤ B) (hA : 0 ≤ A) (hW : 0 ≤ W)
    (hetaKick : 0 ≤ etaKick n r expansion) (halpha : 0 ≤ alpha) (hbeta : 0 ≤ beta)
    (z : InitializationCoordinate n r → ℝ)
    (hz : z ∈ initializationFullEntryResidualL2LowerShellEvent target B A W H residualFloor)
    (hinitial :
      ‖residualL2 (decodeInitialization z).1 (decodeInitialization z).2
          target.continuous_eval -
        target.targetL2StarProjection
          (residualL2 (decodeInitialization z).1 (decodeInitialization z).2
            target.continuous_eval)‖ ≤
        alpha * ‖residualL2 (decodeInitialization z).1 (decodeInitialization z).2
          target.continuous_eval‖)
    (hscalar :
      alpha * (B + (n : ℝ) * A + target.coefficientSum) +
          2 * fullEntryResidualL2StoppedBallMovementCap n r A W
            (etaKick n r expansion * Real.sqrt (fullEntryGradientNormSqCap target n r B A W)) ≤
        beta * (residualFloor -
          fullEntryResidualL2StoppedBallMovementCap n r A W
            (etaKick n r expansion * Real.sqrt (fullEntryGradientNormSqCap target n r B A W)))) :
    HasInitializationPostKickRelativeTargetResidual target n r expansion beta z := by
  let eta := etaKick n r expansion
  let radius := eta * Real.sqrt (fullEntryGradientNormSqCap target n r B A W)
  let parameters :=
    (initializedPopulationGradientRun target eta etaInfinity z).postEntryTrajectory 0
  have hball : trainableEuclideanDistance (decodeInitialization z).2 parameters ≤ radius := by
    dsimp only [parameters, radius, eta]
    exact fullEntryEvent_trainableEuclideanDistance_initial_to_postEntry_zero_le
      target B A W H (etaKick n r expansion) etaInfinity hB hA hW hetaKick z hz.1
  have hrelative := initializationLowerShell_relativeTargetProjectionResidual_of_fullEntryCap
    target B A W H residualFloor radius alpha beta hB hA hW halpha hbeta z hz hinitial
    (by simpa only [radius, eta] using hscalar) parameters hball
  simpa only [HasInitializationPostKickRelativeTargetResidual,
    initializationPostKickResidual, parameters, radius, eta,
    initializedPopulationGradientRun, exactPopulationGradientRun,
    concreteScheduledMMNNRun, ScheduledMMNNRun.postEntryTrajectory,
    populationGradientTrajectory, learningRate_zero, Nat.zero_add] using hrelative

end RealTrigPolynomial

end

end MMNNTrain
