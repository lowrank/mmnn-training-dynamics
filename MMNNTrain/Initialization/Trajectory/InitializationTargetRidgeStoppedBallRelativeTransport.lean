import MMNNTrain.Initialization.Trajectory.InitializationTargetRidgeStoppedBallBridge
import MMNNTrain.Initialization.EntryEvent.InitializationFullEntryResidualL2StoppedBallRelativeTransport
import MMNNTrain.Initialization.EntryEvent.InitializationFullEntryPostEntryBallBridge

/-!
# Initial-to-post-kick relative-residual transport for target ridges

The target-ridge stopped-ball bridge previously asked directly for a uniform
relative-residual hypothesis on the post-kick ball.  This file derives that
hypothesis from the initialized lower shell, an initialized projection ratio,
and the already proved residual movement cap.  The first-kick displacement is
added to the post-kick radius exactly once.
-/

namespace MMNNTrain

open MeasureTheory

noncomputable section

namespace RealTrigPolynomial

/-- An initialized relative target-projection estimate propagates uniformly
to a ball centered at the literal post-first-kick parameters. -/
theorem initializationLowerShell_relativeTargetProjectionResidual_on_postKickBall
    (target : RealTrigPolynomial) {n r : ℕ}
    (B A W H etaKick etaInfinity residualFloor postRadius alpha beta : ℝ)
    (hB : 0 ≤ B) (hA : 0 ≤ A) (hW : 0 ≤ W) (hetaKick : 0 ≤ etaKick)
    (halpha : 0 ≤ alpha) (hbeta : 0 ≤ beta)
    (z : InitializationCoordinate n r → ℝ)
    (hz : z ∈ initializationFullEntryResidualL2LowerShellEvent
      target B A W H residualFloor)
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
            (etaKick * Real.sqrt (fullEntryGradientNormSqCap target n r B A W) + postRadius) ≤
        beta * (residualFloor -
          fullEntryResidualL2StoppedBallMovementCap n r A W
            (etaKick * Real.sqrt (fullEntryGradientNormSqCap target n r B A W) + postRadius))) :
    ∀ parameters,
      trainableEuclideanDistance
          ((initializedPopulationGradientRun target etaKick etaInfinity z).postEntryTrajectory 0)
          parameters ≤ postRadius →
      ‖residualL2 (decodeInitialization z).1 parameters target.continuous_eval -
          target.targetL2StarProjection
            (residualL2 (decodeInitialization z).1 parameters target.continuous_eval)‖ ≤
        beta * ‖residualL2 (decodeInitialization z).1 parameters
          target.continuous_eval‖ := by
  intro parameters hpostBall
  have hinitialBall : trainableEuclideanDistance (decodeInitialization z).2 parameters ≤
      etaKick * Real.sqrt (fullEntryGradientNormSqCap target n r B A W) + postRadius := by
    calc
      trainableEuclideanDistance (decodeInitialization z).2 parameters ≤
          trainableEuclideanDistance (decodeInitialization z).2
              ((initializedPopulationGradientRun target etaKick etaInfinity z).postEntryTrajectory
                0) +
            trainableEuclideanDistance
              ((initializedPopulationGradientRun target etaKick etaInfinity z).postEntryTrajectory
                0) parameters := trainableEuclideanDistance_triangle _ _ _
      _ ≤ etaKick * Real.sqrt (fullEntryGradientNormSqCap target n r B A W) + postRadius :=
        add_le_add
          (fullEntryEvent_trainableEuclideanDistance_initial_to_postEntry_zero_le
            target B A W H etaKick etaInfinity hB hA hW hetaKick z hz.1)
          hpostBall
  exact initializationLowerShell_relativeTargetProjectionResidual_of_fullEntryCap
    target B A W H residualFloor
      (etaKick * Real.sqrt (fullEntryGradientNormSqCap target n r B A W) + postRadius)
      alpha beta hB hA hW halpha hbeta z hz hinitial hscalar parameters hinitialBall

/-- Consequently, an initialized target ridge needs no independent uniform
post-kick residual-alignment assumption: initialized alignment plus the
explicit movement-budget inequality supplies it. -/
theorem initializationLowerShell_productTangentKernelEnergyLowerOnTrainableBall_of_targetRidge
    (target : RealTrigPolynomial) {n r : ℕ}
    (B A W H etaKick etaInfinity residualFloor postRadius kappa alpha beta : ℝ)
    (hB : 0 ≤ B) (hA : 0 ≤ A) (hW : 0 ≤ W) (hetaKick : 0 ≤ etaKick)
    (hpostRadius : 0 ≤ postRadius) (hkappa : 0 ≤ kappa)
    (halpha : 0 ≤ alpha) (hbeta : 0 ≤ beta) (hbeta_lt_one : beta < 1)
    (hn : n ≠ 0) (z : InitializationCoordinate n r → ℝ)
    (hz : z ∈ initializationFullEntryResidualL2LowerShellEvent
      target B A W H residualFloor)
    (htarget : ∀ f : Lp ℝ 2 normalizedIntervalMeasure,
      f ∈ target.targetL2Subspace →
        kappa * ‖f‖ ^ 2 ≤
          inner ℝ
            (normalizedOutputFeatureCovariance (decodeInitialization z).1
              (simultaneousStep (decodeInitialization z).2
                (populationGradient (decodeInitialization z).1
                  (decodeInitialization z).2 target.eval) etaKick) f) f)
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
            (etaKick * Real.sqrt (fullEntryGradientNormSqCap target n r B A W) + postRadius) ≤
        beta * (residualFloor -
          fullEntryResidualL2StoppedBallMovementCap n r A W
            (etaKick * Real.sqrt (fullEntryGradientNormSqCap target n r B A W) + postRadius))) :
    ProductTangentKernelEnergyLowerOnTrainableBall
      (decodeInitialization z).1
      (simultaneousStep (decodeInitialization z).2
        (populationGradient (decodeInitialization z).1
          (decodeInitialization z).2 target.eval) etaKick)
      target.eval postRadius
      ((n : ℝ) *
        (2 * ((kappa * (1 - beta) ^ 2 - 2 * beta) -
          2 * ((r : ℝ) * W * ((n : ℝ) + 1) * postRadius)))) := by
  apply fullEntryEvent_productTangentKernelEnergyLowerOnTrainableBall_of_targetRidge
    target B A W H etaKick postRadius kappa beta hW hpostRadius hkappa hbeta
      hbeta_lt_one hn z hz.1 htarget
  intro parameters hball
  apply initializationLowerShell_relativeTargetProjectionResidual_on_postKickBall
    target B A W H etaKick etaInfinity residualFloor postRadius alpha beta
      hB hA hW hetaKick halpha hbeta z hz hinitial hscalar parameters
  simpa only [initializedPopulationGradientRun, exactPopulationGradientRun,
    concreteScheduledMMNNRun, ScheduledMMNNRun.postEntryTrajectory,
    populationGradientTrajectory, learningRate_zero, Nat.zero_add] using hball

end RealTrigPolynomial

end

end MMNNTrain
