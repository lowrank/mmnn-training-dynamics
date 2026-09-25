import MMNNTrain.InitializationPostKickSafeRidgeSharpStoppedBallPL
import MMNNTrain.InitializationTargetRidgeStoppedBallRelativeTransport
import MMNNTrain.InitializationTargetProjectionSourceExact

/-!
# Sharp empirical target ridge with source-residual transport

The literal analytic-net empirical ridge and self-bounded projected-row event
already give sharp stopped-ball PL once residual alignment is known throughout
the ball. Here that last geometric premise is derived from the initialized
source-output alignment event, lower residual shell, and explicit movement
budget. No probability or scalar calibration is silently assumed.
-/

namespace MMNNTrain

open MeasureTheory

noncomputable section

namespace RealTrigPolynomial

/-- The safe empirical target ridge and projected-row event yield the sharp
stopped-ball tangent-energy bound with source-residual alignment transported
from initialization, rather than postulated on the whole ball. -/
theorem initializationPostKickAnalyticCurveNet_safeSharpProductTangentKernelEnergyLowerOnTrainableBall_of_source
    {n r d L N : ℕ} (hn : n ≠ 0) (hr : 0 < r) (hN : 0 < N)
    (target : RealTrigPolynomial) (expansion : ℝ)
    {B A W H step epsilon lower upper scale cutoff δ radius alpha beta : ℝ}
    (hB : 0 ≤ B) (hA : 0 ≤ A) (hW : 0 ≤ W) (hH : 0 ≤ H)
    (hstep : 0 < step) (hepsilon : 0 ≤ epsilon)
    (hlower : 0 < lower) (hupper : 0 ≤ upper) (hscale : 0 < scale)
    (hcutoff : 0 ≤ cutoff) (hδ : 0 < δ) (hexpansion : 0 < expansion)
    (hsize : (r : ℝ) * Real.log ((8 * r + 1 : ℕ) : ℝ) +
      Real.log δ⁻¹ ≤ (n : ℝ) / 40)
    (hreach :
      2 * initializationPostFirstKickAnalyticTaylorCoefficientRadius
        n r B A W H target expansion ≤ step * L)
    {z : InitializationCoordinate n r → ℝ}
    (hzNet : z ∈ initializationPostKickAnalyticCurveNetGoodEvent
      n r d L N B A W H
        (initializationPostFirstKickAnalyticTaylorCoefficientRadius
          n r B A W H target expansion) step epsilon)
    (hzLower : z ∈ initializationPostFirstKickCompactifiedChordUniformEnergyLowerEvent
      n r target expansion lower)
    (hzUpper : z ∈ initializationPostFirstKickCompactifiedChordUniformNormUpperEvent
      n r target expansion upper)
    (hcenteredEnergy : 0 < target.centeredTargetL2Energy)
    (hbudget :
      initializationPostFirstKickTargetHardCutoffDefectConstant
          hr.ne' target expansion hlower hupper hscale hcutoff hzLower hzUpper +
        initializationPostKickAnalyticCurveNetOperatorError
            n r d L N B A W H step epsilon target expansion *
          initializationPostFirstKickTargetHardCutoffSafeParametrixNormConstant
            hr.ne' target expansion hlower hupper hscale hcutoff hzLower hzUpper < 1)
    (hzProjected : z ∉ initializationOuterWeightUniformProjectedEnergySelfBoundBadEvent
      n r (initializationOuterWeightProjectedEnergyNetThreshold n r δ))
    (etaInfinity residualFloor : ℝ)
    (halpha : 0 ≤ alpha) (hbeta : 0 ≤ beta) (hbeta_lt_one : beta < 1)
    (hzShell : z ∈ initializationFullEntryResidualL2LowerShellEvent
      target B A W H residualFloor)
    (hzSource : z ∈ initialSourceOutputTargetProjectionRelativeEvent
      target (n := n) (r := r) alpha)
    (htransport :
      alpha * (B + (n : ℝ) * A + target.coefficientSum) +
          2 * fullEntryResidualL2StoppedBallMovementCap n r A W
            (etaKick n r expansion *
                Real.sqrt (fullEntryGradientNormSqCap target n r B A W) + radius) ≤
        beta * (residualFloor -
          fullEntryResidualL2StoppedBallMovementCap n r A W
            (etaKick n r expansion *
                Real.sqrt (fullEntryGradientNormSqCap target n r B A W) + radius))) :
    ProductTangentKernelEnergyLowerOnTrainableBall
      (decodeInitialization z).1
      (simultaneousStep (decodeInitialization z).2
        (populationGradient (decodeInitialization z).1
          (decodeInitialization z).2 target.eval) (etaKick n r expansion))
      target.eval radius
      ((n : ℝ) * (2 *
        ((initializationPostKickAnalyticCurveNetSafeTargetRidgeConstant
            (d := d) (L := L) (N := N) target expansion
            B A W H step epsilon lower upper scale cutoff
            hr.ne' hlower hupper hscale hcutoff hzLower hzUpper *
          (1 - beta) ^ 2 - 2 * beta) -
        4 * Real.sqrt ((n : ℝ) / (r : ℝ)) * radius))) := by
  have hzRelative : z ∈ initialTargetProjectionRelativeResidualEvent
      target (n := n) (r := r) alpha := by
    rw [target.initialTargetProjectionRelativeResidualEvent_eq_sourceOutputTargetProjectionRelativeEvent
      hn alpha]
    exact hzSource
  have hresidual : ∀ parameters,
      trainableEuclideanDistance
        (simultaneousStep (decodeInitialization z).2
          (populationGradient (decodeInitialization z).1
            (decodeInitialization z).2 target.eval) (etaKick n r expansion))
        parameters ≤ radius →
      ‖residualL2 (decodeInitialization z).1 parameters target.continuous_eval -
        target.targetL2StarProjection
          (residualL2 (decodeInitialization z).1 parameters target.continuous_eval)‖ ≤
        beta * ‖residualL2 (decodeInitialization z).1 parameters
          target.continuous_eval‖ := by
    have hrun := target.initializationLowerShell_relativeTargetProjectionResidual_on_postKickBall
      B A W H (etaKick n r expansion) etaInfinity residualFloor radius alpha beta
      hB hA hW
      (etaKick_pos (Nat.pos_of_ne_zero hn) hr hexpansion).le
      halpha hbeta z hzShell hzRelative htransport
    intro parameters hball
    apply hrun parameters
    simpa only [initializedPopulationGradientRun, exactPopulationGradientRun,
      concreteScheduledMMNNRun, ScheduledMMNNRun.postEntryTrajectory,
      populationGradientTrajectory, learningRate_zero, Nat.zero_add] using hball
  exact target.initializationPostKickAnalyticCurveNet_safeSharpProductTangentKernelEnergyLowerOnTrainableBall
    hn hr hN expansion hB hA hW hH hstep hepsilon
      hlower hupper hscale hcutoff hδ hsize hreach hzNet hzLower hzUpper
      hcenteredEnergy hbudget hzProjected hbeta hbeta_lt_one hresidual

#print axioms
  initializationPostKickAnalyticCurveNet_safeSharpProductTangentKernelEnergyLowerOnTrainableBall_of_source

end RealTrigPolynomial

end

end MMNNTrain
