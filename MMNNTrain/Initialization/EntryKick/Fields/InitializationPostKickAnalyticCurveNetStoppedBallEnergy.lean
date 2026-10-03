import MMNNTrain.Initialization.EntryKick.Covariance.InitializationPostKickAnalyticCurveNetParametrixRidge
import MMNNTrain.Initialization.Reference.InitializationTargetProjectionSourceExact
import MMNNTrain.Initialization.Trajectory.InitializationTargetRidgeStoppedBallRelativeTransport

/-!
# Analytic-net ridge and source alignment imply stopped-ball energy

The analytic-curve-net event supplies the literal post-first-kick target ridge.
The exact source-output target-projection event supplies initialized residual
alignment, and the full-entry movement cap transports that alignment over the
post-kick ball.  Thus the only remaining residual-localization input is the
displayed scalar movement calibration.
-/

namespace MMNNTrain

open MeasureTheory

noncomputable section

namespace RealTrigPolynomial

/-- The calibrated target-ridge constant delivered by the analytic curve net
and the hard-cutoff population parametrix. -/
def initializationPostKickAnalyticCurveNetTargetRidgeConstant
    {n r d L N : ℕ} (target : RealTrigPolynomial) (expansion : ℝ)
    (B A W H step epsilon lower upper scale cutoff : ℝ)
    (hr : r ≠ 0) (hlower : 0 < lower) (hupper : 0 ≤ upper)
    (hscale : 0 < scale) (hcutoff : 0 ≤ cutoff)
    {z : InitializationCoordinate n r → ℝ}
    (hzLower : z ∈ initializationPostFirstKickCompactifiedChordUniformEnergyLowerEvent
      n r target expansion lower)
    (hzUpper : z ∈ initializationPostFirstKickCompactifiedChordUniformNormUpperEvent
      n r target expansion upper) : ℝ :=
  ((1 - (initializationPostFirstKickTargetHardCutoffDefectConstant
        hr target expansion hlower hupper hscale hcutoff hzLower hzUpper +
      initializationPostKickAnalyticCurveNetOperatorError
          n r d L N B A W H step epsilon target expansion *
        initializationPostFirstKickTargetHardCutoffParametrixNormConstant
          hr target expansion hlower hupper hscale hcutoff hzLower hzUpper)) ^ 2 /
    (initializationPostFirstKickTargetHardCutoffParametrixNormConstant
      hr target expansion hlower hupper hscale hcutoff hzLower hzUpper) ^ 2)

/-- Membership in the literal source-output alignment event, the full-entry
lower shell, and the analytic-net ridge events yields the stopped-ball product
energy bound.  No separate uniform post-kick residual-alignment hypothesis is
needed; it is discharged by the explicit movement calibration `htransport`. -/
theorem initializationPostKickAnalyticCurveNet_productTangentKernelEnergyLowerOnTrainableBall
    {n r d L N : ℕ} (hn : n ≠ 0) (hr : r ≠ 0) (hN : 0 < N)
    (target : RealTrigPolynomial) (expansion : ℝ)
    {B A W H step epsilon lower upper scale cutoff : ℝ}
    (hB : 0 ≤ B) (hA : 0 ≤ A) (hW : 0 ≤ W) (hH : 0 ≤ H)
    (hstep : 0 < step) (hepsilon : 0 ≤ epsilon)
    (hlower : 0 < lower) (hupper : 0 ≤ upper) (hscale : 0 < scale)
    (hcutoff : 0 ≤ cutoff) (hexpansion : 0 < expansion)
    (hreach :
      2 * initializationPostFirstKickAnalyticTaylorCoefficientRadius
        n r B A W H target expansion ≤ step * L)
    (etaInfinity residualFloor postRadius alpha beta : ℝ)
    (hpostRadius : 0 ≤ postRadius) (halpha : 0 ≤ alpha)
    (hbeta : 0 ≤ beta) (hbeta_lt_one : beta < 1)
    {z : InitializationCoordinate n r → ℝ}
    (hzShell : z ∈ initializationFullEntryResidualL2LowerShellEvent
      target B A W H residualFloor)
    (hzSource : z ∈ initialSourceOutputTargetProjectionRelativeEvent
      target (n := n) (r := r) alpha)
    (hzNet : z ∈ initializationPostKickAnalyticCurveNetGoodEvent
      n r d L N B A W H
        (initializationPostFirstKickAnalyticTaylorCoefficientRadius
          n r B A W H target expansion) step epsilon)
    (hzLower : z ∈ initializationPostFirstKickCompactifiedChordUniformEnergyLowerEvent
      n r target expansion lower)
    (hzUpper : z ∈ initializationPostFirstKickCompactifiedChordUniformNormUpperEvent
      n r target expansion upper)
    (hcenteredEnergy : 0 < target.centeredTargetL2Energy)
    (hparametrixPositive :
      0 < initializationPostFirstKickTargetHardCutoffParametrixNormConstant
        hr target expansion hlower hupper hscale hcutoff hzLower hzUpper)
    (hbudget :
      initializationPostFirstKickTargetHardCutoffDefectConstant
          hr target expansion hlower hupper hscale hcutoff hzLower hzUpper +
        initializationPostKickAnalyticCurveNetOperatorError
            n r d L N B A W H step epsilon target expansion *
          initializationPostFirstKickTargetHardCutoffParametrixNormConstant
            hr target expansion hlower hupper hscale hcutoff hzLower hzUpper < 1)
    (htransport :
      alpha * (B + (n : ℝ) * A + target.coefficientSum) +
          2 * fullEntryResidualL2StoppedBallMovementCap n r A W
            (etaKick n r expansion *
                Real.sqrt (fullEntryGradientNormSqCap target n r B A W) + postRadius) ≤
        beta * (residualFloor -
          fullEntryResidualL2StoppedBallMovementCap n r A W
            (etaKick n r expansion *
                Real.sqrt (fullEntryGradientNormSqCap target n r B A W) + postRadius))) :
    ProductTangentKernelEnergyLowerOnTrainableBall
      (decodeInitialization z).1
      (simultaneousStep (decodeInitialization z).2
        (populationGradient (decodeInitialization z).1
          (decodeInitialization z).2 target.eval) (etaKick n r expansion))
      target.eval postRadius
      ((n : ℝ) *
        (2 * ((initializationPostKickAnalyticCurveNetTargetRidgeConstant
            (d := d) (L := L) (N := N) target expansion
              B A W H step epsilon lower upper scale cutoff
              hr hlower hupper hscale hcutoff hzLower hzUpper *
              (1 - beta) ^ 2 - 2 * beta) -
          2 * ((r : ℝ) * W * ((n : ℝ) + 1) * postRadius)))) := by
  let kappa := initializationPostKickAnalyticCurveNetTargetRidgeConstant
    (d := d) (L := L) (N := N) target expansion
      B A W H step epsilon lower upper scale cutoff
      hr hlower hupper hscale hcutoff hzLower hzUpper
  have hkappa : 0 ≤ kappa := by
    dsimp only [kappa, initializationPostKickAnalyticCurveNetTargetRidgeConstant]
    positivity
  have htarget : ∀ f : Lp ℝ 2 normalizedIntervalMeasure,
      f ∈ target.targetL2Subspace →
        kappa * ‖f‖ ^ 2 ≤
          inner ℝ
            (normalizedOutputFeatureCovariance (decodeInitialization z).1
              (simultaneousStep (decodeInitialization z).2
                (populationGradient (decodeInitialization z).1
                  (decodeInitialization z).2 target.eval)
                (etaKick n r expansion)) f) f := by
    intro f hf
    simpa only [kappa, initializationPostKickAnalyticCurveNetTargetRidgeConstant] using
      target.quadratic_lower_on_targetL2Subspace_of_analyticCurveNet_calibratedParametrix
        hn hr hN expansion hB hA hW hH hstep hepsilon hlower hupper hscale
          hcutoff hreach hzNet hzLower hzUpper hcenteredEnergy hparametrixPositive
          hbudget f hf
  have hinitial :
      ‖residualL2 (decodeInitialization z).1 (decodeInitialization z).2
          target.continuous_eval -
        target.targetL2StarProjection
          (residualL2 (decodeInitialization z).1 (decodeInitialization z).2
            target.continuous_eval)‖ ≤
        alpha * ‖residualL2 (decodeInitialization z).1 (decodeInitialization z).2
          target.continuous_eval‖ := by
    have hzRelative : z ∈ initialTargetProjectionRelativeResidualEvent
        target (n := n) (r := r) alpha := by
      rw [target.initialTargetProjectionRelativeResidualEvent_eq_sourceOutputTargetProjectionRelativeEvent
        hn alpha]
      exact hzSource
    exact hzRelative
  simpa only [kappa] using
    target.initializationLowerShell_productTangentKernelEnergyLowerOnTrainableBall_of_targetRidge
      B A W H (etaKick n r expansion) etaInfinity residualFloor postRadius kappa alpha beta
      hB hA hW (etaKick_pos (Nat.pos_of_ne_zero hn) (Nat.pos_of_ne_zero hr) hexpansion).le
      hpostRadius hkappa halpha hbeta hbeta_lt_one hn z hzShell htarget hinitial htransport

end RealTrigPolynomial

end

end MMNNTrain
