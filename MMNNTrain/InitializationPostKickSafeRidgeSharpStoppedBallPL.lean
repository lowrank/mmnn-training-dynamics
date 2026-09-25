import MMNNTrain.InitializationPostKickAnalyticCurveNetSafeParametrixRidge
import MMNNTrain.InitializationPostKickSelfBoundAmplitudeTransport

/-!
# Safe analytic-net target ridge to sharp stopped-ball PL

The actual post-kick target ridge and the self-bounded projected-row event
combine without the older coordinatewise covariance-transport loss.  The
uniform relative-residual statement remains a separate explicit input.
-/

namespace MMNNTrain

open MeasureTheory

noncomputable section

namespace RealTrigPolynomial

/-- The analytic-curve-net event supplies the literal post-kick target ridge,
while the independent self-bounded net event supplies manuscript-scale
amplitude motion on the whole stopped ball. -/
theorem initializationPostKickAnalyticCurveNet_safeSharpProductTangentKernelEnergyLowerOnTrainableBall
    {n r d L N : ℕ} (hn : n ≠ 0) (hr : 0 < r) (hN : 0 < N)
    (target : RealTrigPolynomial) (expansion : ℝ)
    {B A W H step epsilon lower upper scale cutoff δ radius relativeError : ℝ}
    (hB : 0 ≤ B) (hA : 0 ≤ A) (hW : 0 ≤ W) (hH : 0 ≤ H)
    (hstep : 0 < step) (hepsilon : 0 ≤ epsilon)
    (hlower : 0 < lower) (hupper : 0 ≤ upper) (hscale : 0 < scale)
    (hcutoff : 0 ≤ cutoff) (hδ : 0 < δ)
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
    (hrelativeError : 0 ≤ relativeError) (hrelativeError_lt_one : relativeError < 1)
    (hresidual : ∀ parameters,
      trainableEuclideanDistance
        (simultaneousStep (decodeInitialization z).2
          (populationGradient (decodeInitialization z).1
            (decodeInitialization z).2 target.eval) (etaKick n r expansion))
        parameters ≤ radius →
      ‖residualL2 (decodeInitialization z).1 parameters target.continuous_eval -
        target.targetL2StarProjection
          (residualL2 (decodeInitialization z).1 parameters target.continuous_eval)‖ ≤
        relativeError *
          ‖residualL2 (decodeInitialization z).1 parameters target.continuous_eval‖) :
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
          (1 - relativeError) ^ 2 - 2 * relativeError) -
        4 * Real.sqrt ((n : ℝ) / (r : ℝ)) * radius))) := by
  let center := simultaneousStep (decodeInitialization z).2
    (populationGradient (decodeInitialization z).1
      (decodeInitialization z).2 target.eval) (etaKick n r expansion)
  let kappa := initializationPostKickAnalyticCurveNetSafeTargetRidgeConstant
    (d := d) (L := L) (N := N) target expansion
    B A W H step epsilon lower upper scale cutoff
    hr.ne' hlower hupper hscale hcutoff hzLower hzUpper
  have hkappa : 0 ≤ kappa := by
    dsimp only [kappa, initializationPostKickAnalyticCurveNetSafeTargetRidgeConstant]
    positivity
  have htarget : ∀ f : Lp ℝ 2 normalizedIntervalMeasure,
      f ∈ target.targetL2Subspace →
        kappa * ‖f‖ ^ 2 ≤
          inner ℝ (normalizedOutputFeatureCovariance (decodeInitialization z).1 center f) f := by
    intro f hf
    simpa only [center, kappa, initializationPostKickAnalyticCurveNetSafeTargetRidgeConstant] using
      target.quadratic_lower_on_targetL2Subspace_of_analyticCurveNet_safeParametrix
        hn hr.ne' hN expansion hB hA hW hH hstep hepsilon hlower hupper hscale
        hcutoff hreach hzNet hzLower hzUpper hcenteredEnergy hbudget f hf
  have hmotion (parameters : TrainableParameters n r)
      (hball : trainableEuclideanDistance center parameters ≤ radius) :
      ‖normalizedOutputFeatureEuclideanSynthesis (decodeInitialization z).1 center -
        normalizedOutputFeatureEuclideanSynthesis (decodeInitialization z).1 parameters‖ ≤
          2 * Real.sqrt ((n : ℝ) / (r : ℝ)) * radius := by
    rw [norm_sub_rev]
    exact initialization_norm_sub_normalizedOutputFeatureEuclideanSynthesis_le_of_netSize
      hn hr z hδ hsize hzProjected radius center parameters hball
  have hpl :=
    target.productTangentKernelEnergyLowerOnTrainableBall_of_amplitudeSynthesisMotion
      (decodeInitialization z).1 center radius kappa relativeError
      (2 * Real.sqrt ((n : ℝ) / (r : ℝ)) * radius)
      hkappa hrelativeError hrelativeError_lt_one hn htarget hresidual hmotion
  convert hpl using 1; ring

#print axioms initializationPostKickAnalyticCurveNet_safeSharpProductTangentKernelEnergyLowerOnTrainableBall

end RealTrigPolynomial

end

end MMNNTrain
