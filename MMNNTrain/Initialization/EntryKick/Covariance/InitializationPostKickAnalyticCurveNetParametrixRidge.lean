import MMNNTrain.Initialization.EntryKick.Fields.InitializationPostKickAnalyticCurveNetOperatorBound
import MMNNTrain.Initialization.EntryKick.Covariance.InitializationPostKickNormalizedOutputCovarianceParametrixRidge

/-!
# Analytic-net certificate to the literal post-kick target ridge

Membership in the finite analytic-curve-net good event supplies the missing
empirical--population operator comparison.  Combining it with the calibrated
hard-cutoff population parametrix gives a target-subspace ridge for the
literal normalized output-feature covariance after the first kick.
-/

namespace MMNNTrain

open MeasureTheory Set

noncomputable section

/-- The explicit operator error supplied by the analytic curve net. -/
def initializationPostKickAnalyticCurveNetOperatorError
    (n r d L N : ℕ) (B A W H step epsilon : ℝ)
    (target : RealTrigPolynomial) (expansion : ℝ) : ℝ :=
  epsilon +
    ((r : ℝ) * W +
      postKickAnalyticCurveCommonEnvelope n r d L
        (postFirstKickHiddenWeightCoordinateUpper n r B A W H target expansion)
        (initializationPostFirstKickAnalyticTaylorCoefficientRadius
          n r B A W H target expansion) step / 3) *
      (2 * postKickAnalyticCurveGridApproximationError n r d
          (postFirstKickHiddenWeightCoordinateUpper n r B A W H target expansion) step +
        postKickAnalyticCurveGridLipschitz r d L
          (initializationPostFirstKickAnalyticTaylorCoefficientRadius
            n r B A W H target expansion) step * (4 / N))

/-- The analytic-net operator error is nonnegative under the entry-envelope
and grid-scale hypotheses used by the good-event theorem. -/
theorem initializationPostKickAnalyticCurveNetOperatorError_nonneg
    {n r d L N : ℕ} {B A W H step epsilon : ℝ}
    (hB : 0 ≤ B) (hA : 0 ≤ A) (hW : 0 ≤ W) (hH : 0 ≤ H)
    (hstep : 0 ≤ step) (hepsilon : 0 ≤ epsilon)
    (target : RealTrigPolynomial) (expansion : ℝ) :
    0 ≤ initializationPostKickAnalyticCurveNetOperatorError
      n r d L N B A W H step epsilon target expansion := by
  let P := postFirstKickHiddenWeightCoordinateUpper n r B A W H target expansion
  let R := initializationPostFirstKickAnalyticTaylorCoefficientRadius
    n r B A W H target expansion
  have hP : 0 ≤ P :=
    postFirstKickHiddenWeightCoordinateUpper_nonneg
      n r B A W H target expansion hB hA hW hH
  have hR : 0 ≤ R := by
    dsimp only [R, initializationPostFirstKickAnalyticTaylorCoefficientRadius]
    exact (show 0 ≤ ((n : ℝ) + 1) * P by positivity).trans (le_max_left _ _)
  have hC : 0 ≤ postKickAnalyticCurveCommonEnvelope n r d L P R step := by
    dsimp only [postKickAnalyticCurveCommonEnvelope]
    exact (show 0 ≤ ((n : ℝ) + 1) * P by positivity).trans (le_max_left _ _)
  have hdelta : 0 ≤ postKickAnalyticCurveGridApproximationError n r d P step := by
    dsimp only [postKickAnalyticCurveGridApproximationError]
    positivity
  have hK : 0 ≤ postKickAnalyticCurveGridLipschitz r d L R step := by
    dsimp only [postKickAnalyticCurveGridLipschitz]
    positivity
  dsimp only [initializationPostKickAnalyticCurveNetOperatorError, P, R] at *
  positivity

namespace RealTrigPolynomial

/-- On the measurable analytic-net good event, the concrete calibrated
hard-cutoff population parametrix gives a target ridge for the actual
post-first-kick normalized output-feature covariance. -/
theorem quadratic_lower_on_targetL2Subspace_of_analyticCurveNet_calibratedParametrix
    {n r d L N : ℕ} (hn : n ≠ 0) (hr : r ≠ 0) (hN : 0 < N)
    (target : RealTrigPolynomial) (expansion : ℝ)
    {B A W H step epsilon lower upper scale cutoff : ℝ}
    (hB : 0 ≤ B) (hA : 0 ≤ A) (hW : 0 ≤ W) (hH : 0 ≤ H)
    (hstep : 0 < step) (hepsilon : 0 ≤ epsilon)
    (hlower : 0 < lower) (hupper : 0 ≤ upper) (hscale : 0 < scale)
    (hcutoff : 0 ≤ cutoff)
    (hreach :
      2 * initializationPostFirstKickAnalyticTaylorCoefficientRadius
        n r B A W H target expansion ≤ step * L)
    {z : InitializationCoordinate n r → ℝ}
    (hz : z ∈ initializationPostKickAnalyticCurveNetGoodEvent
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
    (f : Lp ℝ 2 normalizedIntervalMeasure) (hf : f ∈ target.targetL2Subspace) :
    ((1 - (initializationPostFirstKickTargetHardCutoffDefectConstant
          hr target expansion hlower hupper hscale hcutoff hzLower hzUpper +
        initializationPostKickAnalyticCurveNetOperatorError
            n r d L N B A W H step epsilon target expansion *
          initializationPostFirstKickTargetHardCutoffParametrixNormConstant
            hr target expansion hlower hupper hscale hcutoff hzLower hzUpper)) ^ 2 /
      (initializationPostFirstKickTargetHardCutoffParametrixNormConstant
        hr target expansion hlower hupper hscale hcutoff hzLower hzUpper) ^ 2) * ‖f‖ ^ 2 ≤
      inner ℝ
        (normalizedOutputFeatureCovariance (decodeInitialization z).1
          (simultaneousStep (decodeInitialization z).2
            (populationGradient (decodeInitialization z).1
              (decodeInitialization z).2 target.eval)
            (etaKick n r expansion)) f) f := by
  apply target.quadratic_lower_on_targetL2Subspace_of_calibratedConcreteHardCutoffParametrix_normalizedOutputCovariance
    hn hr expansion hlower hupper hscale hcutoff hzLower hzUpper hcenteredEnergy
      (decodeInitialization z).1
      (simultaneousStep (decodeInitialization z).2
        (populationGradient (decodeInitialization z).1
          (decodeInitialization z).2 target.eval)
        (etaKick n r expansion))
      (η := initializationPostKickAnalyticCurveNetOperatorError
        n r d L N B A W H step epsilon target expansion)
      (initializationPostKickAnalyticCurveNetOperatorError_nonneg
        hB hA hW hH hstep.le hepsilon target expansion)
      hparametrixPositive hbudget _ f hf
  simpa only [initializationPostFirstKickOutputFeatureCovariance,
    initializationPostKickAnalyticCurveNetOperatorError] using
    norm_initializationPostFirstKickOutputFeatureCovariance_sub_population_le_of_analyticCurveNet
      hn hr hN hB hA hW hH hstep hepsilon target expansion hreach hz

end RealTrigPolynomial

end

end MMNNTrain
