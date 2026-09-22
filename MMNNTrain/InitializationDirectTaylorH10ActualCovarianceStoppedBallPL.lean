import MMNNTrain.InitializationDirectTaylorH10ActualCovarianceGoodEvent
import MMNNTrain.OuterCovarianceTargetResidualStoppedBallPL

/-!
The direct-Taylor four-charge event transported through the generic local
covariance-to-PL lemma.  Residual target alignment remains an explicit
analytic premise, as it should: the event supplies the covariance margin only.
-/

namespace MMNNTrain

noncomputable section

namespace RealTrigPolynomial

/-- The actual first-kick target margin obtained from the direct-Taylor high
and strict-complement radii. -/
def initializationDirectTaylorH10ActualCovarianceMargin
    (target : RealTrigPolynomial) (n r : ℕ)
    (B W highRadius complementRadius expansion d : ℝ) : ℝ :=
  d / ((1 + target.centeredTargetL2Energy) * max 1 target.centeredTargetL2Energy) -
    2 * ((r : ℝ) * W * (Real.sqrt (r : ℝ) * |expansion| *
      (2 * highRadius * (B + target.coefficientSum + highRadius)))) -
    2 * ((r : ℝ) * W * (Real.sqrt (r : ℝ) * |expansion| *
      (2 * complementRadius *
        (B + target.coefficientSum + 2 * highRadius + complementRadius))))

/-- The direct-Taylor covariance margin yields a population-gradient PL bound
throughout a post-kick trainable ball with relatively target-aligned residual. -/
theorem initializationDirectTaylorH10ActualCovarianceGoodEvent_populationGradient_pl_on_ball
    (target : RealTrigPolynomial) {n r M : ℕ} (hn : n ≠ 0)
    (B A W H strictTau expansion highRadius complementRadius : ℝ) {d : ℝ} (hd : 0 ≤ d)
    {z : InitializationCoordinate n r → ℝ}
    (hz : z ∈ initializationDirectTaylorH10ActualCovarianceGoodEvent target n r M
      B A W H strictTau highRadius complementRadius d)
    (hhighFull : ‖sourceInitialAmplitudeL2HilbertEuclideanContinuousLinearMap
      (nonAmplitudeEnvironmentTuple n r z)
      (initializationDirectTaylorH10StrictEnvironmentHigh n r M strictTau z).2‖ ≤ highRadius)
    (radius relativeError : ℝ) (hW : 0 ≤ W) (hradius : 0 ≤ radius)
    (hmargin : 0 ≤ initializationDirectTaylorH10ActualCovarianceMargin
      target n r B W highRadius complementRadius expansion d)
    (hrelativeError : 0 ≤ relativeError) (hrelativeError_lt_one : relativeError < 1)
    (parameters : TrainableParameters n r)
    (hball : trainableEuclideanDistance
      (simultaneousStep (decodeInitialization z).2
        (populationGradient (decodeInitialization z).1 (decodeInitialization z).2 target.eval)
        (etaKick n r expansion)) parameters ≤ radius)
    (hresidual : ‖residualL2 (decodeInitialization z).1 parameters target.continuous_eval -
        target.targetL2StarProjection
          (residualL2 (decodeInitialization z).1 parameters target.continuous_eval)‖ ≤
      relativeError * ‖residualL2 (decodeInitialization z).1 parameters target.continuous_eval‖) :
    (n : ℝ) *
        (2 * ((initializationDirectTaylorH10ActualCovarianceMargin
          target n r B W highRadius complementRadius expansion d *
          (1 - relativeError) ^ 2 - 2 * relativeError) -
          2 * ((r : ℝ) * W * ((n : ℝ) + 1) * radius))) *
          populationLoss (decodeInitialization z).1 parameters target.eval ≤
      trainableNormSq
        (populationGradient (decodeInitialization z).1 parameters target.eval) := by
  apply fullEntryEvent_populationGradient_pl_of_targetCovariance_lower_relativeResidual_ball
    target B A W H hW z
    (mem_initializationDirectTaylorH10ActualCovarianceGoodEvent
      target B A W H strictTau highRadius complementRadius d hz).1
    (simultaneousStep (decodeInitialization z).2
      (populationGradient (decodeInitialization z).1 (decodeInitialization z).2 target.eval)
      (etaKick n r expansion)) parameters radius
    (initializationDirectTaylorH10ActualCovarianceMargin
      target n r B W highRadius complementRadius expansion d)
    relativeError hradius hmargin hrelativeError hrelativeError_lt_one hn hball
  · intro f hf
    simpa only [initializationDirectTaylorH10ActualCovarianceMargin,
      initializationPostFirstKickOutputFeatureCovariance] using
      initializationPostKickCovariance_lower_on_target_of_directTaylorH10GoodEvent
        target hn B A W H strictTau expansion highRadius complementRadius hd hz hhighFull f hf
  · exact hresidual

end RealTrigPolynomial

end

end MMNNTrain
