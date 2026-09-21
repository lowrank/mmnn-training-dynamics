import MMNNTrain.InitializationPostKickStrictReferenceDeterminantEntry
import MMNNTrain.OuterCovarianceTargetResidualStoppedBallPL

/-!
Ballwise PL transport from the strict-reference determinant event.

The deterministic tail loss is separated into the relative target-residual
charge and the explicit outer-feature covariance drift on the post-kick ball.
-/

namespace MMNNTrain

noncomputable section

namespace RealTrigPolynomial

/-- The strict-reference determinant margin gives a population-gradient PL
inequality throughout any post-kick trainable ball, provided the residual
remains relatively target-aligned there. -/
theorem initializationPostKickStrictReferenceDeterminantGoodEvent_populationGradient_pl_on_ball
    (target : RealTrigPolynomial) {n r M : ℕ} (hn : n ≠ 0)
    (B A W H strictTau expansion fullRadius complementRadius : ℝ) {d : ℝ} (hd : 0 ≤ d)
    {z : InitializationCoordinate n r → ℝ}
    (hz : z ∈ initializationPostKickStrictReferenceDeterminantGoodEvent target n r M
      B A W H strictTau fullRadius complementRadius d)
    (hhighFull : ‖sourceInitialAmplitudeL2HilbertEuclideanContinuousLinearMap
      (nonAmplitudeEnvironmentTuple n r z)
      (initializationActualStrictEnvironmentHigh (n := n) (r := r) M strictTau z).2‖ ≤
        fullRadius + complementRadius)
    (radius relativeError : ℝ) (hW : 0 ≤ W) (hradius : 0 ≤ radius)
    (hmargin : 0 ≤ initializationPostKickReferenceDeterminantMargin
      target n r B W fullRadius complementRadius expansion d)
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
        (2 * ((initializationPostKickReferenceDeterminantMargin
          target n r B W fullRadius complementRadius expansion d *
          (1 - relativeError) ^ 2 - 2 * relativeError) -
          2 * ((r : ℝ) * W * ((n : ℝ) + 1) * radius))) *
          populationLoss (decodeInitialization z).1 parameters target.eval ≤
      trainableNormSq
        (populationGradient (decodeInitialization z).1 parameters target.eval) := by
  apply fullEntryEvent_populationGradient_pl_of_targetCovariance_lower_relativeResidual_ball
    target B A W H hW z
      (mem_initializationPostKickStrictReferenceGoodEvent
        B A W H strictTau fullRadius complementRadius hz.1).1
    (simultaneousStep (decodeInitialization z).2
      (populationGradient (decodeInitialization z).1 (decodeInitialization z).2 target.eval)
      (etaKick n r expansion)) parameters radius
    (initializationPostKickReferenceDeterminantMargin
      target n r B W fullRadius complementRadius expansion d)
    relativeError hradius hmargin hrelativeError hrelativeError_lt_one hn hball
  · intro f hf
    simpa only [initializationPostKickReferenceDeterminantMargin,
      initializationPostFirstKickOutputFeatureCovariance] using
      target.initializationPostKickCovariance_lower_on_target_of_referenceDetGoodEvent
        hn B A W H strictTau expansion fullRadius complementRadius hd hW hz hhighFull f hf
  · exact hresidual

end RealTrigPolynomial

end

end MMNNTrain
