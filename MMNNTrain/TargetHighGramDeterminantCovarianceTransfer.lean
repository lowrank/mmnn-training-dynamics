import MMNNTrain.TargetHighGramCovarianceTransfer
import MMNNTrain.TargetHighGramDeterminantLowerBound

/-!
The determinant/trace target-Gram certificate transported to the actual
initialized output covariance.  The certificate itself remains analytic input.
-/

namespace MMNNTrain

open MeasureTheory

noncomputable section

namespace RealTrigPolynomial

/-- At a nonzero-width initialization, a quantitative determinant/trace
certificate for the direct-Taylor high target Gram transfers to the actual
output covariance with the existing direct-Taylor loss. -/
theorem normalizedOutputFeatureCovariance_quadratic_lower_on_target_of_det_lower_trace_upper
    (target : RealTrigPolynomial) {n r : ℕ} (hn : n ≠ 0)
    (z : InitializationCoordinate n r → ℝ) (M : ℕ) {δ τ d T : ℝ}
    (hδ : ‖sourceInitialAmplitudeDirectTaylorEuclideanError
      (nonAmplitudeEnvironmentTuple n r z) M‖ ≤ δ) (hτ : 0 < τ)
    (hd : 0 ≤ d)
    (hdet : d ≤ (target.directTaylorHighTargetGram
      (nonAmplitudeEnvironmentTuple n r z) M τ).det)
    (htrace : target.directTaylorHighTargetGram
        (nonAmplitudeEnvironmentTuple n r z) M τ 0 0 +
      target.directTaylorHighTargetGram
        (nonAmplitudeEnvironmentTuple n r z) M τ 1 1 ≤ T)
    (hT : 0 < T)
    (f : Lp ℝ 2 normalizedIntervalMeasure) (hf : f ∈ target.targetL2Subspace) :
    (d / (T * max 1 target.centeredTargetL2Energy) -
        (2 * (δ + τ) + (δ + τ) ^ 2)) * ‖f‖ ^ 2 ≤
      inner ℝ (normalizedOutputFeatureCovariance (decodeInitialization z).1
        (decodeInitialization z).2 f) f := by
  exact target.normalizedOutputFeatureCovariance_quadratic_lower_on_target_of_directTaylorHighTargetGram
    hn z M hδ hτ
    (fun a => target.directTaylorHighTargetGram_quadratic_lower_of_det_lower_trace_upper
      (nonAmplitudeEnvironmentTuple n r z) M τ hd hdet htrace hT a) f hf

end RealTrigPolynomial

end

end MMNNTrain
