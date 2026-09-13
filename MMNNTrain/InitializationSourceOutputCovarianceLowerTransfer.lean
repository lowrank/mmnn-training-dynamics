import MMNNTrain.InitializationSourceOutputCovarianceApproximation
import MMNNTrain.OuterCovarianceLowerPerturbation

/-!
Conditional transfer of a lower quadratic bound from the direct-Taylor
high-sector output Gram to the initialized output covariance.  The required
reference lower bound remains an explicit hypothesis.
-/

namespace MMNNTrain

open MeasureTheory

noncomputable section

/-- A lower quadratic bound for the high-sector output Gram transfers to a
raw initialized output covariance with the explicit direct-Taylor Gram loss.
This makes no claim that the assumed high-sector lower bound holds. -/
theorem normalizedOutputFeatureCovariance_quadratic_lower_of_directTaylorHighCovariance
    {n r : ℕ} (hn : n ≠ 0) (z : InitializationCoordinate n r → ℝ) (M : ℕ)
    {δ τ κ : ℝ}
    (hδ : ‖sourceInitialAmplitudeDirectTaylorEuclideanError
      (nonAmplitudeEnvironmentTuple n r z) M‖ ≤ δ) (hτ : 0 < τ)
    (hlower : ∀ f : Lp ℝ 2 normalizedIntervalMeasure,
      κ * ‖f‖ ^ 2 ≤
        inner ℝ
          (sourceInitialAmplitudeOutputL2HilbertEuclideanDirectTaylorHighCovariance
            (nonAmplitudeEnvironmentTuple n r z) M τ f) f)
    (f : Lp ℝ 2 normalizedIntervalMeasure) :
    (κ - (2 * (δ + τ) + (δ + τ) ^ 2)) * ‖f‖ ^ 2 ≤
      inner ℝ (normalizedOutputFeatureCovariance (decodeInitialization z).1
        (decodeInitialization z).2 f) f := by
  apply quadratic_lower_bound_sub_opNorm
    (sourceInitialAmplitudeOutputL2HilbertEuclideanDirectTaylorHighCovariance
      (nonAmplitudeEnvironmentTuple n r z) M τ)
    (normalizedOutputFeatureCovariance (decodeInitialization z).1
      (decodeInitialization z).2)
    κ (2 * (δ + τ) + (δ + τ) ^ 2) hlower ?_ f
  rw [show sourceInitialAmplitudeOutputL2HilbertEuclideanDirectTaylorHighCovariance
      (nonAmplitudeEnvironmentTuple n r z) M τ -
      normalizedOutputFeatureCovariance (decodeInitialization z).1
        (decodeInitialization z).2 =
      -(normalizedOutputFeatureCovariance (decodeInitialization z).1
        (decodeInitialization z).2 -
        sourceInitialAmplitudeOutputL2HilbertEuclideanDirectTaylorHighCovariance
          (nonAmplitudeEnvironmentTuple n r z) M τ) by module, norm_neg]
  exact
    opNorm_normalizedOutputFeatureCovariance_sub_directTaylorHighCovariance_le_of_initialization
      hn z M hδ hτ

end

end MMNNTrain
