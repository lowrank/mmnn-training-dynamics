import MMNNTrain.InitializationRawOutputCovarianceRidgeResolvent
import MMNNTrain.InitializationSourceOutputCovarianceApproximation

/-!
The deterministic direct-Taylor covariance approximation at a raw
initialization sample.  The statements here are conditional on the existing
source-map error bound; they make no population, lower-spectrum, or
probability assertion.
-/

namespace MMNNTrain

open MeasureTheory

noncomputable section

/-- The high-sector direct-Taylor covariance approximation expressed at a raw
initialization sample. -/
noncomputable def rawInitializationOutputFeatureDirectTaylorHighCovariance
    {n r : ℕ} (z : InitializationCoordinate n r → ℝ) (M : ℕ) (τ : ℝ) :
    Lp ℝ 2 normalizedIntervalMeasure →L[ℝ] Lp ℝ 2 normalizedIntervalMeasure :=
  sourceInitialAmplitudeOutputL2HilbertEuclideanDirectTaylorHighCovariance
    (nonAmplitudeEnvironmentTuple n r z) M τ

/-- Under the existing source direct-Taylor error bound, the normalized output
covariance at a raw sample is close to its raw high-sector Gram. -/
theorem opNorm_normalizedOutputFeatureCovariance_sub_rawInitializationOutputFeatureDirectTaylorHighCovariance_le_of_error
    {n r : ℕ} (hn : n ≠ 0) (z : InitializationCoordinate n r → ℝ) (M : ℕ)
    {δ τ : ℝ} (hδ : ‖sourceInitialAmplitudeDirectTaylorEuclideanError
      (nonAmplitudeEnvironmentTuple n r z) M‖ ≤ δ) (hτ : 0 < τ) :
    ‖normalizedOutputFeatureCovariance (decodeInitialization z).1
        (decodeInitialization z).2 -
        rawInitializationOutputFeatureDirectTaylorHighCovariance z M τ‖ ≤
      2 * (δ + τ) + (δ + τ) ^ 2 := by
  exact
    opNorm_normalizedOutputFeatureCovariance_sub_directTaylorHighCovariance_le_of_initialization
      hn z M hδ hτ

/-- The raw high-sector Gram has the established polynomial range-rank
budget. -/
theorem finrank_range_rawInitializationOutputFeatureDirectTaylorHighCovariance_le
    {n r : ℕ} (z : InitializationCoordinate n r → ℝ) (M : ℕ) {τ : ℝ}
    (hτ : 0 < τ) :
    Module.finrank ℝ
        (rawInitializationOutputFeatureDirectTaylorHighCovariance z M τ).range ≤
      (r + 1) * (M + 1) := by
  exact
    finrank_range_sourceInitialAmplitudeOutputL2HilbertEuclideanDirectTaylorHighCovariance_le
      (nonAmplitudeEnvironmentTuple n r z) M hτ

/-- The raw covariance approximation and finite-rank budget can be consumed
together under a single explicit source-error hypothesis. -/
theorem rawInitializationOutputFeatureCovariance_directTaylorHigh_approximation_and_range
    {n r : ℕ} (hn : n ≠ 0) (z : InitializationCoordinate n r → ℝ) (M : ℕ)
    {δ τ : ℝ} (hδ : ‖sourceInitialAmplitudeDirectTaylorEuclideanError
      (nonAmplitudeEnvironmentTuple n r z) M‖ ≤ δ) (hτ : 0 < τ) :
    ‖normalizedOutputFeatureCovariance (decodeInitialization z).1
        (decodeInitialization z).2 -
        rawInitializationOutputFeatureDirectTaylorHighCovariance z M τ‖ ≤
      2 * (δ + τ) + (δ + τ) ^ 2 ∧
    Module.finrank ℝ
        (rawInitializationOutputFeatureDirectTaylorHighCovariance z M τ).range ≤
      (r + 1) * (M + 1) := by
  exact ⟨opNorm_normalizedOutputFeatureCovariance_sub_rawInitializationOutputFeatureDirectTaylorHighCovariance_le_of_error
    hn z M hδ hτ,
    finrank_range_rawInitializationOutputFeatureDirectTaylorHighCovariance_le z M hτ⟩

end

end MMNNTrain
