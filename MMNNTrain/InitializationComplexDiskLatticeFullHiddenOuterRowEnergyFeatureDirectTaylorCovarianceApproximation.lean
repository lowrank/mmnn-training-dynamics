import MMNNTrain.InitializationComplexDiskLatticeFullHiddenOuterRowEnergyFeatureDirectTaylorHighApproximation
import MMNNTrain.InitializationRawOutputCovarianceApproximation

/-!
The covariance consequence of the deterministic row-energy direct-Taylor
certificate.  The residual inequality is kept explicit, so this module
contains no degree calibration, probability, or lower-spectrum assertion.
-/

namespace MMNNTrain

open MeasureTheory

noncomputable section

/-- On the row-energy event, an explicit factored residual bound transfers
to the raw initialized output covariance with the standard high-Gram loss. -/
theorem initializationComplexDiskLatticeFullHiddenOuterRowEnergyFeatureGoodEvent_opNorm_normalizedOutputFeatureCovariance_sub_directTaylorHighCovariance_le_of_residual
    {n r : ℕ} (hn : n ≠ 0) (N : ℕ) (nodeBound energyBound biasBound ε σ : ℝ)
    (z : InitializationCoordinate n r → ℝ) (hN : 0 < N)
    (hz : z ∈ initializationComplexDiskLatticeFullHiddenOuterRowEnergyFeatureGoodEvent
      n r 7 N nodeBound energyBound biasBound ε σ)
    (M : ℕ) (hM : 10 ≤ M) {δ τ : ℝ}
    (hresidual : ((2 : ℝ)⁻¹) ^ (M + 1) *
        initializationComplexDiskLatticeFullHiddenOuterRowEnergyFeatureCauchySourceInitialAmplitudeDirectTaylorRemainderH10ResidualEnvelopeHSNorm
          n r N energyBound ε σ M ≤ δ)
    (hτ : 0 < τ) :
    ‖normalizedOutputFeatureCovariance (decodeInitialization z).1
        (decodeInitialization z).2 -
        rawInitializationOutputFeatureDirectTaylorHighCovariance z M τ‖ ≤
      2 * (δ + τ) + (δ + τ) ^ 2 := by
  apply opNorm_normalizedOutputFeatureCovariance_sub_rawInitializationOutputFeatureDirectTaylorHighCovariance_le_of_error
    hn z M _ hτ
  exact
    initializationComplexDiskLatticeFullHiddenOuterRowEnergyFeatureGoodEvent_opNorm_sourceInitialAmplitudeDirectTaylorEuclideanError_le_of_residual
      N nodeBound energyBound biasBound ε σ z hN hz M hM hresidual

/-- On that same row-energy event, the covariance approximation and its
polynomial range-rank budget are available together. -/
theorem initializationComplexDiskLatticeFullHiddenOuterRowEnergyFeatureGoodEvent_covarianceApproximation_and_range_of_residual
    {n r : ℕ} (hn : n ≠ 0) (N : ℕ) (nodeBound energyBound biasBound ε σ : ℝ)
    (z : InitializationCoordinate n r → ℝ) (hN : 0 < N)
    (hz : z ∈ initializationComplexDiskLatticeFullHiddenOuterRowEnergyFeatureGoodEvent
      n r 7 N nodeBound energyBound biasBound ε σ)
    (M : ℕ) (hM : 10 ≤ M) {δ τ : ℝ}
    (hresidual : ((2 : ℝ)⁻¹) ^ (M + 1) *
        initializationComplexDiskLatticeFullHiddenOuterRowEnergyFeatureCauchySourceInitialAmplitudeDirectTaylorRemainderH10ResidualEnvelopeHSNorm
          n r N energyBound ε σ M ≤ δ)
    (hτ : 0 < τ) :
    ‖normalizedOutputFeatureCovariance (decodeInitialization z).1
        (decodeInitialization z).2 -
        rawInitializationOutputFeatureDirectTaylorHighCovariance z M τ‖ ≤
      2 * (δ + τ) + (δ + τ) ^ 2 ∧
    Module.finrank ℝ
        (rawInitializationOutputFeatureDirectTaylorHighCovariance z M τ).range ≤
      (r + 1) * (M + 1) := by
  exact ⟨initializationComplexDiskLatticeFullHiddenOuterRowEnergyFeatureGoodEvent_opNorm_normalizedOutputFeatureCovariance_sub_directTaylorHighCovariance_le_of_residual
      hn N nodeBound energyBound biasBound ε σ z hN hz M hM hresidual hτ,
    finrank_range_rawInitializationOutputFeatureDirectTaylorHighCovariance_le z M hτ⟩

end

end MMNNTrain
