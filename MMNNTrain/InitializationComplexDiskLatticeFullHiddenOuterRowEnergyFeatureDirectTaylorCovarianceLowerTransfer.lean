import MMNNTrain.InitializationComplexDiskLatticeFullHiddenOuterRowEnergyFeatureDirectTaylorCovarianceApproximation
import MMNNTrain.OuterCovarianceLowerPerturbation

/-!
Conditional lower-form transfer on the row-energy direct-Taylor event.  The
high-sector lower form remains an explicit assumption; this module proves no
population, empirical, or dynamical lower ridge.
-/

namespace MMNNTrain

open MeasureTheory

noncomputable section

/-- A high-sector lower form transfers to raw initialized output covariance
on the row-energy event with the exact Gram-perturbation loss. -/
theorem initializationComplexDiskLatticeFullHiddenOuterRowEnergyFeatureGoodEvent_normalizedOutputFeatureCovariance_quadratic_lower_of_residual
    {n r : ℕ} (hn : n ≠ 0) (N : ℕ) (nodeBound energyBound biasBound ε σ : ℝ)
    (z : InitializationCoordinate n r → ℝ) (hN : 0 < N)
    (hz : z ∈ initializationComplexDiskLatticeFullHiddenOuterRowEnergyFeatureGoodEvent
      n r 7 N nodeBound energyBound biasBound ε σ)
    (M : ℕ) (hM : 10 ≤ M) {δ τ κ : ℝ}
    (hresidual : ((2 : ℝ)⁻¹) ^ (M + 1) *
        initializationComplexDiskLatticeFullHiddenOuterRowEnergyFeatureCauchySourceInitialAmplitudeDirectTaylorRemainderH10ResidualEnvelopeHSNorm
          n r N energyBound ε σ M ≤ δ)
    (hτ : 0 < τ)
    (hlower : ∀ f : Lp ℝ 2 normalizedIntervalMeasure,
      κ * ‖f‖ ^ 2 ≤
        inner ℝ (rawInitializationOutputFeatureDirectTaylorHighCovariance z M τ f) f)
    (f : Lp ℝ 2 normalizedIntervalMeasure) :
    (κ - (2 * (δ + τ) + (δ + τ) ^ 2)) * ‖f‖ ^ 2 ≤
      inner ℝ (normalizedOutputFeatureCovariance (decodeInitialization z).1
        (decodeInitialization z).2 f) f := by
  apply quadratic_lower_bound_sub_opNorm
    (rawInitializationOutputFeatureDirectTaylorHighCovariance z M τ)
    (normalizedOutputFeatureCovariance (decodeInitialization z).1
      (decodeInitialization z).2)
    κ (2 * (δ + τ) + (δ + τ) ^ 2) hlower ?_ f
  rw [show rawInitializationOutputFeatureDirectTaylorHighCovariance z M τ -
      normalizedOutputFeatureCovariance (decodeInitialization z).1
        (decodeInitialization z).2 =
      -(normalizedOutputFeatureCovariance (decodeInitialization z).1
        (decodeInitialization z).2 -
        rawInitializationOutputFeatureDirectTaylorHighCovariance z M τ) by module,
    norm_neg]
  exact
    initializationComplexDiskLatticeFullHiddenOuterRowEnergyFeatureGoodEvent_opNorm_normalizedOutputFeatureCovariance_sub_directTaylorHighCovariance_le_of_residual
      hn N nodeBound energyBound biasBound ε σ z hN hz M hM hresidual hτ

end

end MMNNTrain
