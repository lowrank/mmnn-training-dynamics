import MMNNTrain.InitializationComplexDiskLatticeFullHiddenOuterRowEnergyFeatureDirectTaylorOperatorFactor
import MMNNTrain.InitializationSourceOutputCovarianceLowRank

/-!
The deterministic high-sector consequence of the full-hidden outer-row-energy
event.  A separate degree calculation must establish the displayed residual
inequality; this file supplies neither that calculation nor a probability,
covariance-ridge, or dynamics claim.
-/

namespace MMNNTrain

noncomputable section

/-- On the row-energy event, any deterministic bound for the factored Cauchy
residual transfers to the ambient direct-Taylor source error. -/
theorem initializationComplexDiskLatticeFullHiddenOuterRowEnergyFeatureGoodEvent_opNorm_sourceInitialAmplitudeDirectTaylorEuclideanError_le_of_residual
    {n r : ℕ} (N : ℕ) (nodeBound energyBound biasBound ε σ : ℝ)
    (z : InitializationCoordinate n r → ℝ) (hN : 0 < N)
    (hz : z ∈ initializationComplexDiskLatticeFullHiddenOuterRowEnergyFeatureGoodEvent
      n r 7 N nodeBound energyBound biasBound ε σ)
    (M : ℕ) (hM : 10 ≤ M) {δ : ℝ}
    (hresidual : ((2 : ℝ)⁻¹) ^ (M + 1) *
        initializationComplexDiskLatticeFullHiddenOuterRowEnergyFeatureCauchySourceInitialAmplitudeDirectTaylorRemainderH10ResidualEnvelopeHSNorm
          n r N energyBound ε σ M ≤ δ) :
    ‖sourceInitialAmplitudeDirectTaylorEuclideanError
        (nonAmplitudeEnvironmentTuple n r z) M‖ ≤ δ := by
  exact
    (initializationComplexDiskLatticeFullHiddenOuterRowEnergyFeatureGoodEvent_opNorm_sourceInitialAmplitudeDirectTaylorEuclideanError_le_factor
      N nodeBound energyBound biasBound ε σ z hN hz M hM).trans hresidual

/-- On the row-energy event, a deterministic factored-residual bound and a
positive threshold approximate the full source map by its high direct-Taylor
sector. -/
theorem initializationComplexDiskLatticeFullHiddenOuterRowEnergyFeatureGoodEvent_opNorm_sourceInitialAmplitudeL2HilbertEuclidean_sub_directTaylorHighApproximation_le_of_residual
    {n r : ℕ} (N : ℕ) (nodeBound energyBound biasBound ε σ : ℝ)
    (z : InitializationCoordinate n r → ℝ) (hN : 0 < N)
    (hz : z ∈ initializationComplexDiskLatticeFullHiddenOuterRowEnergyFeatureGoodEvent
      n r 7 N nodeBound energyBound biasBound ε σ)
    (M : ℕ) (hM : 10 ≤ M) {δ τ : ℝ}
    (hresidual : ((2 : ℝ)⁻¹) ^ (M + 1) *
        initializationComplexDiskLatticeFullHiddenOuterRowEnergyFeatureCauchySourceInitialAmplitudeDirectTaylorRemainderH10ResidualEnvelopeHSNorm
          n r N energyBound ε σ M ≤ δ)
    (hτ : 0 < τ) :
    ‖sourceInitialAmplitudeL2HilbertEuclideanContinuousLinearMap
        (nonAmplitudeEnvironmentTuple n r z) -
        sourceInitialAmplitudeDirectTaylorHighApproximation
          (nonAmplitudeEnvironmentTuple n r z) M τ‖ ≤ δ + τ := by
  apply opNorm_sourceInitialAmplitudeL2HilbertEuclidean_sub_directTaylorHighApproximation_le
    (nonAmplitudeEnvironmentTuple n r z) M _ hτ
  exact
    initializationComplexDiskLatticeFullHiddenOuterRowEnergyFeatureGoodEvent_opNorm_sourceInitialAmplitudeDirectTaylorEuclideanError_le_of_residual
      N nodeBound energyBound biasBound ε σ z hN hz M hM hresidual

/-- The same deterministic row-energy certificate controls the output
coordinate of the high direct-Taylor approximation. -/
theorem initializationComplexDiskLatticeFullHiddenOuterRowEnergyFeatureGoodEvent_opNorm_sourceInitialAmplitudeOutputL2HilbertEuclidean_sub_directTaylorHighApproximation_le_of_residual
    {n r : ℕ} (N : ℕ) (nodeBound energyBound biasBound ε σ : ℝ)
    (z : InitializationCoordinate n r → ℝ) (hN : 0 < N)
    (hz : z ∈ initializationComplexDiskLatticeFullHiddenOuterRowEnergyFeatureGoodEvent
      n r 7 N nodeBound energyBound biasBound ε σ)
    (M : ℕ) (hM : 10 ≤ M) {δ τ : ℝ}
    (hresidual : ((2 : ℝ)⁻¹) ^ (M + 1) *
        initializationComplexDiskLatticeFullHiddenOuterRowEnergyFeatureCauchySourceInitialAmplitudeDirectTaylorRemainderH10ResidualEnvelopeHSNorm
          n r N energyBound ε σ M ≤ δ)
    (hτ : 0 < τ) :
    ‖sourceInitialAmplitudeOutputL2HilbertEuclideanContinuousLinearMap
        (nonAmplitudeEnvironmentTuple n r z) -
        sourceInitialAmplitudeOutputL2HilbertEuclideanDirectTaylorHighApproximation
          (nonAmplitudeEnvironmentTuple n r z) M τ‖ ≤ δ + τ := by
  apply opNorm_sourceInitialAmplitudeOutputL2HilbertEuclidean_sub_directTaylorHighApproximation_le_of_error
    (nonAmplitudeEnvironmentTuple n r z) M _ hτ
  exact
    initializationComplexDiskLatticeFullHiddenOuterRowEnergyFeatureGoodEvent_opNorm_sourceInitialAmplitudeDirectTaylorEuclideanError_le_of_residual
      N nodeBound energyBound biasBound ε σ z hN hz M hM hresidual

end

end MMNNTrain
