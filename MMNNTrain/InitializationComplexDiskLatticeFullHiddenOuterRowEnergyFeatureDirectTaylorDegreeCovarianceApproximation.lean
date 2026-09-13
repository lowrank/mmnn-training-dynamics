import MMNNTrain.InitializationComplexDiskLatticeFullHiddenOuterRowEnergyFeatureDirectTaylorExplicitTail
import MMNNTrain.InitializationRawOutputCovarianceApproximation

/-!
The raw covariance approximation delivered by the explicit row-energy degree
certificate.  It uses no spectral lower bound: the certificate only controls
the direct-Taylor approximation error on the stated initialization event.
-/

namespace MMNNTrain

open MeasureTheory

noncomputable section

/-- On the row-energy event, an explicit row-energy Taylor degree certificate
gives raw covariance high-sector proximity and its finite range-rank budget. -/
theorem initializationComplexDiskLatticeFullHiddenOuterRowEnergyFeatureGoodEvent_covarianceApproximation_and_range_of_explicitTailDegreeCertificate
    {n r : ℕ} (hn : n ≠ 0) (N : ℕ) (nodeBound energyBound biasBound ε σ : ℝ)
    (z : InitializationCoordinate n r → ℝ) (hN : 0 < N)
    (hz : z ∈ initializationComplexDiskLatticeFullHiddenOuterRowEnergyFeatureGoodEvent
      n r 7 N nodeBound energyBound biasBound ε σ)
    (M : ℕ) (tolerance : ℝ) (hσ : 0 ≤ σ)
    (hcertificate :
      InitializationComplexDiskLatticeFullHiddenOuterRowEnergyFeatureDirectTaylorExplicitTailDegreeCertificate
        n r N energyBound ε σ M tolerance)
    {τ : ℝ} (hτ : 0 < τ) :
    ‖normalizedOutputFeatureCovariance (decodeInitialization z).1
        (decodeInitialization z).2 -
        rawInitializationOutputFeatureDirectTaylorHighCovariance z M τ‖ ≤
      2 * (tolerance + τ) + (tolerance + τ) ^ 2 ∧
    Module.finrank ℝ
        (rawInitializationOutputFeatureDirectTaylorHighCovariance z M τ).range ≤
      (r + 1) * (M + 1) := by
  refine ⟨?_, finrank_range_rawInitializationOutputFeatureDirectTaylorHighCovariance_le
    z M hτ⟩
  apply opNorm_normalizedOutputFeatureCovariance_sub_rawInitializationOutputFeatureDirectTaylorHighCovariance_le_of_error
    hn z M _ hτ
  exact
    initializationComplexDiskLatticeFullHiddenOuterRowEnergyFeatureGoodEvent_opNorm_sourceInitialAmplitudeDirectTaylorEuclideanError_le_of_explicitTailDegreeCertificate
      N nodeBound energyBound biasBound ε σ z hN hz M tolerance hn hσ hcertificate

end

end MMNNTrain
