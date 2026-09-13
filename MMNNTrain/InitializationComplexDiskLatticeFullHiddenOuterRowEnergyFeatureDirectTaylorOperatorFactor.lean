import MMNNTrain.InitializationComplexDiskLatticeFullHiddenOuterRowEnergyFeatureDirectTaylorOperatorCauchy
import MMNNTrain.InitializationComplexDiskLatticeFullHiddenOuterRowEnergyFeatureCauchyH10Factor

/-!
Exact geometric-factor forms of the row-energy direct-Taylor operator bounds.

The residual Hilbert--Schmidt envelope remains explicit.  This is only the
algebraic form needed by a later degree calculation, not such a calculation.
-/

namespace MMNNTrain

open MeasureTheory Set

noncomputable section

/-- The row-energy event bounds the direct-Taylor error operator by the exact
radius-two geometric factor times its explicit residual envelope. -/
theorem initializationComplexDiskLatticeFullHiddenOuterRowEnergyFeatureGoodEvent_opNorm_sourceInitialAmplitudeDirectTaylorEuclideanError_le_factor
    {n r : ℕ} (N : ℕ) (nodeBound energyBound biasBound ε σ : ℝ)
    (z : InitializationCoordinate n r → ℝ) (hN : 0 < N)
    (hz : z ∈ initializationComplexDiskLatticeFullHiddenOuterRowEnergyFeatureGoodEvent
      n r 7 N nodeBound energyBound biasBound ε σ)
    (M : ℕ) (hM : 10 ≤ M) :
    ‖sourceInitialAmplitudeDirectTaylorEuclideanError
        (nonAmplitudeEnvironmentTuple n r z) M‖ ≤
      ((2 : ℝ)⁻¹) ^ (M + 1) *
        initializationComplexDiskLatticeFullHiddenOuterRowEnergyFeatureCauchySourceInitialAmplitudeDirectTaylorRemainderH10ResidualEnvelopeHSNorm
          n r N energyBound ε σ M := by
  rw [← initializationComplexDiskLatticeFullHiddenOuterRowEnergyFeatureCauchySourceInitialAmplitudeDirectTaylorRemainderH10EnvelopeHSNorm_factor]
  exact initializationComplexDiskLatticeFullHiddenOuterRowEnergyFeatureGoodEvent_opNorm_sourceInitialAmplitudeDirectTaylorEuclideanError_le_complex
    N nodeBound energyBound biasBound ε σ z hN hz M hM

/-- The same exact geometric factor bounds the source operator on the
direct-Taylor null sector. -/
theorem initializationComplexDiskLatticeFullHiddenOuterRowEnergyFeatureGoodEvent_opNorm_sourceInitialAmplitudeL2HilbertEuclideanContinuousLinearMap_comp_sourceDirectTaylorNullSingularProjection_le_factor
    {n r : ℕ} (N : ℕ) (nodeBound energyBound biasBound ε σ : ℝ)
    (z : InitializationCoordinate n r → ℝ) (hN : 0 < N)
    (hz : z ∈ initializationComplexDiskLatticeFullHiddenOuterRowEnergyFeatureGoodEvent
      n r 7 N nodeBound energyBound biasBound ε σ)
    (M : ℕ) (hM : 10 ≤ M) :
    ‖(sourceInitialAmplitudeL2HilbertEuclideanContinuousLinearMap
        (nonAmplitudeEnvironmentTuple n r z)).comp
        (sourceDirectTaylorNullSingularProjection
          (nonAmplitudeEnvironmentTuple n r z) M)‖ ≤
      ((2 : ℝ)⁻¹) ^ (M + 1) *
        initializationComplexDiskLatticeFullHiddenOuterRowEnergyFeatureCauchySourceInitialAmplitudeDirectTaylorRemainderH10ResidualEnvelopeHSNorm
          n r N energyBound ε σ M := by
  rw [← initializationComplexDiskLatticeFullHiddenOuterRowEnergyFeatureCauchySourceInitialAmplitudeDirectTaylorRemainderH10EnvelopeHSNorm_factor]
  exact initializationComplexDiskLatticeFullHiddenOuterRowEnergyFeatureGoodEvent_opNorm_sourceInitialAmplitudeL2HilbertEuclideanContinuousLinearMap_comp_sourceDirectTaylorNullSingularProjection_le_complex
    N nodeBound energyBound biasBound ε σ z hN hz M hM

end

end MMNNTrain
