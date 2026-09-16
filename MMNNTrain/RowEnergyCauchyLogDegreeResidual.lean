import MMNNTrain.InitializationComplexDiskLatticeFullHiddenOuterRowEnergyFeatureDirectTaylorLogDegree

/-!
The named scalar logarithmic degree discharges the factored Cauchy residual
premise used by the row-energy covariance interfaces.  This remains a
fixed-parameter deterministic estimate; it supplies neither the high-sector
lower form nor a dynamics claim.
-/

namespace MMNNTrain

noncomputable section

/-- The Cauchy residual at the named row-energy logarithmic degree is no more
than its positive scalar tolerance. -/
theorem rowEnergyCauchyResidual_logDegree_le
    (n r N : ℕ) (energyBound ε σ tolerance : ℝ)
    (hn : n ≠ 0) (hσ : 0 ≤ σ) (htolerance : 0 < tolerance) :
    ((2 : ℝ)⁻¹) ^
        (initializationComplexDiskLatticeFullHiddenOuterRowEnergyFeatureDirectTaylorLogDegree
          n r N energyBound ε σ tolerance + 1) *
      initializationComplexDiskLatticeFullHiddenOuterRowEnergyFeatureCauchySourceInitialAmplitudeDirectTaylorRemainderH10ResidualEnvelopeHSNorm
        n r N energyBound ε σ
          (initializationComplexDiskLatticeFullHiddenOuterRowEnergyFeatureDirectTaylorLogDegree
            n r N energyBound ε σ tolerance) ≤ tolerance := by
  let M :=
    initializationComplexDiskLatticeFullHiddenOuterRowEnergyFeatureDirectTaylorLogDegree
      n r N energyBound ε σ tolerance
  have hcertificate :
      InitializationComplexDiskLatticeFullHiddenOuterRowEnergyFeatureDirectTaylorExplicitTailDegreeCertificate
        n r N energyBound ε σ M tolerance := by
    simpa only [M] using
      initializationComplexDiskLatticeFullHiddenOuterRowEnergyFeatureDirectTaylorExplicitTailDegreeCertificate_of_logDegree
        n r N energyBound ε σ tolerance hσ htolerance
  change ((2 : ℝ)⁻¹) ^ (M + 1) *
      initializationComplexDiskLatticeFullHiddenOuterRowEnergyFeatureCauchySourceInitialAmplitudeDirectTaylorRemainderH10ResidualEnvelopeHSNorm
        n r N energyBound ε σ M ≤ tolerance
  calc
    ((2 : ℝ)⁻¹) ^ (M + 1) *
        initializationComplexDiskLatticeFullHiddenOuterRowEnergyFeatureCauchySourceInitialAmplitudeDirectTaylorRemainderH10ResidualEnvelopeHSNorm
          n r N energyBound ε σ M ≤
        ((2 : ℝ)⁻¹) ^ (M + 1) *
          (√(11 : ℝ) *
            initializationComplexDiskLatticeFullHiddenOuterRowEnergyFeatureCauchyAmplitude
              n r N energyBound ε σ *
            (M + 1 : ℝ) ^ 11 * √(1 + (r : ℝ) * σ)) := by
      apply mul_le_mul_of_nonneg_left
      · exact
          initializationComplexDiskLatticeFullHiddenOuterRowEnergyFeatureCauchySourceInitialAmplitudeDirectTaylorRemainderH10ResidualEnvelopeHSNorm_le_explicit
            n r N energyBound ε σ M hn hcertificate.1 hσ
      · positivity
    _ ≤ tolerance := hcertificate.2

end

end MMNNTrain
