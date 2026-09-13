import MMNNTrain.InitializationComplexDiskLatticeFullHiddenOuterRowEnergyFeatureCauchyH10Field

/-!
Exact extraction of the common radius-two geometric factor from the
full-hidden outer-row-energy Cauchy `H^10` field envelope.  The remaining
finite option-column Hilbert--Schmidt residual is left explicit.
-/

namespace MMNNTrain

noncomputable section

/-- The non-geometric part of one standardized full-hidden outer-row-energy
Cauchy `H^10` column envelope. -/
def initializationComplexDiskLatticeFullHiddenOuterRowEnergyFeatureCauchySourceInitialAmplitudeDirectTaylorRemainderH10ResidualEnvelope
    (n r : ℕ) (N : ℕ) (energyBound ε σ : ℝ) (q : Option (Fin r)) (M : ℕ) : ℝ :=
  |(Real.sqrt (n : ℝ))⁻¹| *
    match q with
    | none => √(∑ m : Fin 11,
        (((2 : ℝ)⁻¹) ^ m.1 *
          initializationComplexDiskLatticeFullHiddenOuterRowEnergyFeatureCauchyAmplitude
            n r N energyBound ε σ *
          (M + 1).factorial / (M - m.1).factorial) ^ 2)
    | some _ => √(∑ m : Fin 11,
        (((2 : ℝ)⁻¹) ^ m.1 *
          initializationComplexDiskLatticeFullHiddenOuterRowEnergyWeightCosineFeatureCauchyAmplitude
            n r N energyBound ε σ *
          (M + 1).factorial / (M - m.1).factorial) ^ 2)

/-- Finite Hilbert--Schmidt aggregation of the non-geometric row-energy
Cauchy envelopes. -/
def initializationComplexDiskLatticeFullHiddenOuterRowEnergyFeatureCauchySourceInitialAmplitudeDirectTaylorRemainderH10ResidualEnvelopeHSNorm
    (n r : ℕ) (N : ℕ) (energyBound ε σ : ℝ) (M : ℕ) : ℝ :=
  √(∑ qk : Option (Fin r) × Fin n,
    initializationComplexDiskLatticeFullHiddenOuterRowEnergyFeatureCauchySourceInitialAmplitudeDirectTaylorRemainderH10ResidualEnvelope
      n r N energyBound ε σ qk.1 M ^ 2)

/-- Each row-energy Cauchy column envelope has the exact common radius-two
factor `(1 / 2)^(M + 1)`. -/
theorem initializationComplexDiskLatticeFullHiddenOuterRowEnergyFeatureCauchySourceInitialAmplitudeDirectTaylorRemainderH10Envelope_factor
    (n r : ℕ) (N : ℕ) (energyBound ε σ : ℝ) (q : Option (Fin r)) (M : ℕ) :
    initializationComplexDiskLatticeFullHiddenOuterRowEnergyFeatureCauchySourceInitialAmplitudeDirectTaylorRemainderH10Envelope
        n r N energyBound ε σ q M =
      ((2 : ℝ)⁻¹) ^ (M + 1) *
        initializationComplexDiskLatticeFullHiddenOuterRowEnergyFeatureCauchySourceInitialAmplitudeDirectTaylorRemainderH10ResidualEnvelope
          n r N energyBound ε σ q M := by
  cases q <;>
    unfold initializationComplexDiskLatticeFullHiddenOuterRowEnergyFeatureCauchySourceInitialAmplitudeDirectTaylorRemainderH10Envelope
      initializationComplexDiskLatticeFullHiddenOuterRowEnergyFeatureCauchySourceInitialAmplitudeDirectTaylorRemainderH10ResidualEnvelope <;>
    exact scaled_geometricTaylorH10Envelope_radiusTwo_factor n M _

/-- The row-energy Cauchy `H^10` Hilbert--Schmidt envelope has the exact
common factor `(1 / 2)^(M + 1)`. -/
theorem initializationComplexDiskLatticeFullHiddenOuterRowEnergyFeatureCauchySourceInitialAmplitudeDirectTaylorRemainderH10EnvelopeHSNorm_factor
    (n r : ℕ) (N : ℕ) (energyBound ε σ : ℝ) (M : ℕ) :
    initializationComplexDiskLatticeFullHiddenOuterRowEnergyFeatureCauchySourceInitialAmplitudeDirectTaylorRemainderH10EnvelopeHSNorm
        n r N energyBound ε σ M =
      ((2 : ℝ)⁻¹) ^ (M + 1) *
        initializationComplexDiskLatticeFullHiddenOuterRowEnergyFeatureCauchySourceInitialAmplitudeDirectTaylorRemainderH10ResidualEnvelopeHSNorm
          n r N energyBound ε σ M := by
  unfold initializationComplexDiskLatticeFullHiddenOuterRowEnergyFeatureCauchySourceInitialAmplitudeDirectTaylorRemainderH10EnvelopeHSNorm
    initializationComplexDiskLatticeFullHiddenOuterRowEnergyFeatureCauchySourceInitialAmplitudeDirectTaylorRemainderH10ResidualEnvelopeHSNorm
  simp_rw [initializationComplexDiskLatticeFullHiddenOuterRowEnergyFeatureCauchySourceInitialAmplitudeDirectTaylorRemainderH10Envelope_factor]
  apply sqrt_sum_sq_mul_factor
  positivity

end

end MMNNTrain
