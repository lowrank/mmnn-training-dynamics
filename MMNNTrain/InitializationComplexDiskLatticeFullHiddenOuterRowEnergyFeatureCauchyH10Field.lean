import MMNNTrain.InitializationComplexDiskLatticeFullHiddenOuterRowEnergyFeatureCauchyTail
import MMNNTrain.InitializationDirectTaylorH10Field

/-!
Finite field assembly for the full-hidden outer-row-energy Cauchy Taylor
tails.

The preceding disk event supplies individual output and response column
bounds, with the response columns controlled through the row-energy cap.
This file performs only their finite standardized Hilbert--Schmidt
aggregation; it does not choose a degree, compress the field, or infer a
probability or training rate.
-/

namespace MMNNTrain

open MeasureTheory Set

noncomputable section

/-- The geometric `H^10` envelope for one standardized direct-source Taylor
remainder column on the full-hidden outer-row-energy event at disk radius
seven. -/
def initializationComplexDiskLatticeFullHiddenOuterRowEnergyFeatureCauchySourceInitialAmplitudeDirectTaylorRemainderH10Envelope
    (n r : ℕ) (N : ℕ) (energyBound ε σ : ℝ) (q : Option (Fin r)) (M : ℕ) : ℝ :=
  |(Real.sqrt (n : ℝ))⁻¹| *
    match q with
    | none => √(∑ m : Fin 11, geometricTaylorH10DerivativeEnvelope M
        (initializationComplexDiskLatticeFullHiddenOuterRowEnergyFeatureCauchyAmplitude
          n r N energyBound ε σ) (2 : ℝ)⁻¹ m ^ 2)
    | some _ => √(∑ m : Fin 11, geometricTaylorH10DerivativeEnvelope M
        (initializationComplexDiskLatticeFullHiddenOuterRowEnergyWeightCosineFeatureCauchyAmplitude
          n r N energyBound ε σ) (2 : ℝ)⁻¹ m ^ 2)

/-- The explicit finite Hilbert--Schmidt envelope of the standardized
output/response Cauchy--Taylor remainder family under the row-energy event. -/
def initializationComplexDiskLatticeFullHiddenOuterRowEnergyFeatureCauchySourceInitialAmplitudeDirectTaylorRemainderH10EnvelopeHSNorm
    (n r : ℕ) (N : ℕ) (energyBound ε σ : ℝ) (M : ℕ) : ℝ :=
  √(∑ qk : Option (Fin r) × Fin n,
    initializationComplexDiskLatticeFullHiddenOuterRowEnergyFeatureCauchySourceInitialAmplitudeDirectTaylorRemainderH10Envelope
      n r N energyBound ε σ qk.1 M ^ 2)

private theorem initializationComplexDiskLatticeFullHiddenOuterRowEnergyFeatureCauchySourceInitialAmplitudeDirectTaylorRemainderH10Envelope_nonneg
    (n r : ℕ) (N : ℕ) (energyBound ε σ : ℝ) (q : Option (Fin r)) (M : ℕ) :
    0 ≤ initializationComplexDiskLatticeFullHiddenOuterRowEnergyFeatureCauchySourceInitialAmplitudeDirectTaylorRemainderH10Envelope
      n r N energyBound ε σ q M := by
  unfold initializationComplexDiskLatticeFullHiddenOuterRowEnergyFeatureCauchySourceInitialAmplitudeDirectTaylorRemainderH10Envelope
  cases q <;> exact mul_nonneg (abs_nonneg _) (Real.sqrt_nonneg _)

/-- Each standardized actual output or response source Taylor remainder has
the geometric `H^10` envelope supplied by the full-hidden outer-row-energy
event at radius seven. -/
theorem initializationComplexDiskLatticeFullHiddenOuterRowEnergyFeatureGoodEvent_norm_sourceInitialAmplitudeDirectTaylorRemainderH10Jet_le_of_complex
    {n r : ℕ} (N : ℕ) (nodeBound energyBound biasBound ε σ : ℝ)
    (z : InitializationCoordinate n r → ℝ) (hN : 0 < N)
    (hz : z ∈ initializationComplexDiskLatticeFullHiddenOuterRowEnergyFeatureGoodEvent
      n r 7 N nodeBound energyBound biasBound ε σ)
    (q : Option (Fin r)) (k : Fin n) (M : ℕ) (hM : 10 ≤ M) :
    ‖sourceInitialAmplitudeDirectTaylorRemainderH10Jet
      (decodeInitialization z).1 (decodeInitialization z).2 q k M hM‖ ≤
      initializationComplexDiskLatticeFullHiddenOuterRowEnergyFeatureCauchySourceInitialAmplitudeDirectTaylorRemainderH10Envelope
        n r N energyBound ε σ q M := by
  cases q with
  | none =>
      change normalizedIntervalH10Norm
          (fun x => (Real.sqrt (n : ℝ))⁻¹ *
            initialAmplitudeDirectTaylorRemainderFunction
              (decodeInitialization z).1 (decodeInitialization z).2 none k M x)
          (sourceInitialAmplitudeDirectTaylorRemainderContDiff
            (decodeInitialization z).1 (decodeInitialization z).2 none k M hM) ≤ _
      rw [normalizedIntervalH10Norm_const_mul
        (Real.sqrt (n : ℝ))⁻¹
        (initialAmplitudeDirectTaylorRemainderFunction
          (decodeInitialization z).1 (decodeInitialization z).2 none k M)
        (initialAmplitudeDirectTaylorRemainderContDiff
          (decodeInitialization z).1 (decodeInitialization z).2 none k M hM)]
      exact mul_le_mul_of_nonneg_left
        (initializationComplexDiskLatticeFullHiddenOuterRowEnergyFeatureGoodEvent_normalizedIntervalH10Norm_sub_outerFeature_sourceTaylorPolynomial_le_of_complex
          N nodeBound energyBound biasBound ε σ hN hz k M hM)
        (abs_nonneg _)
  | some i =>
      change normalizedIntervalH10Norm
          (fun x => (Real.sqrt (n : ℝ))⁻¹ *
            initialAmplitudeDirectTaylorRemainderFunction
              (decodeInitialization z).1 (decodeInitialization z).2 (some i) k M x)
          (sourceInitialAmplitudeDirectTaylorRemainderContDiff
            (decodeInitialization z).1 (decodeInitialization z).2 (some i) k M hM) ≤ _
      rw [normalizedIntervalH10Norm_const_mul
        (Real.sqrt (n : ℝ))⁻¹
        (initialAmplitudeDirectTaylorRemainderFunction
          (decodeInitialization z).1 (decodeInitialization z).2 (some i) k M)
        (initialAmplitudeDirectTaylorRemainderContDiff
          (decodeInitialization z).1 (decodeInitialization z).2 (some i) k M hM)]
      exact mul_le_mul_of_nonneg_left
        (initializationComplexDiskLatticeFullHiddenOuterRowEnergyFeatureGoodEvent_normalizedIntervalH10Norm_sub_outerWeightCosineFeature_sourceTaylorPolynomial_le_of_complex
          N nodeBound energyBound biasBound ε σ hN hz k i M hM)
        (abs_nonneg _)

/-- The complete standardized output/response direct-Taylor remainder family
has the explicit finite Hilbert--Schmidt outer-row-energy Cauchy envelope. -/
theorem initializationComplexDiskLatticeFullHiddenOuterRowEnergyFeatureGoodEvent_sourceInitialAmplitudeDirectTaylorRemainderH10JetHSNorm_le_of_complex
    {n r : ℕ} (N : ℕ) (nodeBound energyBound biasBound ε σ : ℝ)
    (z : InitializationCoordinate n r → ℝ) (hN : 0 < N)
    (hz : z ∈ initializationComplexDiskLatticeFullHiddenOuterRowEnergyFeatureGoodEvent
      n r 7 N nodeBound energyBound biasBound ε σ)
    (M : ℕ) (hM : 10 ≤ M) :
    sourceInitialAmplitudeDirectTaylorRemainderH10JetHSNorm
      (decodeInitialization z).1 (decodeInitialization z).2 M hM ≤
      initializationComplexDiskLatticeFullHiddenOuterRowEnergyFeatureCauchySourceInitialAmplitudeDirectTaylorRemainderH10EnvelopeHSNorm
        n r N energyBound ε σ M := by
  unfold sourceInitialAmplitudeDirectTaylorRemainderH10JetHSNorm
    initializationComplexDiskLatticeFullHiddenOuterRowEnergyFeatureCauchySourceInitialAmplitudeDirectTaylorRemainderH10EnvelopeHSNorm
  apply Real.sqrt_le_sqrt
  apply Finset.sum_le_sum
  intro qk _
  exact (sq_le_sq₀ (norm_nonneg _)
    (initializationComplexDiskLatticeFullHiddenOuterRowEnergyFeatureCauchySourceInitialAmplitudeDirectTaylorRemainderH10Envelope_nonneg
      n r N energyBound ε σ qk.1 M)).mpr
    (initializationComplexDiskLatticeFullHiddenOuterRowEnergyFeatureGoodEvent_norm_sourceInitialAmplitudeDirectTaylorRemainderH10Jet_le_of_complex
      N nodeBound energyBound biasBound ε σ z hN hz qk.1 qk.2 M hM)

end

end MMNNTrain
