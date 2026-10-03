import MMNNTrain.Initialization.EntryEvent.InitializationFullEntryComplexOuterResponseCauchyTail
import MMNNTrain.Initialization.Compression.Taylor.InitializationDirectTaylorH10Field

/-!
Finite field assembly for the full-entry complex Cauchy Taylor tails.

This aggregates the actual output and response column tails with their
geometric factor, while retaining the explicit finite Hilbert--Schmidt sum.
It does not choose a Taylor degree or claim a small field error.
-/

namespace MMNNTrain

open MeasureTheory Set

noncomputable section

/-- The full-entry geometric `H^10` envelope for one standardized direct
source Taylor remainder column. -/
def entryComplexSourceInitialAmplitudeDirectTaylorRemainderH10Envelope
    (n r : ℕ) (W H : ℝ) (q : Option (Fin r)) (M : ℕ) : ℝ :=
  |(Real.sqrt (n : ℝ))⁻¹| *
    match q with
    | none => √(∑ m : Fin 11, geometricTaylorH10DerivativeEnvelope M
        (entryComplexOuterFeatureRadiusTwoEnvelope n r W H) (2 : ℝ)⁻¹ m ^ 2)
    | some _ => √(∑ m : Fin 11, geometricTaylorH10DerivativeEnvelope M
        (entryComplexOuterWeightCosineFeatureRadiusTwoEnvelope n r W H)
        (2 : ℝ)⁻¹ m ^ 2)

/-- The explicit finite Hilbert--Schmidt envelope of the complete
standardized output/response Cauchy-Taylor remainder family. -/
def entryComplexSourceInitialAmplitudeDirectTaylorRemainderH10EnvelopeHSNorm
    (n r : ℕ) (W H : ℝ) (M : ℕ) : ℝ :=
  √(∑ qk : Option (Fin r) × Fin n,
    entryComplexSourceInitialAmplitudeDirectTaylorRemainderH10Envelope
      n r W H qk.1 M ^ 2)

private theorem entryComplexSourceInitialAmplitudeDirectTaylorRemainderH10Envelope_nonneg
    (n r : ℕ) (W H : ℝ) (q : Option (Fin r)) (M : ℕ) :
    0 ≤ entryComplexSourceInitialAmplitudeDirectTaylorRemainderH10Envelope
      n r W H q M := by
  unfold entryComplexSourceInitialAmplitudeDirectTaylorRemainderH10Envelope
  cases q <;> exact mul_nonneg (abs_nonneg _) (Real.sqrt_nonneg _)

/-- On full entry, each standardized output or response source column has
its actual radius-two complex-Cauchy geometric `H^10` envelope. -/
theorem fullEntryEvent_norm_sourceInitialAmplitudeDirectTaylorRemainderH10Jet_le_of_complex
    {n r : ℕ} (B A W H : ℝ) (hH : 0 ≤ H)
    (z : InitializationCoordinate n r → ℝ) (hz : z ∈ fullEntryEvent n r B A W H)
    (q : Option (Fin r)) (k : Fin n) (M : ℕ) (hM : 10 ≤ M) :
    ‖sourceInitialAmplitudeDirectTaylorRemainderH10Jet
      (decodeInitialization z).1 (decodeInitialization z).2 q k M hM‖ ≤
      entryComplexSourceInitialAmplitudeDirectTaylorRemainderH10Envelope
        n r W H q M := by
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
        (fullEntryEvent_normalizedIntervalH10Norm_sub_outerFeature_sourceTaylorPolynomial_le_of_complex
          B A W H hH hz k M hM)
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
        (fullEntryEvent_normalizedIntervalH10Norm_sub_outerWeightCosineFeature_sourceTaylorPolynomial_le_of_complex
          B A W H hH hz k i M hM)
        (abs_nonneg _)

/-- On full entry, the complete standardized output/response direct-Taylor
remainder family has its finite Hilbert--Schmidt complex-Cauchy envelope. -/
theorem fullEntryEvent_sourceInitialAmplitudeDirectTaylorRemainderH10JetHSNorm_le_of_complex
    {n r : ℕ} (B A W H : ℝ) (hH : 0 ≤ H)
    (z : InitializationCoordinate n r → ℝ) (hz : z ∈ fullEntryEvent n r B A W H)
    (M : ℕ) (hM : 10 ≤ M) :
    sourceInitialAmplitudeDirectTaylorRemainderH10JetHSNorm
      (decodeInitialization z).1 (decodeInitialization z).2 M hM ≤
      entryComplexSourceInitialAmplitudeDirectTaylorRemainderH10EnvelopeHSNorm
        n r W H M := by
  unfold sourceInitialAmplitudeDirectTaylorRemainderH10JetHSNorm
    entryComplexSourceInitialAmplitudeDirectTaylorRemainderH10EnvelopeHSNorm
  apply Real.sqrt_le_sqrt
  apply Finset.sum_le_sum
  intro qk _
  exact (sq_le_sq₀ (norm_nonneg _)
    (entryComplexSourceInitialAmplitudeDirectTaylorRemainderH10Envelope_nonneg
      n r W H qk.1 M)).mpr
    (fullEntryEvent_norm_sourceInitialAmplitudeDirectTaylorRemainderH10Jet_le_of_complex
      B A W H hH z hz qk.1 qk.2 M hM)

end

end MMNNTrain
