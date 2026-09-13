import MMNNTrain.InitializationFullEntryH10TaylorTail
import MMNNTrain.InitializationDirectTaylorH10Field

/-!
Threshold-only smooth-core `H^10` assembly for the standardized direct source
Taylor candidate on the full initialization entry event.

This is only a finite deterministic column-sum bound.  It does not make the
Taylor candidate into a Legendre projection, and it supplies neither a rate
nor a probability estimate.
-/

namespace MMNNTrain

open MeasureTheory Set

noncomputable section

/-- The threshold-only `H^10` envelope for one standardized direct-Taylor
source column.  `none` is the output column and `some i` is response column
`i`. -/
def entrySourceInitialAmplitudeDirectTaylorRemainderH10Envelope
    (n r : ℕ) (W H : ℝ) (q : Option (Fin r)) (M : ℕ) : ℝ :=
  |(Real.sqrt (n : ℝ))⁻¹| *
    match q with
    | none => entryOuterFeatureH10TaylorTailEnvelope n r W H M
    | some _ => entryOuterWeightCosineFeatureH10TaylorTailEnvelope n r W H M

/-- The explicit finite threshold-only Hilbert--Schmidt envelope of all
standardized output and response direct-Taylor source columns. -/
def entrySourceInitialAmplitudeDirectTaylorRemainderH10EnvelopeHSNorm
    (n r : ℕ) (W H : ℝ) (M : ℕ) : ℝ :=
  √(∑ qk : Option (Fin r) × Fin n,
    entrySourceInitialAmplitudeDirectTaylorRemainderH10Envelope
      n r W H qk.1 M ^ 2)

private theorem entrySourceInitialAmplitudeDirectTaylorRemainderH10Envelope_nonneg
    (n r : ℕ) (W H : ℝ) (q : Option (Fin r)) (M : ℕ) :
    0 ≤ entrySourceInitialAmplitudeDirectTaylorRemainderH10Envelope n r W H q M := by
  unfold entrySourceInitialAmplitudeDirectTaylorRemainderH10Envelope
  cases q <;> exact mul_nonneg (abs_nonneg _) (Real.sqrt_nonneg _)

/-- On the full entry event, each standardized direct-Taylor source column
has its threshold-only smooth-core `H^10` envelope. -/
theorem fullEntryEvent_norm_sourceInitialAmplitudeDirectTaylorRemainderH10Jet_le
    {n r : ℕ} (B A W H : ℝ) (hW : 0 ≤ W) (hH : 0 ≤ H)
    (z : InitializationCoordinate n r → ℝ) (hz : z ∈ fullEntryEvent n r B A W H)
    (q : Option (Fin r)) (k : Fin n) (M : ℕ) (hM : 10 ≤ M) :
    ‖sourceInitialAmplitudeDirectTaylorRemainderH10Jet
      (decodeInitialization z).1 (decodeInitialization z).2 q k M hM‖ ≤
      entrySourceInitialAmplitudeDirectTaylorRemainderH10Envelope n r W H q M := by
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
        (fullEntryEvent_normalizedIntervalH10Norm_sub_outerFeature_sourceTaylorPolynomial_le
          B A W H hW hH z hz k M hM)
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
        (fullEntryEvent_normalizedIntervalH10Norm_sub_outerWeightCosineFeature_sourceTaylorPolynomial_le
          B A W H hW hH z hz k i M hM)
        (abs_nonneg _)

/-- On the full entry event, the finite Hilbert--Schmidt norm of the entire
standardized direct-Taylor source remainder family is bounded by its explicit
threshold-only envelope.  This is not an analytic tail estimate. -/
theorem fullEntryEvent_sourceInitialAmplitudeDirectTaylorRemainderH10JetHSNorm_le
    {n r : ℕ} (B A W H : ℝ) (hW : 0 ≤ W) (hH : 0 ≤ H)
    (z : InitializationCoordinate n r → ℝ) (hz : z ∈ fullEntryEvent n r B A W H)
    (M : ℕ) (hM : 10 ≤ M) :
    sourceInitialAmplitudeDirectTaylorRemainderH10JetHSNorm
      (decodeInitialization z).1 (decodeInitialization z).2 M hM ≤
      entrySourceInitialAmplitudeDirectTaylorRemainderH10EnvelopeHSNorm n r W H M := by
  unfold sourceInitialAmplitudeDirectTaylorRemainderH10JetHSNorm
    entrySourceInitialAmplitudeDirectTaylorRemainderH10EnvelopeHSNorm
  apply Real.sqrt_le_sqrt
  apply Finset.sum_le_sum
  intro qk _
  exact (sq_le_sq₀ (norm_nonneg _)
    (entrySourceInitialAmplitudeDirectTaylorRemainderH10Envelope_nonneg
      n r W H qk.1 M)).mpr
    (fullEntryEvent_norm_sourceInitialAmplitudeDirectTaylorRemainderH10Jet_le
      B A W H hW hH z hz qk.1 qk.2 M hM)

end

end MMNNTrain
