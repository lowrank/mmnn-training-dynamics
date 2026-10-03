import MMNNTrain.Initialization.EntryEvent.InitializationFullEntryComplexTaylorH10EnvelopeFactor

/-!
Exact extraction of the common radius-two geometric factor from the finite
full-entry direct-Taylor `H^10` Hilbert--Schmidt envelope.
-/

namespace MMNNTrain

noncomputable section

/-- The non-geometric part of one output-column `H^10` envelope. -/
def entryComplexSourceInitialAmplitudeDirectTaylorOutputH10ResidualEnvelope
    (n r : ℕ) (W H : ℝ) (M : ℕ) : ℝ :=
  |(Real.sqrt (n : ℝ))⁻¹| *
    √(∑ m : Fin 11,
      (((2 : ℝ)⁻¹) ^ m.1 *
        entryComplexOuterFeatureRadiusTwoEnvelope n r W H *
        (M + 1).factorial / (M - m.1).factorial) ^ 2)

/-- The non-geometric part of one response-column `H^10` envelope. -/
def entryComplexSourceInitialAmplitudeDirectTaylorResponseH10ResidualEnvelope
    (n r : ℕ) (W H : ℝ) (M : ℕ) : ℝ :=
  |(Real.sqrt (n : ℝ))⁻¹| *
    √(∑ m : Fin 11,
      (((2 : ℝ)⁻¹) ^ m.1 *
        entryComplexOuterWeightCosineFeatureRadiusTwoEnvelope n r W H *
        (M + 1).factorial / (M - m.1).factorial) ^ 2)

/-- The finite Hilbert--Schmidt aggregation of the two residual envelopes. -/
def entryComplexSourceInitialAmplitudeDirectTaylorRemainderH10ResidualEnvelopeHSNorm
    (n r : ℕ) (W H : ℝ) (M : ℕ) : ℝ :=
  √((n : ℝ) *
      entryComplexSourceInitialAmplitudeDirectTaylorOutputH10ResidualEnvelope n r W H M ^ 2 +
    (r : ℝ) * (n : ℝ) *
      entryComplexSourceInitialAmplitudeDirectTaylorResponseH10ResidualEnvelope n r W H M ^ 2)

private theorem sqrt_weighted_sq_factor
    (q a b x y : ℝ) (hq : 0 ≤ q) :
    √(a * (q * x) ^ 2 + b * (q * y) ^ 2) =
      q * √(a * x ^ 2 + b * y ^ 2) := by
  rw [show
    a * (q * x) ^ 2 + b * (q * y) ^ 2 =
      q ^ 2 * (a * x ^ 2 + b * y ^ 2) by ring]
  rw [Real.sqrt_mul (sq_nonneg q), Real.sqrt_sq_eq_abs, abs_of_nonneg hq]

/-- The finite full-entry complex-Cauchy `H^10` Hilbert--Schmidt envelope
has the exact common factor `(1 / 2)^(M + 1)`. -/
theorem entryComplexSourceInitialAmplitudeDirectTaylorRemainderH10EnvelopeHSNorm_factor
    (n r : ℕ) (W H : ℝ) (M : ℕ) :
    entryComplexSourceInitialAmplitudeDirectTaylorRemainderH10EnvelopeHSNorm n r W H M =
      ((2 : ℝ)⁻¹) ^ (M + 1) *
        entryComplexSourceInitialAmplitudeDirectTaylorRemainderH10ResidualEnvelopeHSNorm
          n r W H M := by
  rw [entryComplexSourceInitialAmplitudeDirectTaylorRemainderH10EnvelopeHSNorm_eq,
    entryComplexSourceInitialAmplitudeDirectTaylorOutputH10Envelope_factor,
    entryComplexSourceInitialAmplitudeDirectTaylorResponseH10Envelope_factor]
  unfold entryComplexSourceInitialAmplitudeDirectTaylorRemainderH10ResidualEnvelopeHSNorm
  unfold entryComplexSourceInitialAmplitudeDirectTaylorOutputH10ResidualEnvelope
  unfold entryComplexSourceInitialAmplitudeDirectTaylorResponseH10ResidualEnvelope
  apply sqrt_weighted_sq_factor
  positivity

end

end MMNNTrain
