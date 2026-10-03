import MMNNTrain.Initialization.EntryEvent.InitializationFullEntryComplexTaylorH10Field

/-!
Exact finite-cardinality simplification of the full-entry complex direct
Taylor `H^10` envelope.  It separates the output column from the `r`
response rows without selecting a degree or asymptotic rate.
-/

namespace MMNNTrain

noncomputable section

/-- The standardized complex-Cauchy `H^10` envelope of one output column. -/
def entryComplexSourceInitialAmplitudeDirectTaylorOutputH10Envelope
    (n r : ℕ) (W H : ℝ) (M : ℕ) : ℝ :=
  |(Real.sqrt (n : ℝ))⁻¹| *
    √(∑ m : Fin 11, geometricTaylorH10DerivativeEnvelope M
      (entryComplexOuterFeatureRadiusTwoEnvelope n r W H) (2 : ℝ)⁻¹ m ^ 2)

/-- The standardized complex-Cauchy `H^10` envelope of one response column. -/
def entryComplexSourceInitialAmplitudeDirectTaylorResponseH10Envelope
    (n r : ℕ) (W H : ℝ) (M : ℕ) : ℝ :=
  |(Real.sqrt (n : ℝ))⁻¹| *
    √(∑ m : Fin 11, geometricTaylorH10DerivativeEnvelope M
      (entryComplexOuterWeightCosineFeatureRadiusTwoEnvelope n r W H)
      (2 : ℝ)⁻¹ m ^ 2)

/-- The finite full-entry envelope consists of `n` output columns and `r n`
response columns. -/
theorem entryComplexSourceInitialAmplitudeDirectTaylorRemainderH10EnvelopeHSNorm_eq
    (n r : ℕ) (W H : ℝ) (M : ℕ) :
    entryComplexSourceInitialAmplitudeDirectTaylorRemainderH10EnvelopeHSNorm n r W H M =
      √((n : ℝ) *
          entryComplexSourceInitialAmplitudeDirectTaylorOutputH10Envelope n r W H M ^ 2 +
        (r : ℝ) * (n : ℝ) *
          entryComplexSourceInitialAmplitudeDirectTaylorResponseH10Envelope n r W H M ^ 2) := by
  unfold entryComplexSourceInitialAmplitudeDirectTaylorRemainderH10EnvelopeHSNorm
  rw [Fintype.sum_prod_type, Fintype.sum_option]
  simp only [entryComplexSourceInitialAmplitudeDirectTaylorRemainderH10Envelope,
    entryComplexSourceInitialAmplitudeDirectTaylorOutputH10Envelope,
    entryComplexSourceInitialAmplitudeDirectTaylorResponseH10Envelope]
  simp
  ring_nf

end

end MMNNTrain
