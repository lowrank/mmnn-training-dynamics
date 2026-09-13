import MMNNTrain.InitializationFullEntryComplexTaylorH10EnvelopeSum

/-!
Exact extraction of the common radius-two geometric factor from the output
and response direct-Taylor `H^10` envelopes.  The remaining finite
derivative sum is retained explicitly.
-/

namespace MMNNTrain

noncomputable section

private theorem scaled_geometricTaylorH10Envelope_factor
    (n M : ℕ) (A : ℝ) :
    |(Real.sqrt (n : ℝ))⁻¹| *
      √(∑ m : Fin 11, geometricTaylorH10DerivativeEnvelope M A (2 : ℝ)⁻¹ m ^ 2) =
      ((2 : ℝ)⁻¹) ^ (M + 1) *
        (|(Real.sqrt (n : ℝ))⁻¹| *
          √(∑ m : Fin 11,
            (((2 : ℝ)⁻¹) ^ m.1 * A * (M + 1).factorial /
              (M - m.1).factorial) ^ 2)) := by
  have hq : 0 ≤ ((2 : ℝ)⁻¹) ^ (M + 1) := by positivity
  have hsum :
      (∑ m : Fin 11, geometricTaylorH10DerivativeEnvelope M A (2 : ℝ)⁻¹ m ^ 2) =
        (((2 : ℝ)⁻¹) ^ (M + 1)) ^ 2 *
          ∑ m : Fin 11,
            (((2 : ℝ)⁻¹) ^ m.1 * A * (M + 1).factorial /
              (M - m.1).factorial) ^ 2 := by
    calc
      (∑ m : Fin 11, geometricTaylorH10DerivativeEnvelope M A (2 : ℝ)⁻¹ m ^ 2) =
          ∑ m : Fin 11,
            (((2 : ℝ)⁻¹) ^ (M + 1) *
              (((1 / 2 : ℝ)) ^ m.1 * A * (M + 1).factorial /
                (M - m.1).factorial)) ^ 2 := by
          simp_rw [geometricTaylorH10DerivativeEnvelope_factor]
      _ = ∑ m : Fin 11, (((2 : ℝ)⁻¹) ^ (M + 1)) ^ 2 *
          (((2 : ℝ)⁻¹) ^ m.1 * A * (M + 1).factorial /
            (M - m.1).factorial) ^ 2 := by
          apply Finset.sum_congr rfl
          intro m _
          ring
      _ = (((2 : ℝ)⁻¹) ^ (M + 1)) ^ 2 *
          ∑ m : Fin 11,
            (((2 : ℝ)⁻¹) ^ m.1 * A * (M + 1).factorial /
              (M - m.1).factorial) ^ 2 := by
          rw [Finset.mul_sum]
  rw [hsum, Real.sqrt_mul (sq_nonneg (((2 : ℝ)⁻¹) ^ (M + 1))),
    Real.sqrt_sq_eq_abs, abs_of_nonneg hq]
  ring_nf

/-- The output-column complex-Cauchy `H^10` envelope has the exact common
radius-two factor `(1 / 2)^(M + 1)`. -/
theorem entryComplexSourceInitialAmplitudeDirectTaylorOutputH10Envelope_factor
    (n r : ℕ) (W H : ℝ) (M : ℕ) :
    entryComplexSourceInitialAmplitudeDirectTaylorOutputH10Envelope n r W H M =
      ((2 : ℝ)⁻¹) ^ (M + 1) *
        (|(Real.sqrt (n : ℝ))⁻¹| *
          √(∑ m : Fin 11,
            (((2 : ℝ)⁻¹) ^ m.1 *
              entryComplexOuterFeatureRadiusTwoEnvelope n r W H *
              (M + 1).factorial / (M - m.1).factorial) ^ 2)) := by
  unfold entryComplexSourceInitialAmplitudeDirectTaylorOutputH10Envelope
  exact scaled_geometricTaylorH10Envelope_factor n M
    (entryComplexOuterFeatureRadiusTwoEnvelope n r W H)

/-- The response-column complex-Cauchy `H^10` envelope has the same exact
radius-two factor `(1 / 2)^(M + 1)`. -/
theorem entryComplexSourceInitialAmplitudeDirectTaylorResponseH10Envelope_factor
    (n r : ℕ) (W H : ℝ) (M : ℕ) :
    entryComplexSourceInitialAmplitudeDirectTaylorResponseH10Envelope n r W H M =
      ((2 : ℝ)⁻¹) ^ (M + 1) *
        (|(Real.sqrt (n : ℝ))⁻¹| *
          √(∑ m : Fin 11,
            (((2 : ℝ)⁻¹) ^ m.1 *
              entryComplexOuterWeightCosineFeatureRadiusTwoEnvelope n r W H *
              (M + 1).factorial / (M - m.1).factorial) ^ 2)) := by
  unfold entryComplexSourceInitialAmplitudeDirectTaylorResponseH10Envelope
  exact scaled_geometricTaylorH10Envelope_factor n M
    (entryComplexOuterWeightCosineFeatureRadiusTwoEnvelope n r W H)

end

end MMNNTrain
