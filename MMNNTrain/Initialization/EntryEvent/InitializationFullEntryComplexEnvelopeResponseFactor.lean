import MMNNTrain.Initialization.EntryEvent.InitializationFullEntryComplexEnvelopeAmplitudeRelation

/-!
Scalar square-root factorization for common output/response envelope factors.
The response amplitude is replaced only by its exact `W` multiple.
-/

namespace MMNNTrain

noncomputable section

/-- A common nonnegative output factor and its `W`-weighted response factor
combine exactly into one square root. -/
theorem sqrt_entryComplexOuterFeature_response_commonFactor_sq
    (n r : ℕ) (W H c P : ℝ) (hc : 0 ≤ c) (hP : 0 ≤ P) :
    √((c * entryComplexOuterFeatureRadiusTwoEnvelope n r W H * P) ^ 2 +
      (r : ℝ) *
        (c * entryComplexOuterWeightCosineFeatureRadiusTwoEnvelope n r W H * P) ^ 2) =
      c * entryComplexOuterFeatureRadiusTwoEnvelope n r W H * P *
        √(1 + (r : ℝ) * W ^ 2) := by
  let A := entryComplexOuterFeatureRadiusTwoEnvelope n r W H
  have hA : 0 ≤ A := (entryComplexOuterFeatureRadiusTwoEnvelope_pos n r W H).le
  have hcommon : 0 ≤ c * A * P := mul_nonneg (mul_nonneg hc hA) hP
  rw [entryComplexOuterWeightCosineFeatureRadiusTwoEnvelope_eq]
  change √((c * A * P) ^ 2 + (r : ℝ) * (c * (W * A) * P) ^ 2) =
    c * A * P * √(1 + (r : ℝ) * W ^ 2)
  rw [show (c * A * P) ^ 2 + (r : ℝ) * (c * (W * A) * P) ^ 2 =
      (c * A * P) ^ 2 * (1 + (r : ℝ) * W ^ 2) by ring,
    Real.sqrt_mul (sq_nonneg (c * A * P)), Real.sqrt_sq_eq_abs,
    abs_of_nonneg hcommon]

end

end MMNNTrain
