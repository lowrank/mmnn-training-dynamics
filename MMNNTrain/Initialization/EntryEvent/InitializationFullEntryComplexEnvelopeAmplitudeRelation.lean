import MMNNTrain.Initialization.EntryEvent.InitializationFullEntryComplexOuterResponseCauchyTail

/-!
Deterministic comparison of the full-entry complex output and response
amplitudes.  The response envelope is the outer-weight scale times the shared
outer-phase envelope; no Taylor-degree, covariance, or dynamics claim is
made here.
-/

namespace MMNNTrain

noncomputable section

/-- The common full-entry radius-two outer-feature amplitude is strictly
positive. -/
theorem entryComplexOuterFeatureRadiusTwoEnvelope_pos
    (n r : ℕ) (W H : ℝ) :
    0 < entryComplexOuterFeatureRadiusTwoEnvelope n r W H := by
  unfold entryComplexOuterFeatureRadiusTwoEnvelope
  exact Real.exp_pos _

/-- A response-column complex amplitude is exactly its outer-weight scale
times the common output-column amplitude. -/
theorem entryComplexOuterWeightCosineFeatureRadiusTwoEnvelope_eq
    (n r : ℕ) (W H : ℝ) :
    entryComplexOuterWeightCosineFeatureRadiusTwoEnvelope n r W H =
      W * entryComplexOuterFeatureRadiusTwoEnvelope n r W H := rfl

/-- Squared response amplitude carries precisely the squared outer-weight
factor, the form used by finite Hilbert--Schmidt aggregation. -/
theorem sq_entryComplexOuterWeightCosineFeatureRadiusTwoEnvelope
    (n r : ℕ) (W H : ℝ) :
    entryComplexOuterWeightCosineFeatureRadiusTwoEnvelope n r W H ^ 2 =
      W ^ 2 * entryComplexOuterFeatureRadiusTwoEnvelope n r W H ^ 2 := by
  rw [entryComplexOuterWeightCosineFeatureRadiusTwoEnvelope_eq]
  ring

/-- At a nonnegative outer-weight scale, the response amplitude is
nonnegative. -/
theorem entryComplexOuterWeightCosineFeatureRadiusTwoEnvelope_nonneg
    (n r : ℕ) (W H : ℝ) (hW : 0 ≤ W) :
    0 ≤ entryComplexOuterWeightCosineFeatureRadiusTwoEnvelope n r W H := by
  rw [entryComplexOuterWeightCosineFeatureRadiusTwoEnvelope_eq]
  exact mul_nonneg hW (entryComplexOuterFeatureRadiusTwoEnvelope_pos n r W H).le

/-- If the outer-weight cap is at most one, each response amplitude is at
most the common output amplitude. -/
theorem entryComplexOuterWeightCosineFeatureRadiusTwoEnvelope_le_output
    (n r : ℕ) (W H : ℝ) (hW : W ≤ 1) :
    entryComplexOuterWeightCosineFeatureRadiusTwoEnvelope n r W H ≤
      entryComplexOuterFeatureRadiusTwoEnvelope n r W H := by
  rw [entryComplexOuterWeightCosineFeatureRadiusTwoEnvelope_eq]
  exact (mul_le_mul_of_nonneg_right hW
    (entryComplexOuterFeatureRadiusTwoEnvelope_pos n r W H).le).trans_eq
      (one_mul _)

end

end MMNNTrain
