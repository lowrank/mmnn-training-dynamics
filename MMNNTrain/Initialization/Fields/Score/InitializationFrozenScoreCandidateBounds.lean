import MMNNTrain.Initialization.Fields.Score.InitializationFrozenScoreComparison

/-!
Event-independent size bounds for the finite hidden-Taylor score candidates.
They are separated from a particular Taylor remainder mechanism.
-/

namespace MMNNTrain

noncomputable section

/-- The hidden-Taylor output-amplitude candidate is bounded by the literal
output-amplitude `ℓ¹` norm. -/
theorem initializationFullEntryHiddenTaylorOutputAmplitudeCandidate_abs_le_sum_abs
    {n r : ℕ} (z : InitializationCoordinate n r → ℝ) (M : ℕ) (x : ℝ) :
    |initializationFullEntryHiddenTaylorOutputAmplitudeCandidate z M x| ≤
      ∑ k, |(decodeInitialization z).2.outputAmplitude k| := by
  unfold initializationFullEntryHiddenTaylorOutputAmplitudeCandidate
  calc
    |∑ k, (decodeInitialization z).2.outputAmplitude k *
        Real.sin (outerPhaseHiddenTaylorCandidate (decodeInitialization z).1
          (decodeInitialization z).2 k M x)| ≤
        ∑ k, |(decodeInitialization z).2.outputAmplitude k *
          Real.sin (outerPhaseHiddenTaylorCandidate (decodeInitialization z).1
            (decodeInitialization z).2 k M x)| :=
      Finset.abs_sum_le_sum_abs _ Finset.univ
    _ = ∑ k, |(decodeInitialization z).2.outputAmplitude k| *
        |Real.sin (outerPhaseHiddenTaylorCandidate (decodeInitialization z).1
          (decodeInitialization z).2 k M x)| := by simp only [abs_mul]
    _ ≤ ∑ k, |(decodeInitialization z).2.outputAmplitude k| * 1 := by
      apply Finset.sum_le_sum
      intro k _
      exact mul_le_mul_of_nonneg_left (Real.abs_sin_le_one _) (abs_nonneg _)
    _ = _ := by simp only [mul_one]

/-- On full entry, the hidden-Taylor response candidate gains exactly one
outer-weight factor. -/
theorem fullEntryEvent_initializationFullEntryHiddenTaylorResponseCandidate_abs_le_sum_abs_mul
    {n r : ℕ} (B A W H : ℝ) {z : InitializationCoordinate n r → ℝ}
    (hz : z ∈ fullEntryEvent n r B A W H) (i : Fin r) (M : ℕ) (x : ℝ) :
    |initializationFullEntryHiddenTaylorResponseCandidate z M i x| ≤
      (∑ k, |(decodeInitialization z).2.outputAmplitude k|) * W := by
  have houter := fullEntryEvent_decoded_outerWeight_bounds B A W H z hz
  unfold initializationFullEntryHiddenTaylorResponseCandidate
  calc
    |∑ k, (decodeInitialization z).2.outputAmplitude k *
        outerWeightCosineHiddenTaylorCandidate (decodeInitialization z).1
          (decodeInitialization z).2 k i M x| ≤
        ∑ k, |(decodeInitialization z).2.outputAmplitude k *
          outerWeightCosineHiddenTaylorCandidate (decodeInitialization z).1
            (decodeInitialization z).2 k i M x| :=
      Finset.abs_sum_le_sum_abs _ Finset.univ
    _ = ∑ k, |(decodeInitialization z).2.outputAmplitude k| *
        |Real.cos (outerPhaseHiddenTaylorCandidate (decodeInitialization z).1
          (decodeInitialization z).2 k M x)| * |(decodeInitialization z).1.outerWeight k i| := by
      apply Finset.sum_congr rfl
      intro k _
      unfold outerWeightCosineHiddenTaylorCandidate
      rw [abs_mul, abs_mul]
      ring
    _ ≤ ∑ k, |(decodeInitialization z).2.outputAmplitude k| * 1 * W := by
      apply Finset.sum_le_sum
      intro k _
      calc
        |(decodeInitialization z).2.outputAmplitude k| *
            |Real.cos (outerPhaseHiddenTaylorCandidate (decodeInitialization z).1
              (decodeInitialization z).2 k M x)| *
            |(decodeInitialization z).1.outerWeight k i| ≤
            (|(decodeInitialization z).2.outputAmplitude k| * 1) *
              |(decodeInitialization z).1.outerWeight k i| :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) (abs_nonneg _))
            (abs_nonneg _)
        _ ≤ |(decodeInitialization z).2.outputAmplitude k| * 1 * W := by
          apply mul_le_mul_of_nonneg_left (houter k i)
          exact mul_nonneg (abs_nonneg _) (by norm_num)
    _ = _ := by
      rw [← Finset.sum_mul]
      simp only [mul_one]

end

end MMNNTrain
