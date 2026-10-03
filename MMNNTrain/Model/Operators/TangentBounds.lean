import MMNNTrain.Model.Operators.TangentAlgebra

/-!
Elementary deterministic bounds for the hidden blocks of the MMNN tangent
feature.  They are finite-sum consequences of `|cos| ≤ 1` and `|sin| ≤ 1`.
-/

namespace MMNNTrain

noncomputable section

/-- The hidden tangent coefficient is bounded by the weighted `ℓ¹` size of
the output-amplitude row against the corresponding fixed outer-weight column. -/
theorem abs_hiddenTangentCoefficient_le {n r : ℕ}
    (fixed : FixedParameters n r) (parameters : TrainableParameters n r)
    (i : Fin r) (x : ℝ) :
    |hiddenTangentCoefficient fixed parameters i x| ≤
      ∑ k, |parameters.outputAmplitude k| * |fixed.outerWeight k i| := by
  unfold hiddenTangentCoefficient
  calc
    |∑ k, parameters.outputAmplitude k *
        Real.cos (outerPhase fixed parameters k x) * fixed.outerWeight k i| ≤
        ∑ k, |parameters.outputAmplitude k *
          Real.cos (outerPhase fixed parameters k x) * fixed.outerWeight k i| :=
      Finset.abs_sum_le_sum_abs _ Finset.univ
    _ ≤ ∑ k, |parameters.outputAmplitude k| * |fixed.outerWeight k i| := by
      apply Finset.sum_le_sum
      intro k hk
      rw [abs_mul, abs_mul]
      calc
        |parameters.outputAmplitude k| *
            |Real.cos (outerPhase fixed parameters k x)| * |fixed.outerWeight k i| =
            (|parameters.outputAmplitude k| * |fixed.outerWeight k i|) *
              |Real.cos (outerPhase fixed parameters k x)| := by ring
        _ ≤ (|parameters.outputAmplitude k| * |fixed.outerWeight k i|) * 1 :=
          mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _)
            (mul_nonneg (abs_nonneg _) (abs_nonneg _))
        _ = |parameters.outputAmplitude k| * |fixed.outerWeight k i| := by ring

/-- The hidden-bias coordinate of the tangent feature is exactly the bounded
hidden tangent coefficient. -/
theorem abs_networkTangentFeature_hiddenBias_le {n r : ℕ}
    (fixed : FixedParameters n r) (parameters : TrainableParameters n r)
    (i : Fin r) (x : ℝ) :
    |(networkTangentFeature fixed parameters x).hiddenBias i| ≤
      ∑ k, |parameters.outputAmplitude k| * |fixed.outerWeight k i| := by
  simpa only [networkTangentFeature] using
    abs_hiddenTangentCoefficient_le fixed parameters i x

/-- A hidden-weight tangent coordinate obeys the same envelope, since its
additional inner sine feature has absolute value at most one. -/
theorem abs_networkTangentFeature_hiddenWeight_le {n r : ℕ}
    (fixed : FixedParameters n r) (parameters : TrainableParameters n r)
    (i : Fin r) (j : Fin n) (x : ℝ) :
    |(networkTangentFeature fixed parameters x).hiddenWeight i j| ≤
      ∑ k, |parameters.outputAmplitude k| * |fixed.outerWeight k i| := by
  change |hiddenTangentCoefficient fixed parameters i x * innerFeature fixed j x| ≤ _
  rw [abs_mul]
  have hinter : |innerFeature fixed j x| ≤ 1 := by
    unfold innerFeature
    exact Real.abs_sin_le_one _
  calc
    |hiddenTangentCoefficient fixed parameters i x| * |innerFeature fixed j x| ≤
        |hiddenTangentCoefficient fixed parameters i x| * 1 :=
      mul_le_mul_of_nonneg_left hinter (abs_nonneg _)
    _ = |hiddenTangentCoefficient fixed parameters i x| := by ring
    _ ≤ ∑ k, |parameters.outputAmplitude k| * |fixed.outerWeight k i| :=
      abs_hiddenTangentCoefficient_le fixed parameters i x

end

end MMNNTrain
