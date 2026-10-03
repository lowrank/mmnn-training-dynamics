import MMNNTrain.Model.Operators.TangentKernelBounds

/-!
Uniform-coordinate simplification of the deterministic diagonal tangent-kernel
bound.  The result is intended for later initialization tail complements.
-/

namespace MMNNTrain

noncomputable section

/-- Uniform bounds on the output amplitudes and fixed outer weights give an
explicit finite upper bound for every diagonal tangent-kernel value. -/
theorem tangentKernel_diagonal_le_uniform_outputAmplitude_outerWeight
    {n r : ℕ} (fixed : FixedParameters n r) (parameters : TrainableParameters n r)
    (A W : ℝ) (hA : 0 ≤ A) (hW : 0 ≤ W)
    (houtputAmplitude : ∀ k, |parameters.outputAmplitude k| ≤ A)
    (houterWeight : ∀ k i, |fixed.outerWeight k i| ≤ W) (x : ℝ) :
    tangentKernel fixed parameters x x ≤
      1 + (n : ℝ) + ((n : ℝ) + 1) * (r : ℝ) * ((n : ℝ) * A * W) ^ 2 := by
  classical
  let rowColumnBound : Fin r → ℝ := fun i =>
    ∑ k, |parameters.outputAmplitude k| * |fixed.outerWeight k i|
  have hrow_nonneg (i : Fin r) : 0 ≤ rowColumnBound i := by
    dsimp [rowColumnBound]
    exact Finset.sum_nonneg fun k _ =>
      mul_nonneg (abs_nonneg _) (abs_nonneg _)
  have hproduct_nonneg : 0 ≤ (n : ℝ) * A * W := by positivity
  have hrow (i : Fin r) : rowColumnBound i ≤ (n : ℝ) * A * W := by
    calc
      rowColumnBound i ≤ ∑ _k : Fin n, A * W := by
        apply Finset.sum_le_sum
        intro k _
        calc
          |parameters.outputAmplitude k| * |fixed.outerWeight k i| ≤
              A * |fixed.outerWeight k i| :=
            mul_le_mul_of_nonneg_right (houtputAmplitude k) (abs_nonneg _)
          _ ≤ A * W :=
            mul_le_mul_of_nonneg_left (houterWeight k i) hA
      _ = (n : ℝ) * A * W := by simp [mul_assoc]
  have hrow_sq (i : Fin r) :
      rowColumnBound i ^ 2 ≤ ((n : ℝ) * A * W) ^ 2 :=
    (sq_le_sq₀ (hrow_nonneg i) hproduct_nonneg).2 (hrow i)
  have hsum_sq :
      (∑ i, rowColumnBound i ^ 2) ≤ (r : ℝ) * ((n : ℝ) * A * W) ^ 2 := by
    calc
      (∑ i, rowColumnBound i ^ 2) ≤ ∑ _i : Fin r, ((n : ℝ) * A * W) ^ 2 :=
        Finset.sum_le_sum fun i _ => hrow_sq i
      _ = (r : ℝ) * ((n : ℝ) * A * W) ^ 2 := by simp
  calc
    tangentKernel fixed parameters x x ≤
        1 + (n : ℝ) + ((n : ℝ) + 1) * ∑ i, rowColumnBound i ^ 2 := by
      simpa only [rowColumnBound] using tangentKernel_diagonal_le fixed parameters x
    _ ≤ 1 + (n : ℝ) + ((n : ℝ) + 1) *
        ((r : ℝ) * ((n : ℝ) * A * W) ^ 2) := by
      exact add_le_add (le_refl _)
        (mul_le_mul_of_nonneg_left hsum_sq (show 0 ≤ (n : ℝ) + 1 by positivity))
    _ = 1 + (n : ℝ) + ((n : ℝ) + 1) * (r : ℝ) *
        ((n : ℝ) * A * W) ^ 2 := by ring

end

end MMNNTrain
