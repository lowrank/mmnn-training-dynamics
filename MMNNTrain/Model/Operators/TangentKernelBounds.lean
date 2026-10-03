import MMNNTrain.Model.Operators.TangentBounds
import MMNNTrain.Model.Operators.TangentKernel
import Mathlib.Tactic

/-!
Deterministic diagonal bounds for the finite MMNN tangent Gram kernel.

The bound retains the row--column sums already occurring in the coordinate
estimate for the hidden tangent feature.  In particular, it introduces no
extra norm infrastructure or probabilistic hypothesis.
-/

namespace MMNNTrain

noncomputable section

/-- The diagonal tangent kernel is a squared trainable-space norm, hence is
nonnegative. -/
theorem tangentKernel_diagonal_nonneg {n r : ℕ} (fixed : FixedParameters n r)
    (parameters : TrainableParameters n r) (x : ℝ) :
    0 ≤ tangentKernel fixed parameters x x := by
  change 0 ≤ trainableNormSq (networkTangentFeature fixed parameters x)
  exact trainableNormSq_nonneg _

/-- A pointwise finite-width envelope for the diagonal tangent kernel.

The first two tangent blocks contribute at most `1 + n`; the hidden-bias and
hidden-weight blocks are controlled by the squared weighted output-amplitude
row sums. -/
theorem tangentKernel_diagonal_le {n r : ℕ} (fixed : FixedParameters n r)
    (parameters : TrainableParameters n r) (x : ℝ) :
    tangentKernel fixed parameters x x ≤
      1 + (n : ℝ) + ((n : ℝ) + 1) *
        ∑ i, (∑ k, |parameters.outputAmplitude k| * |fixed.outerWeight k i|) ^ 2 := by
  classical
  let rowColumnBound : Fin r → ℝ := fun i =>
    ∑ k, |parameters.outputAmplitude k| * |fixed.outerWeight k i|
  have hbound_nonneg (i : Fin r) : 0 ≤ rowColumnBound i := by
    dsimp [rowColumnBound]
    exact Finset.sum_nonneg fun k _ =>
      mul_nonneg (abs_nonneg _) (abs_nonneg _)
  have hhidden_sq (i : Fin r) :
      hiddenTangentCoefficient fixed parameters i x ^ 2 ≤ rowColumnBound i ^ 2 := by
    have habs_sq : |hiddenTangentCoefficient fixed parameters i x| ^ 2 ≤
        rowColumnBound i ^ 2 :=
      (sq_le_sq₀ (abs_nonneg _) (hbound_nonneg i)).2 (by
        simpa only [rowColumnBound] using
          abs_hiddenTangentCoefficient_le fixed parameters i x)
    simpa only [sq_abs] using habs_sq
  have houter_sq (k : Fin n) : outerFeature fixed parameters k x ^ 2 ≤ 1 := by
    unfold outerFeature
    exact Real.sin_sq_le_one _
  have hinner_sq (j : Fin n) : innerFeature fixed j x ^ 2 ≤ 1 := by
    unfold innerFeature
    exact Real.sin_sq_le_one _
  have hweight_sq (i : Fin r) (j : Fin n) :
      (hiddenTangentCoefficient fixed parameters i x * innerFeature fixed j x) ^ 2 ≤
        rowColumnBound i ^ 2 := by
    rw [mul_pow]
    calc
      hiddenTangentCoefficient fixed parameters i x ^ 2 * innerFeature fixed j x ^ 2 ≤
          rowColumnBound i ^ 2 * innerFeature fixed j x ^ 2 :=
        mul_le_mul_of_nonneg_right (hhidden_sq i) (sq_nonneg _)
      _ ≤ rowColumnBound i ^ 2 * 1 :=
        mul_le_mul_of_nonneg_left (hinner_sq j) (sq_nonneg _)
      _ = rowColumnBound i ^ 2 := by ring
  have houter_sum : (∑ k, outerFeature fixed parameters k x ^ 2) ≤ (n : ℝ) := by
    calc
      ∑ k, outerFeature fixed parameters k x ^ 2 ≤ ∑ _k : Fin n, (1 : ℝ) :=
        Finset.sum_le_sum fun k _ => houter_sq k
      _ = (n : ℝ) := by simp
  have hhidden_sum :
      (∑ i, hiddenTangentCoefficient fixed parameters i x ^ 2) ≤
        ∑ i, rowColumnBound i ^ 2 :=
    Finset.sum_le_sum fun i _ => hhidden_sq i
  have hweight_sum :
      (∑ i, ∑ j,
        (hiddenTangentCoefficient fixed parameters i x * innerFeature fixed j x) ^ 2) ≤
        (n : ℝ) * ∑ i, rowColumnBound i ^ 2 := by
    calc
      (∑ i, ∑ j,
        (hiddenTangentCoefficient fixed parameters i x * innerFeature fixed j x) ^ 2) ≤
          ∑ i, ∑ _j : Fin n, rowColumnBound i ^ 2 := by
            apply Finset.sum_le_sum
            intro i _
            exact Finset.sum_le_sum fun j _ => hweight_sq i j
      _ = ∑ i, (n : ℝ) * rowColumnBound i ^ 2 := by
            apply Finset.sum_congr rfl
            intro i _
            simp
      _ = (n : ℝ) * ∑ i, rowColumnBound i ^ 2 := by
            rw [Finset.mul_sum]
  change trainableNormSq (networkTangentFeature fixed parameters x) ≤ _
  rw [trainableNormSq_eq_sum_squares]
  change
    1 ^ 2 + (∑ k, outerFeature fixed parameters k x ^ 2) +
        (∑ i, hiddenTangentCoefficient fixed parameters i x ^ 2) +
        (∑ i, ∑ j,
          (hiddenTangentCoefficient fixed parameters i x * innerFeature fixed j x) ^ 2) ≤ _
  calc
    1 ^ 2 + (∑ k, outerFeature fixed parameters k x ^ 2) +
        (∑ i, hiddenTangentCoefficient fixed parameters i x ^ 2) +
        (∑ i, ∑ j,
          (hiddenTangentCoefficient fixed parameters i x * innerFeature fixed j x) ^ 2) ≤
        1 ^ 2 + (n : ℝ) + (∑ i, rowColumnBound i ^ 2) +
          (n : ℝ) * ∑ i, rowColumnBound i ^ 2 := by
            exact add_le_add
              (add_le_add
                (add_le_add (le_refl _) houter_sum)
                hhidden_sum)
              hweight_sum
    _ = 1 + (n : ℝ) + ((n : ℝ) + 1) * ∑ i, rowColumnBound i ^ 2 := by ring
    _ = 1 + (n : ℝ) + ((n : ℝ) + 1) *
        ∑ i, (∑ k, |parameters.outputAmplitude k| * |fixed.outerWeight k i|) ^ 2 := by
          rfl

end

end MMNNTrain
