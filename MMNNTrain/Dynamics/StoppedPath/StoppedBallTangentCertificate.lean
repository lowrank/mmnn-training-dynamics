import MMNNTrain.Model.Operators.TangentKernelBounds
import MMNNTrain.Model.Network.TrainableMetric

/-!
Deterministic tangent-kernel control on a genuine Euclidean/Frobenius stopped
ball.  This turns the existing pointwise tangent envelope into the uniform
ball input needed by a later Hessian and trajectory argument; it makes no
Hessian or descent assertion itself.
-/

namespace MMNNTrain

noncomputable section

/-- One output-amplitude coordinate changes by at most the genuine
Euclidean/Frobenius distance between two trainable parameter vectors. -/
theorem abs_outputAmplitude_sub_le_trainableEuclideanDistance
    {n r : ℕ} (center parameters : TrainableParameters n r) (k : Fin n) :
    |parameters.outputAmplitude k - center.outputAmplitude k| ≤
      trainableEuclideanDistance center parameters := by
  rw [trainableEuclideanDistance_eq_sqrt_trainableDistanceSq]
  apply (sq_le_sq₀ (abs_nonneg _) (Real.sqrt_nonneg _)).1
  rw [sq_abs, Real.sq_sqrt (trainableDistanceSq_nonneg center parameters)]
  unfold trainableDistanceSq
  have hAmplitude :
      (parameters.outputAmplitude k - center.outputAmplitude k) ^ 2 ≤
        ∑ j, (parameters.outputAmplitude j - center.outputAmplitude j) ^ 2 :=
    Finset.single_le_sum
      (f := fun j => (parameters.outputAmplitude j - center.outputAmplitude j) ^ 2)
      (fun j _ => sq_nonneg _) (Finset.mem_univ k)
  have hBias : 0 ≤ (parameters.outputBias - center.outputBias) ^ 2 := sq_nonneg _
  have hHiddenBias : 0 ≤ ∑ i,
      (parameters.hiddenBias i - center.hiddenBias i) ^ 2 :=
    Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hHiddenWeight : 0 ≤ ∑ i, ∑ j,
      (parameters.hiddenWeight i j - center.hiddenWeight i j) ^ 2 :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  nlinarith

/-- A point in a Euclidean/Frobenius ball has each output amplitude bounded
by its center value plus the ball radius. -/
theorem abs_outputAmplitude_le_of_trainableEuclideanDistance_le
    {n r : ℕ} (center parameters : TrainableParameters n r) (ρ : ℝ)
    (hball : trainableEuclideanDistance center parameters ≤ ρ) (k : Fin n) :
    |parameters.outputAmplitude k| ≤ |center.outputAmplitude k| + ρ := by
  calc
    |parameters.outputAmplitude k| =
        |(parameters.outputAmplitude k - center.outputAmplitude k) +
          center.outputAmplitude k| := by
      congr 1
      ring
    _ ≤ |parameters.outputAmplitude k - center.outputAmplitude k| +
          |center.outputAmplitude k| := abs_add_le _ _
    _ ≤ trainableEuclideanDistance center parameters + |center.outputAmplitude k| :=
      add_le_add
        (abs_outputAmplitude_sub_le_trainableEuclideanDistance center parameters k) le_rfl
    _ ≤ ρ + |center.outputAmplitude k| := add_le_add_left hball _
    _ = |center.outputAmplitude k| + ρ := by ring

/-- The stopped-ball diagonal envelope obtained from the center output
amplitudes and the fixed outer-weight matrix. -/
def stoppedBallTangentKernelDiagonalEnvelope {n r : ℕ}
    (fixed : FixedParameters n r) (center : TrainableParameters n r) (ρ : ℝ) : ℝ :=
  1 + (n : ℝ) + ((n : ℝ) + 1) *
    ∑ i, (∑ k, (|center.outputAmplitude k| + ρ) * |fixed.outerWeight k i|) ^ 2

/-- The concrete tangent-kernel diagonal is uniformly controlled throughout
the Euclidean/Frobenius stopped ball about `center`. -/
theorem tangentKernel_diagonal_le_stoppedBallEnvelope
    {n r : ℕ} (fixed : FixedParameters n r) (center parameters : TrainableParameters n r)
    (ρ x : ℝ) (hball : trainableEuclideanDistance center parameters ≤ ρ) :
    tangentKernel fixed parameters x x ≤
      stoppedBallTangentKernelDiagonalEnvelope fixed center ρ := by
  have hρ : 0 ≤ ρ := by
    exact (le_trans (by
      unfold trainableEuclideanDistance
      exact dist_nonneg) hball)
  have hrow (i : Fin r) :
      ∑ k, |parameters.outputAmplitude k| * |fixed.outerWeight k i| ≤
        ∑ k, (|center.outputAmplitude k| + ρ) * |fixed.outerWeight k i| := by
    apply Finset.sum_le_sum
    intro k _
    exact mul_le_mul_of_nonneg_right
      (abs_outputAmplitude_le_of_trainableEuclideanDistance_le center parameters ρ hball k)
      (abs_nonneg _)
  have hrow_nonneg (i : Fin r) : 0 ≤
      ∑ k, |parameters.outputAmplitude k| * |fixed.outerWeight k i| :=
    Finset.sum_nonneg fun k _ => mul_nonneg (abs_nonneg _) (abs_nonneg _)
  have hball_row_nonneg (i : Fin r) : 0 ≤
      ∑ k, (|center.outputAmplitude k| + ρ) * |fixed.outerWeight k i| :=
    Finset.sum_nonneg fun k _ =>
      mul_nonneg (add_nonneg (abs_nonneg _) hρ) (abs_nonneg _)
  have hsquares :
      ∑ i, (∑ k, |parameters.outputAmplitude k| * |fixed.outerWeight k i|) ^ 2 ≤
        ∑ i, (∑ k, (|center.outputAmplitude k| + ρ) *
          |fixed.outerWeight k i|) ^ 2 := by
    apply Finset.sum_le_sum
    intro i _
    exact (sq_le_sq₀ (hrow_nonneg i) (hball_row_nonneg i)).2 (hrow i)
  calc
    tangentKernel fixed parameters x x ≤
        1 + (n : ℝ) + ((n : ℝ) + 1) *
          ∑ i, (∑ k, |parameters.outputAmplitude k| * |fixed.outerWeight k i|) ^ 2 :=
      tangentKernel_diagonal_le fixed parameters x
    _ ≤ 1 + (n : ℝ) + ((n : ℝ) + 1) *
          ∑ i, (∑ k, (|center.outputAmplitude k| + ρ) *
            |fixed.outerWeight k i|) ^ 2 := by
      gcongr
    _ = stoppedBallTangentKernelDiagonalEnvelope fixed center ρ := rfl

end

end MMNNTrain
