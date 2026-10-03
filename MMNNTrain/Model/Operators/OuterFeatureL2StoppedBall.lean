import MMNNTrain.Initialization.EntryKick.Output.InitializationFirstKickOuterFeatureMovement
import MMNNTrain.Dynamics.StoppedPath.StoppedBallTangentCertificate

namespace MMNNTrain

open MeasureTheory

noncomputable section

private theorem abs_hiddenBias_sub_le_trainableEuclideanDistance
    {n r : ℕ} (center parameters : TrainableParameters n r) (i : Fin r) :
    |parameters.hiddenBias i - center.hiddenBias i| ≤
      trainableEuclideanDistance center parameters := by
  rw [trainableEuclideanDistance_eq_sqrt_trainableDistanceSq]
  apply (sq_le_sq₀ (abs_nonneg _) (Real.sqrt_nonneg _)).1
  rw [sq_abs, Real.sq_sqrt (trainableDistanceSq_nonneg center parameters)]
  unfold trainableDistanceSq
  have hBias :
      (parameters.hiddenBias i - center.hiddenBias i) ^ 2 ≤
        ∑ j, (parameters.hiddenBias j - center.hiddenBias j) ^ 2 :=
    Finset.single_le_sum
      (f := fun j ↦ (parameters.hiddenBias j - center.hiddenBias j) ^ 2)
      (fun j _ ↦ sq_nonneg _) (Finset.mem_univ i)
  have hOutputBias : 0 ≤ (parameters.outputBias - center.outputBias) ^ 2 := sq_nonneg _
  have hAmplitude : 0 ≤ ∑ k,
      (parameters.outputAmplitude k - center.outputAmplitude k) ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hWeight : 0 ≤ ∑ i, ∑ j,
      (parameters.hiddenWeight i j - center.hiddenWeight i j) ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  nlinarith

private theorem abs_hiddenWeight_sub_le_trainableEuclideanDistance
    {n r : ℕ} (center parameters : TrainableParameters n r) (i : Fin r) (j : Fin n) :
    |parameters.hiddenWeight i j - center.hiddenWeight i j| ≤
      trainableEuclideanDistance center parameters := by
  rw [trainableEuclideanDistance_eq_sqrt_trainableDistanceSq]
  apply (sq_le_sq₀ (abs_nonneg _) (Real.sqrt_nonneg _)).1
  rw [sq_abs, Real.sq_sqrt (trainableDistanceSq_nonneg center parameters)]
  unfold trainableDistanceSq
  have hWeight :
      (parameters.hiddenWeight i j - center.hiddenWeight i j) ^ 2 ≤
        ∑ i, ∑ j, (parameters.hiddenWeight i j - center.hiddenWeight i j) ^ 2 := by
    calc
      (parameters.hiddenWeight i j - center.hiddenWeight i j) ^ 2 ≤
          ∑ j, (parameters.hiddenWeight i j - center.hiddenWeight i j) ^ 2 :=
        Finset.single_le_sum
          (f := fun j ↦ (parameters.hiddenWeight i j - center.hiddenWeight i j) ^ 2)
          (fun j _ ↦ sq_nonneg _) (Finset.mem_univ j)
      _ ≤ ∑ i, ∑ j, (parameters.hiddenWeight i j - center.hiddenWeight i j) ^ 2 :=
        Finset.single_le_sum
          (f := fun i ↦ ∑ j, (parameters.hiddenWeight i j - center.hiddenWeight i j) ^ 2)
          (fun i _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
          (Finset.mem_univ i)
  have hOutputBias : 0 ≤ (parameters.outputBias - center.outputBias) ^ 2 := sq_nonneg _
  have hAmplitude : 0 ≤ ∑ k,
      (parameters.outputAmplitude k - center.outputAmplitude k) ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hBias : 0 ≤ ∑ i, (parameters.hiddenBias i - center.hiddenBias i) ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  nlinarith

private theorem abs_hiddenCoordinate_sub_le_trainableEuclideanDistance_mul_width_add_one
    {n r : ℕ} (fixed : FixedParameters n r) (center parameters : TrainableParameters n r)
    (i : Fin r) (x : ℝ) :
    |hiddenCoordinate fixed parameters i x - hiddenCoordinate fixed center i x| ≤
      ((n : ℝ) + 1) * trainableEuclideanDistance center parameters := by
  have hsub :
      hiddenCoordinate fixed parameters i x - hiddenCoordinate fixed center i x =
        (parameters.hiddenBias i - center.hiddenBias i) +
          ∑ j, (parameters.hiddenWeight i j - center.hiddenWeight i j) *
            innerFeature fixed j x := by
    unfold hiddenCoordinate
    calc
      parameters.hiddenBias i + ∑ j, parameters.hiddenWeight i j * innerFeature fixed j x -
          (center.hiddenBias i + ∑ j, center.hiddenWeight i j * innerFeature fixed j x) =
          (parameters.hiddenBias i - center.hiddenBias i) +
            (∑ j, parameters.hiddenWeight i j * innerFeature fixed j x -
              ∑ j, center.hiddenWeight i j * innerFeature fixed j x) := by ring
      _ = (parameters.hiddenBias i - center.hiddenBias i) +
            ∑ j, (parameters.hiddenWeight i j * innerFeature fixed j x -
              center.hiddenWeight i j * innerFeature fixed j x) := by
            rw [Finset.sum_sub_distrib]
      _ = _ := by
            apply congrArg ((parameters.hiddenBias i - center.hiddenBias i) + ·)
            apply Finset.sum_congr rfl
            intro j _
            ring
  have hdistance : 0 ≤ trainableEuclideanDistance center parameters := by
    unfold trainableEuclideanDistance
    exact dist_nonneg
  rw [hsub]
  calc
    |(parameters.hiddenBias i - center.hiddenBias i) +
        ∑ j, (parameters.hiddenWeight i j - center.hiddenWeight i j) *
          innerFeature fixed j x| ≤
        |parameters.hiddenBias i - center.hiddenBias i| +
          |∑ j, (parameters.hiddenWeight i j - center.hiddenWeight i j) *
            innerFeature fixed j x| := abs_add_le _ _
    _ ≤ trainableEuclideanDistance center parameters +
          ∑ j, |(parameters.hiddenWeight i j - center.hiddenWeight i j) *
            innerFeature fixed j x| := by
          gcongr
          exact abs_hiddenBias_sub_le_trainableEuclideanDistance center parameters i
          exact Finset.abs_sum_le_sum_abs _ Finset.univ
    _ = trainableEuclideanDistance center parameters +
          ∑ j, |parameters.hiddenWeight i j - center.hiddenWeight i j| *
            |innerFeature fixed j x| := by
          simp only [abs_mul]
    _ ≤ trainableEuclideanDistance center parameters +
          ∑ _j : Fin n, trainableEuclideanDistance center parameters * 1 := by
          apply add_le_add_right
          apply Finset.sum_le_sum
          intro j _
          exact mul_le_mul
            (abs_hiddenWeight_sub_le_trainableEuclideanDistance center parameters i j)
            (abs_innerFeature_le_one fixed j x) (abs_nonneg _) hdistance
    _ = ((n : ℝ) + 1) * trainableEuclideanDistance center parameters := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          ring

theorem norm_sub_outerFeatureL2_le_of_trainableEuclideanDistance_le
    {n r : ℕ} (fixed : FixedParameters n r) (center parameters : TrainableParameters n r)
    (k : Fin n) (radius : ℝ)
    (hball : trainableEuclideanDistance center parameters ≤ radius) :
    ‖outerFeatureL2 fixed center k - outerFeatureL2 fixed parameters k‖ ≤
      (∑ i, |fixed.outerWeight k i|) * ((n : ℝ) + 1) * radius := by
  have hdistance : 0 ≤ trainableEuclideanDistance center parameters := by
    unfold trainableEuclideanDistance
    exact dist_nonneg
  have hscale : 0 ≤ ((n : ℝ) + 1) * trainableEuclideanDistance center parameters :=
    mul_nonneg (by positivity) hdistance
  rw [norm_sub_rev]
  calc
    ‖outerFeatureL2 fixed parameters k - outerFeatureL2 fixed center k‖ ≤
        (∑ i, |fixed.outerWeight k i|) *
          (((n : ℝ) + 1) * trainableEuclideanDistance center parameters) :=
      norm_sub_outerFeatureL2_le_of_uniform_hiddenCoordinate_parameter_difference
        fixed center parameters k _ hscale
        (abs_hiddenCoordinate_sub_le_trainableEuclideanDistance_mul_width_add_one
          fixed center parameters)
    _ ≤ (∑ i, |fixed.outerWeight k i|) * ((n : ℝ) + 1) * radius := by
      calc
        (∑ i, |fixed.outerWeight k i|) *
            (((n : ℝ) + 1) * trainableEuclideanDistance center parameters) =
            ((∑ i, |fixed.outerWeight k i|) * ((n : ℝ) + 1)) *
              trainableEuclideanDistance center parameters := by ring
        _ ≤ ((∑ i, |fixed.outerWeight k i|) * ((n : ℝ) + 1)) * radius :=
          mul_le_mul_of_nonneg_left hball
            (mul_nonneg (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (by positivity))
        _ = (∑ i, |fixed.outerWeight k i|) * ((n : ℝ) + 1) * radius := by ring

end

end MMNNTrain
