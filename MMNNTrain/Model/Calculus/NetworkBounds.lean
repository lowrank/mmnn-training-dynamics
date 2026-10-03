import MMNNTrain.Model.Operators.InnerKernel

/-!
Elementary deterministic finite-width envelopes for the MMNN architecture.
They use only the pointwise bound `|sin| ≤ 1` and finite-sum triangle
inequalities; no property of the initialization law is involved.
-/

namespace MMNNTrain

noncomputable section

/-- Every moving outer sine feature is bounded in absolute value by one. -/
theorem abs_outerFeature_le_one {n r : ℕ} (fixed : FixedParameters n r)
    (trainable : TrainableParameters n r) (k : Fin n) (x : ℝ) :
    |outerFeature fixed trainable k x| ≤ 1 := by
  unfold outerFeature
  exact Real.abs_sin_le_one _

/-- A hidden coordinate is bounded by its bias and the `ℓ¹` size of its
incoming trainable weights. -/
theorem abs_hiddenCoordinate_le_bias_add_weightSum {n r : ℕ}
    (fixed : FixedParameters n r) (trainable : TrainableParameters n r)
    (i : Fin r) (x : ℝ) :
    |hiddenCoordinate fixed trainable i x| ≤
      |trainable.hiddenBias i| + ∑ j, |trainable.hiddenWeight i j| := by
  calc
    |hiddenCoordinate fixed trainable i x| =
        |trainable.hiddenBias i +
          ∑ j, trainable.hiddenWeight i j * innerFeature fixed j x| := rfl
    _ ≤ |trainable.hiddenBias i| +
        |∑ j, trainable.hiddenWeight i j * innerFeature fixed j x| :=
      abs_add_le _ _
    _ ≤ |trainable.hiddenBias i| +
        ∑ j, |trainable.hiddenWeight i j * innerFeature fixed j x| := by
      exact add_le_add (le_refl _) (Finset.abs_sum_le_sum_abs
        (fun j : Fin n => trainable.hiddenWeight i j * innerFeature fixed j x) Finset.univ)
    _ ≤ |trainable.hiddenBias i| + ∑ j, |trainable.hiddenWeight i j| := by
      apply add_le_add (le_refl _)
      apply Finset.sum_le_sum
      intro j hj
      rw [abs_mul]
      calc
        |trainable.hiddenWeight i j| * |innerFeature fixed j x| ≤
            |trainable.hiddenWeight i j| * 1 :=
          mul_le_mul_of_nonneg_left (abs_innerFeature_le_one fixed j x)
            (abs_nonneg _)
        _ = |trainable.hiddenWeight i j| := by ring

/-- The network output is bounded by its output bias and the `ℓ¹` size of
its trainable output-amplitude block. -/
theorem abs_network_le_outputBias_add_amplitudeSum {n r : ℕ}
    (fixed : FixedParameters n r) (trainable : TrainableParameters n r)
    (x : ℝ) :
    |network fixed trainable x| ≤
      |trainable.outputBias| + ∑ k, |trainable.outputAmplitude k| := by
  calc
    |network fixed trainable x| =
        |trainable.outputBias +
          ∑ k, trainable.outputAmplitude k * outerFeature fixed trainable k x| := rfl
    _ ≤ |trainable.outputBias| +
        |∑ k, trainable.outputAmplitude k * outerFeature fixed trainable k x| :=
      abs_add_le _ _
    _ ≤ |trainable.outputBias| +
        ∑ k, |trainable.outputAmplitude k * outerFeature fixed trainable k x| := by
      exact add_le_add (le_refl _) (Finset.abs_sum_le_sum_abs
        (fun k : Fin n => trainable.outputAmplitude k * outerFeature fixed trainable k x) Finset.univ)
    _ ≤ |trainable.outputBias| + ∑ k, |trainable.outputAmplitude k| := by
      apply add_le_add (le_refl _)
      apply Finset.sum_le_sum
      intro k hk
      rw [abs_mul]
      calc
        |trainable.outputAmplitude k| * |outerFeature fixed trainable k x| ≤
            |trainable.outputAmplitude k| * 1 :=
          mul_le_mul_of_nonneg_left (abs_outerFeature_le_one fixed trainable k x)
            (abs_nonneg _)
        _ = |trainable.outputAmplitude k| := by ring

end

end MMNNTrain
