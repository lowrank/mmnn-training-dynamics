import MMNNTrain.Model.Operators.OuterFeatureLipschitz

/-!
Deterministic source-chord control for the full MMNN output.  The estimate
uses the fixed/training block split of the concrete architecture and has no
probabilistic hypothesis.
-/

namespace MMNNTrain

noncomputable section

/-- Under unit-bounded fixed inner frequencies, the MMNN output chord is
controlled by the finite absolute output-amplitude, outer-weight, and hidden
weight sums. -/
theorem abs_network_sub_le_weighted_outer_hidden_sum_of_abs_innerFrequency_le_one
    {n r : ℕ} (fixed : FixedParameters n r) (trainable : TrainableParameters n r)
    (x y : ℝ) (hfrequency : ∀ j, |fixed.innerFrequency j| ≤ 1) :
    |network fixed trainable x - network fixed trainable y| ≤
      |x - y| * ∑ k, |trainable.outputAmplitude k| *
        (∑ i, |fixed.outerWeight k i| * ∑ j, |trainable.hiddenWeight i j|) := by
  have hsub :
      network fixed trainable x - network fixed trainable y =
        ∑ k, trainable.outputAmplitude k *
          (outerFeature fixed trainable k x - outerFeature fixed trainable k y) := by
    calc
      network fixed trainable x - network fixed trainable y =
          (∑ k, trainable.outputAmplitude k * outerFeature fixed trainable k x) -
            ∑ k, trainable.outputAmplitude k * outerFeature fixed trainable k y := by
              simp only [network, add_sub_add_left_eq_sub]
      _ = ∑ k, (trainable.outputAmplitude k * outerFeature fixed trainable k x -
          trainable.outputAmplitude k * outerFeature fixed trainable k y) :=
        by rw [Finset.sum_sub_distrib]
      _ = ∑ k, trainable.outputAmplitude k *
          (outerFeature fixed trainable k x - outerFeature fixed trainable k y) := by
        apply Finset.sum_congr rfl
        intro k _
        ring
  calc
    |network fixed trainable x - network fixed trainable y| =
        |∑ k, trainable.outputAmplitude k *
          (outerFeature fixed trainable k x - outerFeature fixed trainable k y)| := by
      rw [hsub]
    _ ≤ ∑ k, |trainable.outputAmplitude k *
          (outerFeature fixed trainable k x - outerFeature fixed trainable k y)| :=
      Finset.abs_sum_le_sum_abs _ Finset.univ
    _ = ∑ k, |trainable.outputAmplitude k| *
          |outerFeature fixed trainable k x - outerFeature fixed trainable k y| := by
      simp only [abs_mul]
    _ ≤ ∑ k, |trainable.outputAmplitude k| *
          (|x - y| * ∑ i, |fixed.outerWeight k i| *
            ∑ j, |trainable.hiddenWeight i j|) := by
      apply Finset.sum_le_sum
      intro k _
      exact mul_le_mul_of_nonneg_left
        (abs_outerFeature_sub_le_weighted_hidden_sum_of_abs_innerFrequency_le_one
          fixed trainable k x y hfrequency)
        (abs_nonneg _)
    _ = |x - y| * ∑ k, |trainable.outputAmplitude k| *
        (∑ i, |fixed.outerWeight k i| * ∑ j, |trainable.hiddenWeight i j|) := by
      calc
        (∑ k, |trainable.outputAmplitude k| *
          (|x - y| * ∑ i, |fixed.outerWeight k i| *
            ∑ j, |trainable.hiddenWeight i j|)) =
            ∑ k, |x - y| * (|trainable.outputAmplitude k| *
              (∑ i, |fixed.outerWeight k i| *
                ∑ j, |trainable.hiddenWeight i j|)) := by
              apply Finset.sum_congr rfl
              intro k _
              ring
        _ = |x - y| * ∑ k, |trainable.outputAmplitude k| *
          (∑ i, |fixed.outerWeight k i| * ∑ j, |trainable.hiddenWeight i j|) := by
            rw [Finset.mul_sum]

end

end MMNNTrain
