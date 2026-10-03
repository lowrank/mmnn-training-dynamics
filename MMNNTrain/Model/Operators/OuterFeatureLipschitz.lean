import MMNNTrain.Model.Calculus.HiddenCurveLipschitz

/-!
Deterministic outer-feature chord bounds obtained by composing the outer sine
with the finite hidden curve.  No lower shell or random estimate is used.
-/

namespace MMNNTrain

noncomputable section

/-- The outer sine feature does not enlarge the chord of its affine phase. -/
theorem abs_outerFeature_sub_le_outerPhase_sub {n r : ℕ}
    (fixed : FixedParameters n r) (trainable : TrainableParameters n r)
    (k : Fin n) (x y : ℝ) :
    |outerFeature fixed trainable k x - outerFeature fixed trainable k y| ≤
      |outerPhase fixed trainable k x - outerPhase fixed trainable k y| := by
  unfold outerFeature
  exact Real.abs_sin_sub_sin_le _ _

/-- Under unit-bounded inner frequencies, an outer-feature chord is bounded
by the finite outer-weighted sum of hidden-row absolute weights. -/
theorem abs_outerFeature_sub_le_weighted_hidden_sum_of_abs_innerFrequency_le_one
    {n r : ℕ} (fixed : FixedParameters n r) (trainable : TrainableParameters n r)
    (k : Fin n) (x y : ℝ)
    (hfrequency : ∀ j, |fixed.innerFrequency j| ≤ 1) :
    |outerFeature fixed trainable k x - outerFeature fixed trainable k y| ≤
      |x - y| * ∑ i, |fixed.outerWeight k i| *
        ∑ j, |trainable.hiddenWeight i j| := by
  calc
    |outerFeature fixed trainable k x - outerFeature fixed trainable k y| ≤
        |outerPhase fixed trainable k x - outerPhase fixed trainable k y| :=
      abs_outerFeature_sub_le_outerPhase_sub fixed trainable k x y
    _ ≤ ∑ i, |fixed.outerWeight k i| *
        |hiddenCoordinate fixed trainable i x - hiddenCoordinate fixed trainable i y| :=
      abs_outerPhase_sub_le_sum_hiddenCoordinate_chords fixed trainable k x y
    _ ≤ ∑ i, |fixed.outerWeight k i| *
        (|x - y| * ∑ j, |trainable.hiddenWeight i j|) := by
      apply Finset.sum_le_sum
      intro i _
      exact mul_le_mul_of_nonneg_left
        (abs_hiddenCoordinate_sub_le_weighted_sum_of_abs_innerFrequency_le_one
          fixed trainable i x y hfrequency)
        (abs_nonneg _)
    _ = |x - y| * ∑ i, |fixed.outerWeight k i| *
        ∑ j, |trainable.hiddenWeight i j| := by
      calc
        (∑ i, |fixed.outerWeight k i| *
          (|x - y| * ∑ j, |trainable.hiddenWeight i j|)) =
            ∑ i, |x - y| * (|fixed.outerWeight k i| *
              ∑ j, |trainable.hiddenWeight i j|) := by
              apply Finset.sum_congr rfl
              intro i _
              ring
        _ = |x - y| * ∑ i, |fixed.outerWeight k i| *
          ∑ j, |trainable.hiddenWeight i j| := by
            rw [Finset.mul_sum]

end

end MMNNTrain
