import MMNNTrain.Model.Operators.InnerFeatureLipschitz

/-!
Finite-sum chord bounds for the learned hidden curve and the fixed outer
affine phase.  These are deterministic geometric estimates only.
-/

namespace MMNNTrain

noncomputable section

/-- A hidden-coordinate chord is bounded by the weighted sum of its inner
feature chords. -/
theorem abs_hiddenCoordinate_sub_le_sum_innerFeature_chords {n r : ℕ}
    (fixed : FixedParameters n r) (trainable : TrainableParameters n r)
    (i : Fin r) (x y : ℝ) :
    |hiddenCoordinate fixed trainable i x - hiddenCoordinate fixed trainable i y| ≤
      ∑ j, |trainable.hiddenWeight i j| *
        |innerFeature fixed j x - innerFeature fixed j y| := by
  have hsub :
      hiddenCoordinate fixed trainable i x - hiddenCoordinate fixed trainable i y =
        ∑ j, trainable.hiddenWeight i j *
          (innerFeature fixed j x - innerFeature fixed j y) := by
    calc
      hiddenCoordinate fixed trainable i x - hiddenCoordinate fixed trainable i y =
          (∑ j, trainable.hiddenWeight i j * innerFeature fixed j x) -
            ∑ j, trainable.hiddenWeight i j * innerFeature fixed j y := by
              simp only [hiddenCoordinate, add_sub_add_left_eq_sub]
      _ = ∑ j, (trainable.hiddenWeight i j * innerFeature fixed j x -
          trainable.hiddenWeight i j * innerFeature fixed j y) :=
        by rw [Finset.sum_sub_distrib]
      _ = ∑ j, trainable.hiddenWeight i j *
          (innerFeature fixed j x - innerFeature fixed j y) := by
        apply Finset.sum_congr rfl
        intro j _
        ring
  calc
    |hiddenCoordinate fixed trainable i x - hiddenCoordinate fixed trainable i y| =
        |∑ j, trainable.hiddenWeight i j *
          (innerFeature fixed j x - innerFeature fixed j y)| := by rw [hsub]
    _ ≤ ∑ j, |trainable.hiddenWeight i j *
          (innerFeature fixed j x - innerFeature fixed j y)| :=
      Finset.abs_sum_le_sum_abs _ Finset.univ
    _ = ∑ j, |trainable.hiddenWeight i j| *
          |innerFeature fixed j x - innerFeature fixed j y| := by
      simp only [abs_mul]

/-- With unit-bounded inner frequencies, each hidden coordinate has the
weighted `ℓ¹` chord bound induced by its trainable row. -/
theorem abs_hiddenCoordinate_sub_le_weighted_sum_of_abs_innerFrequency_le_one
    {n r : ℕ} (fixed : FixedParameters n r) (trainable : TrainableParameters n r)
    (i : Fin r) (x y : ℝ)
    (hfrequency : ∀ j, |fixed.innerFrequency j| ≤ 1) :
    |hiddenCoordinate fixed trainable i x - hiddenCoordinate fixed trainable i y| ≤
      |x - y| * ∑ j, |trainable.hiddenWeight i j| := by
  calc
    |hiddenCoordinate fixed trainable i x - hiddenCoordinate fixed trainable i y| ≤
        ∑ j, |trainable.hiddenWeight i j| *
          |innerFeature fixed j x - innerFeature fixed j y| :=
      abs_hiddenCoordinate_sub_le_sum_innerFeature_chords fixed trainable i x y
    _ ≤ ∑ j, |trainable.hiddenWeight i j| * |x - y| := by
      apply Finset.sum_le_sum
      intro j _
      exact mul_le_mul_of_nonneg_left
        (abs_innerFeature_sub_le_of_abs_innerFrequency_le_one fixed j x y
          (hfrequency j))
        (abs_nonneg _)
    _ = |x - y| * ∑ j, |trainable.hiddenWeight i j| := by
      rw [← Finset.sum_mul]
      ring

/-- The fixed outer affine map sends hidden-coordinate chords to the
corresponding outer-weighted finite sum. -/
theorem abs_outerPhase_sub_le_sum_hiddenCoordinate_chords {n r : ℕ}
    (fixed : FixedParameters n r) (trainable : TrainableParameters n r)
    (k : Fin n) (x y : ℝ) :
    |outerPhase fixed trainable k x - outerPhase fixed trainable k y| ≤
      ∑ i, |fixed.outerWeight k i| *
        |hiddenCoordinate fixed trainable i x - hiddenCoordinate fixed trainable i y| := by
  have hsub :
      outerPhase fixed trainable k x - outerPhase fixed trainable k y =
        ∑ i, fixed.outerWeight k i *
          (hiddenCoordinate fixed trainable i x - hiddenCoordinate fixed trainable i y) := by
    calc
      outerPhase fixed trainable k x - outerPhase fixed trainable k y =
          (∑ i, fixed.outerWeight k i * hiddenCoordinate fixed trainable i x) -
            ∑ i, fixed.outerWeight k i * hiddenCoordinate fixed trainable i y := by
              simp only [outerPhase, hiddenCurve, add_sub_add_left_eq_sub]
      _ = ∑ i, (fixed.outerWeight k i * hiddenCoordinate fixed trainable i x -
          fixed.outerWeight k i * hiddenCoordinate fixed trainable i y) :=
        by rw [Finset.sum_sub_distrib]
      _ = ∑ i, fixed.outerWeight k i *
          (hiddenCoordinate fixed trainable i x - hiddenCoordinate fixed trainable i y) := by
        apply Finset.sum_congr rfl
        intro i _
        ring
  calc
    |outerPhase fixed trainable k x - outerPhase fixed trainable k y| =
        |∑ i, fixed.outerWeight k i *
          (hiddenCoordinate fixed trainable i x - hiddenCoordinate fixed trainable i y)| := by
      rw [hsub]
    _ ≤ ∑ i, |fixed.outerWeight k i *
          (hiddenCoordinate fixed trainable i x - hiddenCoordinate fixed trainable i y)| :=
      Finset.abs_sum_le_sum_abs _ Finset.univ
    _ = ∑ i, |fixed.outerWeight k i| *
          |hiddenCoordinate fixed trainable i x - hiddenCoordinate fixed trainable i y| := by
      simp only [abs_mul]

end

end MMNNTrain
