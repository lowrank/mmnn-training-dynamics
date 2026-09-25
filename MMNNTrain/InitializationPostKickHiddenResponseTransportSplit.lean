import MMNNTrain.TangentAlgebra
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Exact hidden-response transport split

The change in the concrete hidden tangent coefficient is separated into
output-amplitude motion and motion of the outer phases with the center
amplitudes held fixed.  The latter is the matrix-field term in the
manuscript's response-transport argument; its sharp integrated estimate is
not asserted here.
-/

namespace MMNNTrain

noncomputable section

/-- The concrete hidden response obeys the amplitude/phase transport split
pointwise, with no linearization remainder. -/
theorem abs_sub_hiddenTangentCoefficient_le_amplitude_add_phase
    {n r : ℕ} (fixed : FixedParameters n r)
    (center parameters : TrainableParameters n r) (i : Fin r) (x : ℝ) :
    |hiddenTangentCoefficient fixed parameters i x -
        hiddenTangentCoefficient fixed center i x| ≤
      (∑ k, |parameters.outputAmplitude k - center.outputAmplitude k| *
        |fixed.outerWeight k i|) +
      ∑ k, |center.outputAmplitude k| * |fixed.outerWeight k i| *
        |outerPhase fixed parameters k x - outerPhase fixed center k x| := by
  have hsplit :
      hiddenTangentCoefficient fixed parameters i x -
          hiddenTangentCoefficient fixed center i x =
        (∑ k, (parameters.outputAmplitude k - center.outputAmplitude k) *
          Real.cos (outerPhase fixed parameters k x) * fixed.outerWeight k i) +
        ∑ k, center.outputAmplitude k *
          (Real.cos (outerPhase fixed parameters k x) -
            Real.cos (outerPhase fixed center k x)) * fixed.outerWeight k i := by
    unfold hiddenTangentCoefficient
    rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro k _
    ring
  rw [hsplit]
  calc
    |(∑ k, (parameters.outputAmplitude k - center.outputAmplitude k) *
          Real.cos (outerPhase fixed parameters k x) * fixed.outerWeight k i) +
        ∑ k, center.outputAmplitude k *
          (Real.cos (outerPhase fixed parameters k x) -
            Real.cos (outerPhase fixed center k x)) * fixed.outerWeight k i| ≤
        |∑ k, (parameters.outputAmplitude k - center.outputAmplitude k) *
          Real.cos (outerPhase fixed parameters k x) * fixed.outerWeight k i| +
        |∑ k, center.outputAmplitude k *
          (Real.cos (outerPhase fixed parameters k x) -
            Real.cos (outerPhase fixed center k x)) * fixed.outerWeight k i| :=
      abs_add_le _ _
    _ ≤ (∑ k, |parameters.outputAmplitude k - center.outputAmplitude k| *
          |fixed.outerWeight k i|) +
        ∑ k, |center.outputAmplitude k| * |fixed.outerWeight k i| *
          |outerPhase fixed parameters k x - outerPhase fixed center k x| := by
      gcongr
      · calc
          |∑ k, (parameters.outputAmplitude k - center.outputAmplitude k) *
              Real.cos (outerPhase fixed parameters k x) * fixed.outerWeight k i| ≤
              ∑ k, |(parameters.outputAmplitude k - center.outputAmplitude k) *
                Real.cos (outerPhase fixed parameters k x) * fixed.outerWeight k i| :=
            Finset.abs_sum_le_sum_abs _ _
          _ ≤ _ := by
            apply Finset.sum_le_sum
            intro k _
            simp only [abs_mul]
            calc
              |parameters.outputAmplitude k - center.outputAmplitude k| *
                  |Real.cos (outerPhase fixed parameters k x)| *
                    |fixed.outerWeight k i| ≤
                  |parameters.outputAmplitude k - center.outputAmplitude k| * 1 *
                    |fixed.outerWeight k i| := by
                  gcongr
                  exact Real.abs_cos_le_one _
              _ = _ := by ring
      · calc
          |∑ k, center.outputAmplitude k *
              (Real.cos (outerPhase fixed parameters k x) -
                Real.cos (outerPhase fixed center k x)) * fixed.outerWeight k i| ≤
              ∑ k, |center.outputAmplitude k *
                (Real.cos (outerPhase fixed parameters k x) -
                  Real.cos (outerPhase fixed center k x)) * fixed.outerWeight k i| :=
            Finset.abs_sum_le_sum_abs _ _
          _ ≤ _ := by
            apply Finset.sum_le_sum
            intro k _
            simp only [abs_mul]
            calc
              |center.outputAmplitude k| *
                  |Real.cos (outerPhase fixed parameters k x) -
                    Real.cos (outerPhase fixed center k x)| *
                    |fixed.outerWeight k i| ≤
                  |center.outputAmplitude k| *
                    |outerPhase fixed parameters k x - outerPhase fixed center k x| *
                    |fixed.outerWeight k i| :=
                mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_left (Real.abs_cos_sub_cos_le _ _)
                    (abs_nonneg _)) (abs_nonneg _)
              _ = _ := by ring

#print axioms abs_sub_hiddenTangentCoefficient_le_amplitude_add_phase

end

end MMNNTrain
