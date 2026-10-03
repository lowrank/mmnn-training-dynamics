import MMNNTrain.Initialization.Compression.Legendre.InitializationShiftedLegendreHilbertCandidate

/-!
Elementary finite-direct-sum error assembly in the Hilbert field used by the
source compression.  This is deliberately an `l¹` upper bound, sufficient to
combine componentwise approximation estimates without introducing a new
coordinate norm calculation.
-/

namespace MMNNTrain

open MeasureTheory

noncomputable section

private theorem hilbertField_eq_sum_single {r : ℕ}
    (f : InitialAmplitudeL2HilbertField r) :
    f = ∑ q, shiftedLegendreHilbertSingleLinearMap q (f q) := by
  apply PiLp.ext
  intro q
  change f q = (PiLp.projₗ (𝕜 := ℝ)
    (β := fun _ : Option (Fin r) => Lp ℝ 2 normalizedIntervalMeasure) 2 q)
      (∑ q, shiftedLegendreHilbertSingleLinearMap q (f q))
  rw [map_sum, Finset.sum_eq_single q]
  · rw [shiftedLegendreHilbertSingleLinearMap_apply]
    change f q = PiLp.single
      (β := fun _ : Option (Fin r) => Lp ℝ 2 normalizedIntervalMeasure) 2 q (f q) q
    rw [PiLp.single_eq_same]
  · intro q' _ hq'
    rw [shiftedLegendreHilbertSingleLinearMap_apply]
    change PiLp.single
      (β := fun _ : Option (Fin r) => Lp ℝ 2 normalizedIntervalMeasure) 2 q' (f q') q = 0
    rw [PiLp.single_eq_of_ne 2 (Ne.symm hq')]
  · simp

/-- The error of a finite Hilbert field from an arbitrary componentwise
candidate is bounded by the sum of its component errors. -/
theorem norm_sub_sum_shiftedLegendreHilbertSingleLinearMap_le {r : ℕ}
    (f g : Option (Fin r) → Lp ℝ 2 normalizedIntervalMeasure) :
    ‖WithLp.toLp 2 f -
        ∑ q, shiftedLegendreHilbertSingleLinearMap q (g q)‖ ≤
      ∑ q, ‖f q - g q‖ := by
  have hsum :
      WithLp.toLp 2 f -
          ∑ q, shiftedLegendreHilbertSingleLinearMap q (g q) =
        ∑ q, shiftedLegendreHilbertSingleLinearMap q (f q - g q) := by
    rw [hilbertField_eq_sum_single (WithLp.toLp 2 f)]
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro q _
    change shiftedLegendreHilbertSingleLinearMap q (f q) -
      shiftedLegendreHilbertSingleLinearMap q (g q) =
        shiftedLegendreHilbertSingleLinearMap q (f q - g q)
    exact ((shiftedLegendreHilbertSingleLinearMap q).map_sub (f q) (g q)).symm
  rw [hsum]
  calc
    ‖∑ q, shiftedLegendreHilbertSingleLinearMap q (f q - g q)‖ ≤
        ∑ q, ‖shiftedLegendreHilbertSingleLinearMap q (f q - g q)‖ :=
      norm_sum_le _ _
    _ = ∑ q, ‖f q - g q‖ := by
      apply Finset.sum_congr rfl
      intro q _
      rw [shiftedLegendreHilbertSingleLinearMap_apply, PiLp.norm_single]

end

end MMNNTrain
