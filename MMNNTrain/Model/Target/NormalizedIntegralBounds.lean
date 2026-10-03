import MMNNTrain.Model.Analysis.CompactDomination

/-!
Small reusable bounds for integrals against the normalized source measure.
They keep later finite first-kick estimates from repeating its unit-mass
calculation.
-/

namespace MMNNTrain

open MeasureTheory

noncomputable section

/-- A uniform pointwise absolute bound controls the corresponding normalized
source integral by the same scalar. -/
theorem abs_integral_normalizedIntervalMeasure_le_of_abs_le
    {f : ℝ → ℝ} {C : ℝ} (hbound : ∀ x, |f x| ≤ C) :
    |∫ x, f x ∂normalizedIntervalMeasure| ≤ C := by
  calc
    |∫ x, f x ∂normalizedIntervalMeasure| =
        ‖∫ x, f x ∂normalizedIntervalMeasure‖ := (Real.norm_eq_abs _).symm
    _ ≤
        ∫ _x, C ∂normalizedIntervalMeasure := by
      apply norm_integral_le_of_norm_le (integrable_const_normalizedIntervalMeasure C)
      exact Filter.Eventually.of_forall fun x => by
        simpa only [Real.norm_eq_abs] using hbound x
    _ = C := by
      rw [integral_const]
      rw [show normalizedIntervalMeasure.real Set.univ = 1 by
        rw [Measure.real, normalizedIntervalMeasure_univ]
        norm_num]
      ring

/-- The same normalized integral bound only needs the pointwise estimate on
an almost-everywhere set. -/
theorem abs_integral_normalizedIntervalMeasure_le_of_ae_abs_le
    {f : ℝ → ℝ} {C : ℝ} (hbound : ∀ᵐ x ∂normalizedIntervalMeasure, |f x| ≤ C) :
    |∫ x, f x ∂normalizedIntervalMeasure| ≤ C := by
  calc
    |∫ x, f x ∂normalizedIntervalMeasure| =
        ‖∫ x, f x ∂normalizedIntervalMeasure‖ := (Real.norm_eq_abs _).symm
    _ ≤
        ∫ _x, C ∂normalizedIntervalMeasure := by
      apply norm_integral_le_of_norm_le (integrable_const_normalizedIntervalMeasure C)
      filter_upwards [hbound] with x hx
      simpa only [Real.norm_eq_abs] using hx
    _ = C := by
      rw [integral_const]
      rw [show normalizedIntervalMeasure.real Set.univ = 1 by
        rw [Measure.real, normalizedIntervalMeasure_univ]
        norm_num]
      ring

end

end MMNNTrain
