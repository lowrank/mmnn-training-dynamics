import MMNNTrain.Model.Target.TrigonometricMeanZero
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc

/-!
Exact cosine transforms of the normalized source interval.

These identities are the one-dimensional analytic input for the closed form of the
uniform sine-feature covariance.
-/

namespace MMNNTrain

open MeasureTheory
open scoped Interval

noncomputable section

private instance : IsFiniteMeasure normalizedIntervalMeasure := ⟨by
  rw [normalizedIntervalMeasure_univ]
  norm_num⟩

/-- Integration against the normalized source measure is one half of integration on
`[-1, 1]`. -/
theorem integral_normalizedIntervalMeasure_eq_half_intervalIntegral (f : ℝ → ℝ) :
    (∫ x, f x ∂normalizedIntervalMeasure) =
      (1 / 2 : ℝ) * ∫ x in (-1 : ℝ)..1, f x := by
  rw [normalizedIntervalMeasure, integral_smul_measure]
  norm_num [smul_eq_mul]
  rw [← Measure.restrict_congr_set (μ := volume) Ioc_ae_eq_Icc,
    ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)]

/-- The normalized Fourier cosine transform of `[-1, 1]` is `sinc`. -/
theorem integral_cos_mul_normalizedIntervalMeasure (t : ℝ) :
    (∫ w, Real.cos (w * t) ∂normalizedIntervalMeasure) = Real.sinc t := by
  rw [integral_normalizedIntervalMeasure_eq_half_intervalIntegral]
  by_cases ht : t = 0
  · subst t
    norm_num [intervalIntegral.integral_const]
  · calc
      (1 / 2 : ℝ) * ∫ w in (-1 : ℝ)..1, Real.cos (w * t) =
          (1 / 2 : ℝ) * (t⁻¹ • ∫ u in t * (-1 : ℝ)..t * 1, Real.cos u) := by
            congr 1
            simpa only [mul_comm] using
              (intervalIntegral.integral_comp_mul_left
                (a := (-1 : ℝ)) (b := 1) (c := t) (fun u : ℝ ↦ Real.cos u) ht)
      _ = Real.sin t / t := by
        rw [integral_cos]
        simp only [smul_eq_mul]
        rw [show t * (-1 : ℝ) = -t by ring, show t * 1 = t by ring, Real.sin_neg]
        field_simp
        ring
      _ = Real.sinc t := by rw [Real.sinc_of_ne_zero ht]

/-- The normalized Fourier sine transform of the symmetric source interval vanishes. -/
theorem integral_sin_mul_normalizedIntervalMeasure (t : ℝ) :
    (∫ w, Real.sin (w * t) ∂normalizedIntervalMeasure) = 0 := by
  rw [integral_normalizedIntervalMeasure_eq_half_intervalIntegral]
  by_cases ht : t = 0
  · subst t
    simp
  · calc
      (1 / 2 : ℝ) * ∫ w in (-1 : ℝ)..1, Real.sin (w * t) =
          (1 / 2 : ℝ) * (t⁻¹ • ∫ u in t * (-1 : ℝ)..t * 1, Real.sin u) := by
            congr 1
            simpa only [mul_comm] using
              (intervalIntegral.integral_comp_mul_left
                (a := (-1 : ℝ)) (b := 1) (c := t) (fun u : ℝ ↦ Real.sin u) ht)
      _ = 0 := by
        rw [integral_sin]
        simp [Real.cos_neg]

/-- A phase shift contributes the expected cosine factor to the normalized cosine transform. -/
theorem integral_cos_add_mul_normalizedIntervalMeasure (a t : ℝ) :
    (∫ w, Real.cos (a + w * t) ∂normalizedIntervalMeasure) =
      Real.cos a * Real.sinc t := by
  have hcos : Integrable (fun w : ℝ ↦ Real.cos (w * t)) normalizedIntervalMeasure := by
    apply Integrable.of_bound (by fun_prop : Measurable (fun w : ℝ ↦ Real.cos (w * t))).aestronglyMeasurable 1
    filter_upwards with w
    simpa only [Real.norm_eq_abs] using Real.abs_cos_le_one (w * t)
  have hsin : Integrable (fun w : ℝ ↦ Real.sin (w * t)) normalizedIntervalMeasure := by
    apply Integrable.of_bound (by fun_prop : Measurable (fun w : ℝ ↦ Real.sin (w * t))).aestronglyMeasurable 1
    filter_upwards with w
    simpa only [Real.norm_eq_abs] using Real.abs_sin_le_one (w * t)
  calc
    (∫ w, Real.cos (a + w * t) ∂normalizedIntervalMeasure) =
        ∫ w, Real.cos a * Real.cos (w * t) - Real.sin a * Real.sin (w * t)
          ∂normalizedIntervalMeasure := by
            apply integral_congr_ae
            filter_upwards with w
            rw [Real.cos_add]
    _ = Real.cos a * (∫ w, Real.cos (w * t) ∂normalizedIntervalMeasure) -
          Real.sin a * (∫ w, Real.sin (w * t) ∂normalizedIntervalMeasure) := by
            rw [integral_sub (hcos.const_mul _) (hsin.const_mul _),
              integral_const_mul, integral_const_mul]
    _ = Real.cos a * Real.sinc t := by
      rw [integral_cos_mul_normalizedIntervalMeasure,
        integral_sin_mul_normalizedIntervalMeasure]
      ring

/-- Exact common-phase sine-product average for the uniform phase on `[-1, 1]`. -/
theorem integral_sin_add_mul_sin_add_normalizedIntervalMeasure (a b : ℝ) :
    (∫ w, Real.sin (a + w) * Real.sin (b + w) ∂normalizedIntervalMeasure) =
      Real.cos (a - b) / 2 - Real.cos (a + b) * Real.sin 2 / 4 := by
  have hfirst : Integrable (fun _w : ℝ ↦ Real.cos (a - b)) normalizedIntervalMeasure :=
    integrable_const _
  have hsecond : Integrable (fun w : ℝ ↦ Real.cos (a + b + w * 2))
      normalizedIntervalMeasure := by
    apply Integrable.of_bound
      (by fun_prop : Measurable (fun w : ℝ ↦ Real.cos (a + b + w * 2))).aestronglyMeasurable 1
    filter_upwards with w
    simpa only [Real.norm_eq_abs] using Real.abs_cos_le_one (a + b + w * 2)
  calc
    (∫ w, Real.sin (a + w) * Real.sin (b + w) ∂normalizedIntervalMeasure) =
        ∫ w, (Real.cos (a - b) - Real.cos (a + b + w * 2)) / 2
          ∂normalizedIntervalMeasure := by
            apply integral_congr_ae
            filter_upwards with w
            calc
              Real.sin (a + w) * Real.sin (b + w) =
                  (2 * Real.sin (a + w) * Real.sin (b + w)) / 2 := by ring
              _ = (Real.cos ((a + w) - (b + w)) -
                    Real.cos ((a + w) + (b + w))) / 2 := by
                      rw [Real.two_mul_sin_mul_sin]
              _ = (Real.cos (a - b) - Real.cos (a + b + w * 2)) / 2 := by ring_nf
    _ = ((∫ _w, Real.cos (a - b) ∂normalizedIntervalMeasure) -
          ∫ w, Real.cos (a + b + w * 2) ∂normalizedIntervalMeasure) / 2 := by
            rw [integral_div, integral_sub hfirst hsecond]
    _ = Real.cos (a - b) / 2 - Real.cos (a + b) * Real.sin 2 / 4 := by
      rw [integral_const, Measure.real, normalizedIntervalMeasure_univ,
        integral_cos_add_mul_normalizedIntervalMeasure, Real.sinc_of_ne_zero]
      · norm_num
        ring
      · norm_num

end

end MMNNTrain
