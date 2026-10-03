import MMNNTrain.Model.Target.TrigonometricOrthogonality

/-!
Exact normalized cross-orthogonality for the finite real trigonometric modes
used by the target space.  These are finite-frequency identities only.
-/

namespace MMNNTrain

open MeasureTheory
open scoped Interval

noncomputable section

/-- Rewriting the normalized source integral as one half of the ordinary
oriented interval integral. -/
private theorem integral_normalizedIntervalMeasure_eq_half_intervalIntegral
    (f : ℝ → ℝ) :
    (∫ x, f x ∂normalizedIntervalMeasure) =
      (1 / 2 : ℝ) * ∫ x in (-1 : ℝ)..1, f x := by
  rw [normalizedIntervalMeasure, integral_smul_measure]
  norm_num [smul_eq_mul]
  rw [← Measure.restrict_congr_set (μ := volume) Ioc_ae_eq_Icc,
    ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)]

/-- A nonzero cosine mode whose endpoint sine vanishes has zero integral on
the symmetric source interval. -/
private theorem intervalIntegral_cos_mul_eq_zero (c : ℝ) (hc : c ≠ 0)
    (hsin : Real.sin c = 0) :
    (∫ x in (-1 : ℝ)..1, Real.cos (c * x)) = 0 := by
  calc
    (∫ x in (-1 : ℝ)..1, Real.cos (c * x)) =
        c⁻¹ • ∫ u in c * (-1 : ℝ)..c * 1, Real.cos u := by
      exact intervalIntegral.integral_comp_mul_left (a := (-1 : ℝ)) (b := 1)
        (c := c) (fun u : ℝ => Real.cos u) hc
    _ = 0 := by
      rw [integral_cos]
      simp only [smul_eq_mul]
      rw [show c * (-1 : ℝ) = -c by ring, show c * 1 = c by ring,
        Real.sin_neg, hsin]
      ring

/-- Every sine mode, including the zero mode, has zero integral on the
symmetric source interval. -/
private theorem intervalIntegral_sin_mul_eq_zero (c : ℝ) :
    (∫ x in (-1 : ℝ)..1, Real.sin (c * x)) = 0 := by
  rcases eq_or_ne c 0 with rfl | hc
  · simp
  calc
    (∫ x in (-1 : ℝ)..1, Real.sin (c * x)) =
        c⁻¹ • ∫ u in c * (-1 : ℝ)..c * 1, Real.sin u := by
      exact intervalIntegral.integral_comp_mul_left (a := (-1 : ℝ)) (b := 1)
        (c := c) (fun u : ℝ => Real.sin u) hc
    _ = 0 := by
      rw [integral_sin]
      simp only [smul_eq_mul]
      rw [show c * (-1 : ℝ) = -c by ring, show c * 1 = c by ring,
        Real.cos_neg]
      ring

/-- Distinct positive cosine modes are orthogonal for the normalized source
measure. -/
theorem normalized_integral_cos_pi_nat_mul_cos_pi_nat_eq_zero
    (m n : ℕ) (hm : 0 < m) (hn : 0 < n) (hmn : m ≠ n) :
    (∫ x, Real.cos (Real.pi * (m : ℝ) * x) *
      Real.cos (Real.pi * (n : ℝ) * x) ∂normalizedIntervalMeasure) = 0 := by
  let cDiff : ℝ := Real.pi * ((m : ℝ) - (n : ℝ))
  let cSum : ℝ := Real.pi * ((m : ℝ) + (n : ℝ))
  have hmnReal : (m : ℝ) ≠ (n : ℝ) := by exact_mod_cast hmn
  have hcDiff : cDiff ≠ 0 := by
    dsimp [cDiff]
    exact mul_ne_zero Real.pi_ne_zero (sub_ne_zero.mpr hmnReal)
  have hcSum : cSum ≠ 0 := by
    dsimp [cSum]
    exact ne_of_gt (mul_pos Real.pi_pos (by positivity))
  have hsinDiff : Real.sin cDiff = 0 := by
    dsimp [cDiff]
    rw [show Real.pi * ((m : ℝ) - (n : ℝ)) =
        (((m : ℤ) - (n : ℤ) : ℤ) : ℝ) * Real.pi by
          push_cast
          ring,
      Real.sin_int_mul_pi]
  have hsinSum : Real.sin cSum = 0 := by
    dsimp [cSum]
    rw [show Real.pi * ((m : ℝ) + (n : ℝ)) =
        (((m : ℤ) + (n : ℤ) : ℤ) : ℝ) * Real.pi by
          push_cast
          ring,
      Real.sin_int_mul_pi]
  have hproduct (x : ℝ) :
      Real.cos (Real.pi * (m : ℝ) * x) * Real.cos (Real.pi * (n : ℝ) * x) =
        (1 / 2 : ℝ) * (Real.cos (cDiff * x) + Real.cos (cSum * x)) := by
    calc
      _ = (1 / 2 : ℝ) * (2 * Real.cos (Real.pi * (m : ℝ) * x) *
          Real.cos (Real.pi * (n : ℝ) * x)) := by ring
      _ = (1 / 2 : ℝ) *
          (Real.cos (Real.pi * (m : ℝ) * x - Real.pi * (n : ℝ) * x) +
            Real.cos (Real.pi * (m : ℝ) * x + Real.pi * (n : ℝ) * x)) := by
          rw [Real.two_mul_cos_mul_cos]
      _ = _ := by
        congr 2 <;> dsimp [cDiff, cSum] <;> ring_nf
  have hDiffIntegrable : IntervalIntegrable (fun x : ℝ => Real.cos (cDiff * x))
      volume (-1) 1 := by
    exact (Real.continuous_cos.comp
      (continuous_const.mul continuous_id)).intervalIntegrable _ _
  have hSumIntegrable : IntervalIntegrable (fun x : ℝ => Real.cos (cSum * x))
      volume (-1) 1 := by
    exact (Real.continuous_cos.comp
      (continuous_const.mul continuous_id)).intervalIntegrable _ _
  rw [integral_normalizedIntervalMeasure_eq_half_intervalIntegral]
  calc
    (1 / 2 : ℝ) *
        (∫ x in (-1 : ℝ)..1, Real.cos (Real.pi * (m : ℝ) * x) *
          Real.cos (Real.pi * (n : ℝ) * x)) =
        (1 / 2 : ℝ) *
          (∫ x in (-1 : ℝ)..1, (1 / 2 : ℝ) *
            (Real.cos (cDiff * x) + Real.cos (cSum * x))) := by
      congr 1
      apply intervalIntegral.integral_congr
      intro x _
      exact hproduct x
    _ = 0 := by
      rw [intervalIntegral.integral_const_mul,
        intervalIntegral.integral_add hDiffIntegrable hSumIntegrable,
        intervalIntegral_cos_mul_eq_zero cDiff hcDiff hsinDiff,
        intervalIntegral_cos_mul_eq_zero cSum hcSum hsinSum]
      ring

/-- Distinct positive sine modes are orthogonal for the normalized source
measure. -/
theorem normalized_integral_sin_pi_nat_mul_sin_pi_nat_eq_zero
    (m n : ℕ) (hm : 0 < m) (hn : 0 < n) (hmn : m ≠ n) :
    (∫ x, Real.sin (Real.pi * (m : ℝ) * x) *
      Real.sin (Real.pi * (n : ℝ) * x) ∂normalizedIntervalMeasure) = 0 := by
  let cDiff : ℝ := Real.pi * ((m : ℝ) - (n : ℝ))
  let cSum : ℝ := Real.pi * ((m : ℝ) + (n : ℝ))
  have hmnReal : (m : ℝ) ≠ (n : ℝ) := by exact_mod_cast hmn
  have hcDiff : cDiff ≠ 0 := by
    dsimp [cDiff]
    exact mul_ne_zero Real.pi_ne_zero (sub_ne_zero.mpr hmnReal)
  have hcSum : cSum ≠ 0 := by
    dsimp [cSum]
    exact ne_of_gt (mul_pos Real.pi_pos (by positivity))
  have hsinDiff : Real.sin cDiff = 0 := by
    dsimp [cDiff]
    rw [show Real.pi * ((m : ℝ) - (n : ℝ)) =
        (((m : ℤ) - (n : ℤ) : ℤ) : ℝ) * Real.pi by
          push_cast
          ring,
      Real.sin_int_mul_pi]
  have hsinSum : Real.sin cSum = 0 := by
    dsimp [cSum]
    rw [show Real.pi * ((m : ℝ) + (n : ℝ)) =
        (((m : ℤ) + (n : ℤ) : ℤ) : ℝ) * Real.pi by
          push_cast
          ring,
      Real.sin_int_mul_pi]
  have hproduct (x : ℝ) :
      Real.sin (Real.pi * (m : ℝ) * x) * Real.sin (Real.pi * (n : ℝ) * x) =
        (1 / 2 : ℝ) * (Real.cos (cDiff * x) - Real.cos (cSum * x)) := by
    calc
      _ = (1 / 2 : ℝ) * (2 * Real.sin (Real.pi * (m : ℝ) * x) *
          Real.sin (Real.pi * (n : ℝ) * x)) := by ring
      _ = (1 / 2 : ℝ) *
          (Real.cos (Real.pi * (m : ℝ) * x - Real.pi * (n : ℝ) * x) -
            Real.cos (Real.pi * (m : ℝ) * x + Real.pi * (n : ℝ) * x)) := by
          rw [Real.two_mul_sin_mul_sin]
      _ = _ := by
        congr 2 <;> dsimp [cDiff, cSum] <;> ring_nf
  have hDiffIntegrable : IntervalIntegrable (fun x : ℝ => Real.cos (cDiff * x))
      volume (-1) 1 := by
    exact (Real.continuous_cos.comp
      (continuous_const.mul continuous_id)).intervalIntegrable _ _
  have hSumIntegrable : IntervalIntegrable (fun x : ℝ => Real.cos (cSum * x))
      volume (-1) 1 := by
    exact (Real.continuous_cos.comp
      (continuous_const.mul continuous_id)).intervalIntegrable _ _
  rw [integral_normalizedIntervalMeasure_eq_half_intervalIntegral]
  calc
    (1 / 2 : ℝ) *
        (∫ x in (-1 : ℝ)..1, Real.sin (Real.pi * (m : ℝ) * x) *
          Real.sin (Real.pi * (n : ℝ) * x)) =
        (1 / 2 : ℝ) *
          (∫ x in (-1 : ℝ)..1, (1 / 2 : ℝ) *
            (Real.cos (cDiff * x) - Real.cos (cSum * x))) := by
      congr 1
      apply intervalIntegral.integral_congr
      intro x _
      exact hproduct x
    _ = 0 := by
      rw [intervalIntegral.integral_const_mul,
        intervalIntegral.integral_sub hDiffIntegrable hSumIntegrable,
        intervalIntegral_cos_mul_eq_zero cDiff hcDiff hsinDiff,
        intervalIntegral_cos_mul_eq_zero cSum hcSum hsinSum]
      ring

/-- A sine mode is orthogonal to every cosine mode for the normalized source
measure, including coincident frequencies. -/
theorem normalized_integral_sin_pi_nat_mul_cos_pi_nat_eq_zero (m n : ℕ) :
    (∫ x, Real.sin (Real.pi * (m : ℝ) * x) *
      Real.cos (Real.pi * (n : ℝ) * x) ∂normalizedIntervalMeasure) = 0 := by
  let cDiff : ℝ := Real.pi * ((m : ℝ) - (n : ℝ))
  let cSum : ℝ := Real.pi * ((m : ℝ) + (n : ℝ))
  have hproduct (x : ℝ) :
      Real.sin (Real.pi * (m : ℝ) * x) * Real.cos (Real.pi * (n : ℝ) * x) =
        (1 / 2 : ℝ) * (Real.sin (cDiff * x) + Real.sin (cSum * x)) := by
    calc
      _ = (1 / 2 : ℝ) * (2 * Real.sin (Real.pi * (m : ℝ) * x) *
          Real.cos (Real.pi * (n : ℝ) * x)) := by ring
      _ = (1 / 2 : ℝ) *
          (Real.sin (Real.pi * (m : ℝ) * x - Real.pi * (n : ℝ) * x) +
            Real.sin (Real.pi * (m : ℝ) * x + Real.pi * (n : ℝ) * x)) := by
          rw [Real.two_mul_sin_mul_cos]
      _ = _ := by
        congr 2 <;> dsimp [cDiff, cSum] <;> ring_nf
  have hDiffIntegrable : IntervalIntegrable (fun x : ℝ => Real.sin (cDiff * x))
      volume (-1) 1 := by
    exact (Real.continuous_sin.comp
      (continuous_const.mul continuous_id)).intervalIntegrable _ _
  have hSumIntegrable : IntervalIntegrable (fun x : ℝ => Real.sin (cSum * x))
      volume (-1) 1 := by
    exact (Real.continuous_sin.comp
      (continuous_const.mul continuous_id)).intervalIntegrable _ _
  rw [integral_normalizedIntervalMeasure_eq_half_intervalIntegral]
  calc
    (1 / 2 : ℝ) *
        (∫ x in (-1 : ℝ)..1, Real.sin (Real.pi * (m : ℝ) * x) *
          Real.cos (Real.pi * (n : ℝ) * x)) =
        (1 / 2 : ℝ) *
          (∫ x in (-1 : ℝ)..1, (1 / 2 : ℝ) *
            (Real.sin (cDiff * x) + Real.sin (cSum * x))) := by
      congr 1
      apply intervalIntegral.integral_congr
      intro x _
      exact hproduct x
    _ = 0 := by
      rw [intervalIntegral.integral_const_mul,
        intervalIntegral.integral_add hDiffIntegrable hSumIntegrable,
        intervalIntegral_sin_mul_eq_zero cDiff,
        intervalIntegral_sin_mul_eq_zero cSum]
      ring

end

end MMNNTrain
