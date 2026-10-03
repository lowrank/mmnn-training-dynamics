import MMNNTrain.Model.Target.TrigonometricOrthogonality

/-!
Mean-zero identities for the positive sine and cosine target modes on the
normalized source interval.  Squared-mode energies remain in
`TrigonometricOrthogonality`.
-/

namespace MMNNTrain

open MeasureTheory
open scoped Interval

noncomputable section

private theorem integral_normalizedIntervalMeasure_eq_half_intervalIntegral'
    (f : ℝ → ℝ) :
    (∫ x, f x ∂normalizedIntervalMeasure) =
      (1 / 2 : ℝ) * ∫ x in (-1 : ℝ)..1, f x := by
  rw [normalizedIntervalMeasure, integral_smul_measure]
  norm_num [smul_eq_mul]
  rw [← Measure.restrict_congr_set (μ := volume) Ioc_ae_eq_Icc,
    ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)]

private theorem intervalIntegral_cos_pi_nat_eq_zero (m : ℕ) (hm : 0 < m) :
    (∫ x in (-1 : ℝ)..1, Real.cos (Real.pi * (m : ℝ) * x)) = 0 := by
  let c : ℝ := Real.pi * (m : ℝ)
  have hm_ne : (m : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.ne_of_gt hm)
  have hc : c ≠ 0 := by
    exact mul_ne_zero Real.pi_ne_zero hm_ne
  have hsin_c : Real.sin c = 0 := by
    dsimp [c]
    rw [mul_comm]
    exact Real.sin_nat_mul_pi m
  calc
    (∫ x in (-1 : ℝ)..1, Real.cos (Real.pi * (m : ℝ) * x)) =
        ∫ x in (-1 : ℝ)..1, (fun u => Real.cos u) (c * x) := rfl
    _ = c⁻¹ • ∫ u in c * (-1 : ℝ)..c * 1, Real.cos u := by
      exact intervalIntegral.integral_comp_mul_left
        (a := (-1 : ℝ)) (b := 1) (c := c) (fun u : ℝ => Real.cos u) hc
    _ = c⁻¹ * 0 := by
      rw [integral_cos]
      simp only [smul_eq_mul]
      rw [show c * (-1 : ℝ) = -c by ring, show c * 1 = c by ring,
        Real.sin_neg, hsin_c]
      ring
    _ = 0 := by ring

private theorem intervalIntegral_sin_pi_nat_eq_zero (m : ℕ) (hm : 0 < m) :
    (∫ x in (-1 : ℝ)..1, Real.sin (Real.pi * (m : ℝ) * x)) = 0 := by
  let c : ℝ := Real.pi * (m : ℝ)
  have hm_ne : (m : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.ne_of_gt hm)
  have hc : c ≠ 0 := by
    exact mul_ne_zero Real.pi_ne_zero hm_ne
  calc
    (∫ x in (-1 : ℝ)..1, Real.sin (Real.pi * (m : ℝ) * x)) =
        ∫ x in (-1 : ℝ)..1, (fun u => Real.sin u) (c * x) := rfl
    _ = c⁻¹ • ∫ u in c * (-1 : ℝ)..c * 1, Real.sin u := by
      exact intervalIntegral.integral_comp_mul_left
        (a := (-1 : ℝ)) (b := 1) (c := c) (fun u : ℝ => Real.sin u) hc
    _ = c⁻¹ * 0 := by
      rw [integral_sin]
      simp only [smul_eq_mul]
      rw [show c * (-1 : ℝ) = -c by ring, show c * 1 = c by ring,
        Real.cos_neg]
      ring
    _ = 0 := by ring

/-- Every positive cosine target mode has normalized mean zero. -/
theorem normalized_integral_cos_pi_nat_eq_zero (m : ℕ) (hm : 0 < m) :
    (∫ x, Real.cos (Real.pi * (m : ℝ) * x) ∂normalizedIntervalMeasure) = 0 := by
  rw [integral_normalizedIntervalMeasure_eq_half_intervalIntegral',
    intervalIntegral_cos_pi_nat_eq_zero m hm]
  ring

/-- Every positive sine target mode has normalized mean zero. -/
theorem normalized_integral_sin_pi_nat_eq_zero (m : ℕ) (hm : 0 < m) :
    (∫ x, Real.sin (Real.pi * (m : ℝ) * x) ∂normalizedIntervalMeasure) = 0 := by
  rw [integral_normalizedIntervalMeasure_eq_half_intervalIntegral',
    intervalIntegral_sin_pi_nat_eq_zero m hm]
  ring

/-- The normalized source measure integrates the constant function one to
one. -/
theorem normalized_integral_one :
    (∫ _x, (1 : ℝ) ∂normalizedIntervalMeasure) = 1 := by
  rw [integral_normalizedIntervalMeasure_eq_half_intervalIntegral']
  norm_num [intervalIntegral.integral_const]

end

end MMNNTrain
