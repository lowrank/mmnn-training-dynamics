import MMNNTrain.Model.Calculus.PopulationLoss
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
Elementary normalized interval energies for the positive trigonometric modes
used by `RealTrigPolynomial`.  This file deliberately records only exact
finite-frequency identities, not a Fourier-basis theorem.
-/

namespace MMNNTrain

open MeasureTheory
open scoped Interval

noncomputable section

/-- Rewriting the normalized source integral as one half of its usual
oriented interval integral. -/
private theorem integral_normalizedIntervalMeasure_eq_half_intervalIntegral
    (f : ℝ → ℝ) :
    (∫ x, f x ∂normalizedIntervalMeasure) =
      (1 / 2 : ℝ) * ∫ x in (-1 : ℝ)..1, f x := by
  rw [normalizedIntervalMeasure, integral_smul_measure]
  norm_num [smul_eq_mul]
  rw [← Measure.restrict_congr_set (μ := volume) Ioc_ae_eq_Icc,
    ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)]

/-- The unnormalized interval energy of a positive cosine mode is one. -/
private theorem intervalIntegral_cos_pi_nat_sq (m : ℕ) (hm : 0 < m) :
    (∫ x in (-1 : ℝ)..1, Real.cos (Real.pi * (m : ℝ) * x) ^ 2) = 1 := by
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
    (∫ x in (-1 : ℝ)..1, Real.cos (Real.pi * (m : ℝ) * x) ^ 2) =
        ∫ x in (-1 : ℝ)..1, (fun u => Real.cos u ^ 2) (c * x) := rfl
    _ = c⁻¹ • ∫ u in c * (-1 : ℝ)..c * 1, Real.cos u ^ 2 :=
      by exact
        (intervalIntegral.integral_comp_mul_left (a := (-1 : ℝ)) (b := 1)
          (c := c) (fun u : ℝ => Real.cos u ^ 2) hc)
    _ = c⁻¹ * c := by
      rw [integral_cos_sq]
      simp only [smul_eq_mul]
      rw [show c * (-1 : ℝ) = -c by ring, show c * 1 = c by ring,
        Real.sin_neg, hsin_c]
      ring
    _ = 1 := inv_mul_cancel₀ hc

/-- The unnormalized interval energy of a positive sine mode is one. -/
private theorem intervalIntegral_sin_pi_nat_sq (m : ℕ) (hm : 0 < m) :
    (∫ x in (-1 : ℝ)..1, Real.sin (Real.pi * (m : ℝ) * x) ^ 2) = 1 := by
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
    (∫ x in (-1 : ℝ)..1, Real.sin (Real.pi * (m : ℝ) * x) ^ 2) =
        ∫ x in (-1 : ℝ)..1, (fun u => Real.sin u ^ 2) (c * x) := rfl
    _ = c⁻¹ • ∫ u in c * (-1 : ℝ)..c * 1, Real.sin u ^ 2 :=
      by exact
        (intervalIntegral.integral_comp_mul_left (a := (-1 : ℝ)) (b := 1)
          (c := c) (fun u : ℝ => Real.sin u ^ 2) hc)
    _ = c⁻¹ * c := by
      rw [integral_sin_sq]
      simp only [smul_eq_mul]
      rw [show c * (-1 : ℝ) = -c by ring, show c * 1 = c by ring,
        Real.sin_neg, hsin_c]
      ring
    _ = 1 := inv_mul_cancel₀ hc

/-- Every positive cosine mode used by the target space has normalized energy
one half on the source interval. -/
theorem normalized_integral_cos_pi_nat_sq (m : ℕ) (hm : 0 < m) :
    (∫ x, Real.cos (Real.pi * (m : ℝ) * x) ^ 2
      ∂normalizedIntervalMeasure) = 1 / 2 := by
  rw [integral_normalizedIntervalMeasure_eq_half_intervalIntegral,
    intervalIntegral_cos_pi_nat_sq m hm]
  ring

/-- Every positive sine mode used by the target space has normalized energy
one half on the source interval. -/
theorem normalized_integral_sin_pi_nat_sq (m : ℕ) (hm : 0 < m) :
    (∫ x, Real.sin (Real.pi * (m : ℝ) * x) ^ 2
      ∂normalizedIntervalMeasure) = 1 / 2 := by
  rw [integral_normalizedIntervalMeasure_eq_half_intervalIntegral,
    intervalIntegral_sin_pi_nat_sq m hm]
  ring

end

end MMNNTrain
