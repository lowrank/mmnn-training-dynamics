import MMNNTrain.Initialization
import MMNNTrain.PhaseAveraging

/-!
The deterministic full-period phase identities expressed under the actual
continuous marginal used by the MMNN initialization law.
-/

namespace MMNNTrain

open MeasureTheory
open scoped Interval

noncomputable section

/-- The concrete full-period phase law is a probability measure. -/
instance : IsProbabilityMeasure fullPeriodUniformMeasure :=
  IsProbabilityMeasure.mk fullPeriodUniformMeasure_univ

/-- Integrating against the concrete full-period marginal is normalized
Lebesgue integration over its defining interval. -/
theorem integral_fullPeriodUniformMeasure_eq_intervalIntegral (f : ℝ → ℝ) :
    (∫ φ, f φ ∂fullPeriodUniformMeasure) =
      (2 * Real.pi)⁻¹ * (∫ φ in -Real.pi..Real.pi, f φ) := by
  have hperiod_nonneg : 0 ≤ 2 * Real.pi := by positivity
  rw [fullPeriodUniformMeasure, integral_smul_measure]
  simp only [ENNReal.toReal_inv, ENNReal.toReal_ofReal hperiod_nonneg, smul_eq_mul]
  rw [MeasureTheory.integral_Icc_eq_integral_Ioc]
  rw [← intervalIntegral.integral_of_le (by linarith [Real.pi_pos])]

/-- The actual initialized outer-phase marginal has the exact sine-feature
correlation given by the cosine of the phase difference. -/
theorem integral_sin_add_mul_sin_add_fullPeriodUniformMeasure (a b : ℝ) :
    (∫ φ, Real.sin (a + φ) * Real.sin (b + φ) ∂fullPeriodUniformMeasure) =
      Real.cos (a - b) / 2 := by
  rw [integral_fullPeriodUniformMeasure_eq_intervalIntegral]
  exact normalized_integral_sin_add_mul_sin_add_neg_pi_pi a b

/-- Every single sine feature has mean zero under the concrete outer-phase
initialization marginal. -/
theorem integral_sin_add_fullPeriodUniformMeasure (a : ℝ) :
    (∫ φ, Real.sin (a + φ) ∂fullPeriodUniformMeasure) = 0 := by
  rw [integral_fullPeriodUniformMeasure_eq_intervalIntegral]
  have hraw : (∫ φ in -Real.pi..Real.pi, Real.sin (a + φ)) = 0 := by
    rw [intervalIntegral.integral_comp_add_left]
    rw [integral_sin]
    rw [show a + -Real.pi = a - Real.pi by ring,
      Real.cos_sub_pi, Real.cos_add_pi]
    ring
  rw [hraw]
  ring

end

end MMNNTrain
