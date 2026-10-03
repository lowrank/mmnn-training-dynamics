import MMNNTrain.Scaffold.Probability.Gaussian.GaussianIsotropicRankLowerTail
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Calibrated half-rank Gaussian lower tail

At variance `v` in at least half of `r` independent directions, a squared
norm below `3 r v / 100` has probability at most `exp (-r/32)`.
-/

namespace MMNNTrain

open MeasureTheory ProbabilityTheory

noncomputable section

/-- The manuscript-scale chi-square lower tail from a half-rank isotropic
Gaussian covariance certificate. -/
theorem measureReal_halfRankIsotropicGaussian_sq_sum_le
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {r d : ℕ} (X : Fin d → Ω → ℝ) (v : NNReal) (hv : 0 < v)
    (hGaussian : HasGaussianLaw (fun ω ↦ fun i ↦ X i ω) P)
    (hmean : ∀ i, P[X i] = 0)
    (hcov : ∀ i j : Fin d,
      cov[X i, X j; P] = if i = j then (v : ℝ) else 0)
    (hrank : r ≤ 2 * d) :
    P.real {ω | ∑ i, (X i ω) ^ 2 ≤ 3 * (r : ℝ) * (v : ℝ) / 100} ≤
      Real.exp (-(r : ℝ) / 32) := by
  have hvReal : 0 < (v : ℝ) := by exact_mod_cast hv
  have hchernoff := measureReal_isotropicGaussian_sq_sum_le_chernoff
    X v hGaussian hmean hcov
      (c := (v : ℝ)⁻¹) (threshold := 3 * (r : ℝ) * (v : ℝ) / 100)
      (inv_nonneg.mpr hvReal.le)
  have hfactor : (v : ℝ)⁻¹ * (3 * (r : ℝ) * (v : ℝ) / 100) / 2 =
      3 * (r : ℝ) / 200 := by
    field_simp
    ring
  have hbase : (Real.sqrt (1 + (v : ℝ)⁻¹ * (v : ℝ)))⁻¹ =
      (Real.sqrt (2 : ℝ))⁻¹ := by
    rw [inv_mul_cancel₀ hvReal.ne', one_add_one_eq_two]
  have hlog : (1 / 2 : ℝ) ≤ Real.log 2 := by
    have h := Real.log_two_gt_d9
    linarith
  have hqpos : 0 < (Real.sqrt (2 : ℝ))⁻¹ := by positivity
  have hpow : ((Real.sqrt (2 : ℝ))⁻¹) ^ d ≤
      Real.exp (-(d : ℝ) / 4) := by
    have hqlog : Real.log ((Real.sqrt (2 : ℝ))⁻¹) ≤ -(1 / 4 : ℝ) := by
      rw [Real.log_inv, Real.log_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
      linarith
    calc
      ((Real.sqrt (2 : ℝ))⁻¹) ^ d =
          Real.exp ((d : ℝ) * Real.log ((Real.sqrt (2 : ℝ))⁻¹)) := by
            rw [Real.exp_nat_mul, Real.exp_log hqpos]
      _ ≤ Real.exp (-(d : ℝ) / 4) := Real.exp_le_exp.mpr (by
            have hd : 0 ≤ (d : ℝ) := Nat.cast_nonneg d
            nlinarith)
  have hrankReal : (r : ℝ) ≤ 2 * (d : ℝ) := by exact_mod_cast hrank
  have hexponent : 3 * (r : ℝ) / 200 - (d : ℝ) / 4 ≤
      -(r : ℝ) / 32 := by linarith
  calc
    P.real {ω | ∑ i, (X i ω) ^ 2 ≤ 3 * (r : ℝ) * (v : ℝ) / 100} ≤
        Real.exp (3 * (r : ℝ) / 200) * ((Real.sqrt (2 : ℝ))⁻¹) ^ d := by
      simpa only [hfactor, hbase] using hchernoff
    _ ≤ Real.exp (3 * (r : ℝ) / 200) * Real.exp (-(d : ℝ) / 4) :=
      mul_le_mul_of_nonneg_left hpow (Real.exp_pos _).le
    _ = Real.exp (3 * (r : ℝ) / 200 - (d : ℝ) / 4) := by
      rw [← Real.exp_add]
      ring
    _ ≤ Real.exp (-(r : ℝ) / 32) := Real.exp_le_exp.mpr hexponent

#print axioms measureReal_halfRankIsotropicGaussian_sq_sum_le

end

end MMNNTrain
