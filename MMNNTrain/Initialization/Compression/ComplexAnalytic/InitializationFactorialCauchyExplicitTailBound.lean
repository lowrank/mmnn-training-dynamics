import MMNNTrain.Initialization.Compression.ComplexAnalytic.InitializationFactorialCauchyTailExponentialComparison
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
An explicit numerical decay estimate for the fixed factorial-Cauchy threshold.
The resulting low-order constants are deliberately not presented as a useful
small failure budget: this schedule is unscaled in the number of rows.
-/

namespace MMNNTrain

open scoped ENNReal

noncomputable section

/-- The normalized factorial-Cauchy exponent dominates the linear function
`m - 8` at every order. -/
theorem factorialCauchyThreshold_gaussian_exponent_ge_order_sub_eight (m : ℕ) :
    (m : ℝ) - 8 ≤
      (3 / 2 : ℝ) * ((m.factorial : ℝ) ^ 2 / (16 : ℝ) ^ m) := by
  by_cases hm : m ≤ 8
  · have hmReal : (m : ℝ) ≤ 8 := by exact_mod_cast hm
    have hnonneg : 0 ≤ (3 / 2 : ℝ) * ((m.factorial : ℝ) ^ 2 / (16 : ℝ) ^ m) := by
      positivity
    linarith
  · have hlarge : ∀ t : ℕ, 9 ≤ t →
        (t : ℝ) - 8 ≤ (3 / 2 : ℝ) * ((t.factorial : ℝ) ^ 2 / (16 : ℝ) ^ t) := by
      intro t ht
      induction t, ht using Nat.le_induction with
      | base => norm_num [Nat.factorial]
      | succ t ht ih =>
        have hrec :
            (3 / 2 : ℝ) * (((t + 1).factorial : ℝ) ^ 2 / (16 : ℝ) ^ (t + 1)) =
              ((3 / 2 : ℝ) * ((t.factorial : ℝ) ^ 2 / (16 : ℝ) ^ t)) *
                (((t : ℝ) + 1) ^ 2 / 16) := by
          rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, pow_succ]
          ring
        rw [hrec]
        have htReal : 9 ≤ (t : ℝ) := by exact_mod_cast ht
        have hbase : 1 ≤ (t : ℝ) - 8 := by linarith
        have heone : 1 ≤ (3 / 2 : ℝ) * ((t.factorial : ℝ) ^ 2 / (16 : ℝ) ^ t) :=
          hbase.trans ih
        have hfactor : 2 ≤ ((t : ℝ) + 1) ^ 2 / 16 := by
          have hsq : 0 ≤ ((t : ℝ) + 1 - 10) ^ 2 := sq_nonneg _
          nlinarith
        have hproduct : 0 ≤
            ((3 / 2 : ℝ) * ((t.factorial : ℝ) ^ 2 / (16 : ℝ) ^ t) - 1) *
              (((t : ℝ) + 1) ^ 2 / 16 - 1) := by
          exact mul_nonneg (by linarith) (by linarith)
        norm_num only [Nat.cast_add, Nat.cast_one]
        nlinarith
    exact hlarge m (by omega)

/-- From order nine onward, the fixed factorial-Cauchy Gaussian summands have
an explicit geometric majorant. -/
theorem factorialCauchyThresholdTail_nat_add_nine_le_geometric (k : ℕ) :
    factorialCauchyThresholdTail (k + 9) ≤
      (2 : ℝ≥0∞) * (2⁻¹ : ℝ≥0∞) ^ (k + 1) := by
  have hexponent : (k : ℝ) + 1 ≤
      (3 / 2 : ℝ) * (((k + 9).factorial : ℝ) ^ 2 / (16 : ℝ) ^ (k + 9)) := by
    have hbound := factorialCauchyThreshold_gaussian_exponent_ge_order_sub_eight (k + 9)
    norm_num only [Nat.cast_add, Nat.cast_ofNat] at hbound ⊢
    linarith
  have htail := factorialCauchyThresholdTail_le_exp_neg_of_le_exponent (k + 9) hexponent
  have hpow : Real.exp (-((k : ℝ) + 1)) ≤ (1 / 2 : ℝ) ^ (k + 1) := by
    rw [show -((k : ℝ) + 1) = ((k + 1 : ℕ) : ℝ) * (-1) by
      norm_num only [Nat.cast_add, Nat.cast_one]
      ring,
      Real.exp_nat_mul]
    exact pow_le_pow_left₀ (Real.exp_nonneg _) Real.exp_neg_one_lt_half.le _
  calc
    factorialCauchyThresholdTail (k + 9) ≤
        ENNReal.ofReal (2 * Real.exp (-((k : ℝ) + 1))) := htail
    _ ≤ ENNReal.ofReal (2 * (1 / 2 : ℝ) ^ (k + 1)) :=
      ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hpow (by norm_num))
    _ = (2 : ℝ≥0∞) * (2⁻¹ : ℝ≥0∞) ^ (k + 1) := by
      have hhalf : ENNReal.ofReal (1 / 2 : ℝ) = (2⁻¹ : ℝ≥0∞) := by
        rw [ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 2)]
        norm_num
      rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_pow (by norm_num), hhalf]
      norm_num

/-- The infinite numerical tail beginning at order nine has total mass at
most two.  This is a tail estimate only; the first eight orders still require
a separate calibration to yield a small total failure probability. -/
theorem tsum_factorialCauchyThresholdTail_nat_add_nine_le_two :
    (∑' k : ℕ, factorialCauchyThresholdTail (k + 9)) ≤ 2 := by
  calc
    (∑' k : ℕ, factorialCauchyThresholdTail (k + 9)) ≤
        ∑' k : ℕ, (2 : ℝ≥0∞) * (2⁻¹ : ℝ≥0∞) ^ (k + 1) :=
      ENNReal.tsum_le_tsum factorialCauchyThresholdTail_nat_add_nine_le_geometric
    _ = 2 := by
      rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric_add_one]
      have hinv : (2⁻¹ : ℝ≥0∞) * 2 = 1 :=
        ENNReal.inv_mul_cancel (by norm_num) (by norm_num)
      simp only [ENNReal.one_sub_inv_two, inv_inv, hinv, mul_one]

end

end MMNNTrain
