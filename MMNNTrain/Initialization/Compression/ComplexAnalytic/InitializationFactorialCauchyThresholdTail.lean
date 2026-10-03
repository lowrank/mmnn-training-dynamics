import MMNNTrain.Initialization.Fields.Uniform.InitializationUniformFixedHiddenTaylorDerivativeAllOrderTail

/-!
A purely numerical factorial Cauchy threshold schedule for the hidden Taylor
Gaussian variance proxy.  This file establishes only all-natural-order
summability; it does not package the result over positive orders or specialize
an initialization event.
-/

namespace MMNNTrain

open Filter
open scoped ENNReal

noncomputable section

/-- The factorial Cauchy schedule with subunit geometric parameter `1 / 2`. -/
def factorialCauchyThreshold (m : ℕ) : ℝ :=
  (m.factorial : ℝ) * (1 / 2 : ℝ) ^ m

/-- The variance-normalized square of the factorial Cauchy threshold. -/
theorem factorialCauchyThreshold_gaussian_exponent (m : ℕ) :
    factorialCauchyThreshold m ^ 2 /
        (2 * ((4 : ℝ) ^ m / 3)) =
      (3 / 2 : ℝ) * ((m.factorial : ℝ) ^ 2 / (16 : ℝ) ^ m) := by
  unfold factorialCauchyThreshold
  rw [mul_pow]
  have hhalf : ((1 / 2 : ℝ) ^ m) ^ 2 = (1 / 4 : ℝ) ^ m := by
    calc
      ((1 / 2 : ℝ) ^ m) ^ 2 = (1 / 2 : ℝ) ^ (m * 2) := by
        rw [pow_mul]
      _ = (1 / 2 : ℝ) ^ (2 * m) := by rw [Nat.mul_comm]
      _ = ((1 / 2 : ℝ) ^ 2) ^ m := by rw [pow_mul]
      _ = (1 / 4 : ℝ) ^ m := by norm_num
  rw [hhalf]
  have hquarter : (1 / 4 : ℝ) ^ m = 1 / (4 : ℝ) ^ m := by
    rw [div_pow, one_pow]
  rw [hquarter]
  rw [show (16 : ℝ) ^ m = (4 : ℝ) ^ m * (4 : ℝ) ^ m by
    rw [← mul_pow]
    norm_num]
  field_simp

/-- Factorial growth eventually makes the normalized exponent at least the
linear exponent `m`. -/
theorem factorialCauchyThreshold_exponent_eventually_ge :
    ∀ᶠ m : ℕ in atTop,
      (m : ℝ) ≤ factorialCauchyThreshold m ^ 2 /
        (2 * ((4 : ℝ) ^ m / 3)) := by
  filter_upwards [Nat.eventually_pow_lt_factorial_sub 16 0] with m hm
  rw [Nat.sub_zero] at hm
  rw [factorialCauchyThreshold_gaussian_exponent]
  have hpow : (16 : ℝ) ^ m ≤ (m.factorial : ℝ) := by
    exact_mod_cast (Nat.le_of_lt hm)
  have hfacnonneg : 0 ≤ (m.factorial : ℝ) := by positivity
  have hpowpos : 0 < (16 : ℝ) ^ m := by positivity
  have hfacdiv : (m.factorial : ℝ) ≤
      (m.factorial : ℝ) ^ 2 / (16 : ℝ) ^ m := by
    rw [le_div_iff₀ hpowpos]
    nlinarith
  have hself : (m : ℝ) ≤ (m.factorial : ℝ) := by
    exact_mod_cast Nat.self_le_factorial m
  nlinarith

/-- The ENNReal Gaussian-tail summand for the factorial Cauchy schedule. -/
def factorialCauchyThresholdTail (m : ℕ) : ℝ≥0∞ :=
  ENNReal.ofReal
    (2 * Real.exp
      (-factorialCauchyThreshold m ^ 2 /
        (2 * ((4 : ℝ) ^ m / 3))))

/-- Eventually, the factorial Cauchy Gaussian tail is bounded by the standard
exponentially summable tail. -/
theorem factorialCauchyThresholdTail_eventually_le_exp_neg :
    ∀ᶠ m : ℕ in atTop,
      factorialCauchyThresholdTail m ≤
        ENNReal.ofReal (2 * Real.exp (-(m : ℝ))) := by
  filter_upwards [factorialCauchyThreshold_exponent_eventually_ge] with m hm
  apply ENNReal.ofReal_le_ofReal
  apply mul_le_mul_of_nonneg_left
  · exact Real.exp_le_exp.mpr (by simpa only [neg_div] using neg_le_neg hm)
  · norm_num

/-- The same tail summand as a finite nonnegative real, convenient for the
standard `Summable` API. -/
def factorialCauchyThresholdTailNNReal (m : ℕ) : NNReal :=
  Real.toNNReal
    (2 * Real.exp
      (-factorialCauchyThreshold m ^ 2 /
        (2 * ((4 : ℝ) ^ m / 3))))

/-- The factorial Cauchy Gaussian tails are summable over all natural orders. -/
theorem summable_factorialCauchyThresholdTailNNReal :
    Summable factorialCauchyThresholdTailNNReal := by
  apply NNReal.summable_coe.mp
  refine Summable.of_norm_bounded_eventually
    (Real.summable_exp_neg_nat.mul_left 2) ?_
  rw [Nat.cofinite_eq_atTop]
  filter_upwards [factorialCauchyThreshold_exponent_eventually_ge] with m hm
  have hpos : 0 ≤ 2 * Real.exp
      (-factorialCauchyThreshold m ^ 2 /
        (2 * ((4 : ℝ) ^ m / 3))) := by positivity
  rw [NNReal.norm_eq]
  change (Real.toNNReal
    (2 * Real.exp
      (-factorialCauchyThreshold m ^ 2 /
        (2 * ((4 : ℝ) ^ m / 3))) : ℝ)) ≤
      2 * Real.exp (-(m : ℝ))
  rw [Real.coe_toNNReal _ hpos]
  exact mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (by simpa only [neg_div] using neg_le_neg hm)) (by norm_num)

end

end MMNNTrain
