import MMNNTrain.Initialization.Compression.ComplexAnalytic.InitializationFactorialCauchyPositiveTail

/-!
A dimension-free elementary lower bound for the normalized factorial Cauchy
exponent.  It is numerical and applies at every derivative order; it does not
form a probability event or choose a failure budget.
-/

namespace MMNNTrain

open scoped ENNReal

noncomputable section

/-- The elementary factorial estimate behind the uniform factorial-Cauchy
exponent bound. -/
theorem four_pow_le_sixteen_mul_factorial (m : ℕ) :
    4 ^ m ≤ 16 * m.factorial := by
  have hlarge : ∀ t : ℕ, 3 ≤ t → 4 ^ t ≤ 16 * t.factorial := by
    intro t ht
    induction t, ht using Nat.le_induction with
    | base => norm_num
    | succ t ht ih =>
      rw [Nat.factorial_succ, Nat.pow_succ]
      calc
        4 ^ t * 4 ≤ (16 * t.factorial) * 4 := Nat.mul_le_mul_right 4 ih
        _ = 16 * (4 * t.factorial) := by ring
        _ ≤ 16 * ((t + 1) * t.factorial) := by
          apply Nat.mul_le_mul_left
          apply Nat.mul_le_mul_right
          omega
        _ = 16 * ((t + 1) * t.factorial) := rfl
  by_cases hsmall : m ≤ 3
  · interval_cases m <;> norm_num
  · exact hlarge m (by omega)

/-- Every factorial-Cauchy threshold has normalized Gaussian exponent at
least `3 / 512`, independently of its derivative order. -/
theorem factorialCauchyThreshold_gaussian_exponent_ge_three_div_512 (m : ℕ) :
    (3 / 512 : ℝ) ≤ factorialCauchyThreshold m ^ 2 /
      (2 * ((4 : ℝ) ^ m / 3)) := by
  rw [factorialCauchyThreshold_gaussian_exponent]
  have hpowNat := four_pow_le_sixteen_mul_factorial m
  have hpow : (4 : ℝ) ^ m ≤ 16 * (m.factorial : ℝ) := by
    exact_mod_cast hpowNat
  have hpowPos : 0 < (4 : ℝ) ^ m := by positivity
  have hratio : 1 / 16 ≤ (m.factorial : ℝ) / (4 : ℝ) ^ m := by
    apply (div_le_div_iff₀ (by norm_num) hpowPos).mpr
    calc
      1 * (4 : ℝ) ^ m = (4 : ℝ) ^ m := by ring
      _ ≤ 16 * (m.factorial : ℝ) := hpow
      _ = (m.factorial : ℝ) * 16 := by ring
  have hratioNonneg : 0 ≤ (m.factorial : ℝ) / (4 : ℝ) ^ m := by
    positivity
  have hratioSq : (1 / 16 : ℝ) ^ 2 ≤
      ((m.factorial : ℝ) / (4 : ℝ) ^ m) ^ 2 :=
    (sq_le_sq₀ (by norm_num) hratioNonneg).mpr hratio
  calc
    (3 / 512 : ℝ) = (3 / 2 : ℝ) * (1 / 16 : ℝ) ^ 2 := by norm_num
    _ ≤ (3 / 2 : ℝ) * ((m.factorial : ℝ) / (4 : ℝ) ^ m) ^ 2 := by
      gcongr
    _ = (3 / 2 : ℝ) * ((m.factorial : ℝ) ^ 2 / (16 : ℝ) ^ m) := by
      have hpow16 : (16 : ℝ) ^ m = ((4 : ℝ) ^ m) ^ 2 := by
        calc
          (16 : ℝ) ^ m = ((4 : ℝ) ^ 2) ^ m := by norm_num
          _ = (4 : ℝ) ^ (2 * m) := by rw [pow_mul]
          _ = (4 : ℝ) ^ (m * 2) := by rw [Nat.mul_comm]
          _ = ((4 : ℝ) ^ m) ^ 2 := by rw [pow_mul]
      rw [hpow16]
      field_simp

end

end MMNNTrain
