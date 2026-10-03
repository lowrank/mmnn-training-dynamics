import MMNNTrain.Initialization.Compression.ComplexAnalytic.InitializationFactorialCauchyThresholdTail

/-!
Pointwise comparison for the actual factorial Cauchy Gaussian tail.  The
comparison is conditional on a stated lower bound for the normalized
threshold exponent, so it does not hide a threshold schedule or an
all-orders asymptotic claim.
-/

namespace MMNNTrain

open scoped ENNReal

noncomputable section

/-- Any explicit lower bound `s` for the exact normalized factorial Cauchy
threshold exponent gives the corresponding exponential upper bound for the
actual ENNReal tail summand. -/
theorem factorialCauchyThresholdTail_le_exp_neg_of_le_exponent
    (m : ℕ) {s : ℝ}
    (hs : s ≤ (3 / 2 : ℝ) * ((m.factorial : ℝ) ^ 2 / (16 : ℝ) ^ m)) :
    factorialCauchyThresholdTail m ≤ ENNReal.ofReal (2 * Real.exp (-s)) := by
  unfold factorialCauchyThresholdTail
  rw [show -factorialCauchyThreshold m ^ 2 /
      (2 * ((4 : ℝ) ^ m / 3)) =
      -(factorialCauchyThreshold m ^ 2 /
        (2 * ((4 : ℝ) ^ m / 3))) by ring]
  rw [factorialCauchyThreshold_gaussian_exponent]
  apply ENNReal.ofReal_le_ofReal
  apply mul_le_mul_of_nonneg_left
  · apply Real.exp_le_exp.mpr
    exact neg_le_neg hs
  · norm_num

end

end MMNNTrain
