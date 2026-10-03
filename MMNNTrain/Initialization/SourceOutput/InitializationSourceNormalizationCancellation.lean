import MMNNTrain.Initialization.EntryEvent.InitializationFullEntryComplexTaylorH10FactorialRatio

/-!
Exact cancellation identities for the `n⁻¹ᐟ²` source normalization.
-/

namespace MMNNTrain

noncomputable section

/-- For a nonempty source block, its square-root cardinality cancels the
absolute value of the inverse square-root normalization. -/
theorem sourceNormalization_sqrt_mul_abs_inv_eq_one
    (n : ℕ) (hn : n ≠ 0) :
    Real.sqrt (n : ℝ) * |(Real.sqrt (n : ℝ))⁻¹| = 1 := by
  have hnpos : 0 < (n : ℝ) := by
    exact_mod_cast Nat.pos_of_ne_zero hn
  have hsqrt : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.2 hnpos
  rw [abs_of_pos (inv_pos.mpr hsqrt)]
  exact mul_inv_cancel₀ hsqrt.ne'

/-- Squaring the source normalization yields the equally useful exact scalar
identity `n * |n⁻¹ᐟ²|² = 1`. -/
theorem sourceNormalization_sq_eq_one
    (n : ℕ) (hn : n ≠ 0) :
    (n : ℝ) * |(Real.sqrt (n : ℝ))⁻¹| ^ 2 = 1 := by
  calc
    (n : ℝ) * |(Real.sqrt (n : ℝ))⁻¹| ^ 2 =
        Real.sqrt (n : ℝ) ^ 2 * |(Real.sqrt (n : ℝ))⁻¹| ^ 2 := by
          rw [Real.sq_sqrt (by positivity : 0 ≤ (n : ℝ))]
    _ = (Real.sqrt (n : ℝ) * |(Real.sqrt (n : ℝ))⁻¹|) ^ 2 := by ring
    _ = 1 := by rw [sourceNormalization_sqrt_mul_abs_inv_eq_one n hn]; norm_num

end

end MMNNTrain
