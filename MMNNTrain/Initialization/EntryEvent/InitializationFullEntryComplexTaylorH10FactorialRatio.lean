import MMNNTrain.Initialization.EntryEvent.InitializationFullEntryComplexTaylorH10EnvelopeHSFactor

/-!
Finite-order factorial-ratio control for the explicit direct-Taylor `H^10`
residual envelopes.
-/

namespace MMNNTrain

noncomputable section

/-- The factorial ratio in a derivative residual is exactly a descending
factorial whenever the derivative order does not exceed the Taylor degree. -/
theorem factorial_ratio_eq_descFactorial
    (M m : ℕ) (hm : m ≤ M) :
    ((M + 1).factorial : ℝ) / (M - m).factorial =
      ((M + 1).descFactorial (m + 1) : ℝ) := by
  have hle : m + 1 ≤ M + 1 := Nat.add_le_add_right hm 1
  have hne : ((M - m).factorial : ℝ) ≠ 0 := by positivity
  apply (div_eq_iff hne).2
  norm_cast
  rw [Nat.mul_comm]
  simpa only [Nat.succ_sub_succ_eq_sub] using
    (Nat.factorial_mul_descFactorial hle).symm

/-- A descending factorial is bounded by the corresponding power. -/
theorem factorial_ratio_le_pow
    (M m : ℕ) (hm : m ≤ M) :
    ((M + 1).factorial : ℝ) / (M - m).factorial ≤
      ((M + 1 : ℝ) ^ (m + 1)) := by
  rw [factorial_ratio_eq_descFactorial M m hm]
  exact_mod_cast Nat.descFactorial_le_pow (M + 1) (m + 1)

/-- The eleven `H^10` derivative orders satisfy the preceding bound as soon
as `M ≥ 10`. -/
theorem factorial_ratio_le_pow_of_fin11
    (M : ℕ) (hM : 10 ≤ M) (m : Fin 11) :
    ((M + 1).factorial : ℝ) / (M - m.1).factorial ≤
      ((M + 1 : ℝ) ^ (m.1 + 1)) := by
  apply factorial_ratio_le_pow
  omega

end

end MMNNTrain
