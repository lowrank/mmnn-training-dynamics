import MMNNTrain.InitializationFullEntryDirectTaylorDegreeCertificate

/-!
Elementary degree algebra for the radius-two Cauchy factor.  It is kept
separate from the residual envelope, whose degree dependence remains a
distinct quantitative analytic obligation.
-/

namespace MMNNTrain

noncomputable section

/-- Increasing the Taylor degree weakly decreases the common radius-two
Cauchy factor. -/
theorem invTwo_pow_succ_antitone {M L : ℕ} (hML : M ≤ L) :
    ((2 : ℝ)⁻¹) ^ (L + 1) ≤ ((2 : ℝ)⁻¹) ^ (M + 1) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hML
  rw [show M + d + 1 = (M + 1) + d by omega, pow_add]
  have hfactor : ((2 : ℝ)⁻¹) ^ d ≤ 1 := by
    apply pow_le_one₀ <;> norm_num
  calc
    ((2 : ℝ)⁻¹) ^ (M + 1) * ((2 : ℝ)⁻¹) ^ d ≤
        ((2 : ℝ)⁻¹) ^ (M + 1) * 1 :=
      mul_le_mul_of_nonneg_left hfactor (by positivity)
    _ = ((2 : ℝ)⁻¹) ^ (M + 1) := mul_one _

/-- A degree certificate at `M` remains valid at a larger degree whenever a
separate residual bound is uniform in that degree. -/
theorem invTwo_pow_succ_mul_le_of_le
    {M L : ℕ} (hML : M ≤ L) {C ε : ℝ} (hC : 0 ≤ C)
    (hdegree : ((2 : ℝ)⁻¹) ^ (M + 1) * C ≤ ε) :
    ((2 : ℝ)⁻¹) ^ (L + 1) * C ≤ ε :=
  (mul_le_mul_of_nonneg_right (invTwo_pow_succ_antitone hML) hC).trans hdegree

end

end MMNNTrain
