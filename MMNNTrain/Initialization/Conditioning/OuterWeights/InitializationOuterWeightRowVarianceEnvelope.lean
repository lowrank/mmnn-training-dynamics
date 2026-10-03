import MMNNTrain.Model.Initialization.InitializationRowVariance

/-!
Deterministic l-infinity control of the Gaussian variance proxy of one
outer-weight row.  This is scalar finite-dimensional bookkeeping only.
-/

namespace MMNNTrain

open scoped NNReal

noncomputable section

/-- Real-coordinate expansion of the exact outer-row linear variance proxy. -/
theorem coe_outerWeightLinearVarianceProxy (r : ℕ) (a : Fin r → ℝ) :
    (outerWeightLinearVarianceProxy r a : ℝ) =
      (outerWeightVariance r : ℝ) * ∑ i, a i ^ 2 := by
  unfold outerWeightLinearVarianceProxy
  have coe_mk (u : ℝ) (hu : 0 ≤ u) : ((NNReal.mk u hu : ℝ≥0) : ℝ) = u := rfl
  simp only [NNReal.coe_sum, NNReal.coe_mul]
  simp_rw [coe_mk]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  ring

/-- If every coefficient of an outer-weight row is bounded by `H` in absolute
value, its exact Gaussian variance proxy is at most `H² / 3`. -/
theorem outerWeightLinearVarianceProxy_le_sq_div_three
    (r : ℕ) (a : Fin r → ℝ) (hr : r ≠ 0) {H : ℝ}
    (ha : ∀ i, |a i| ≤ H) :
    (outerWeightLinearVarianceProxy r a : ℝ) ≤ H ^ 2 / 3 := by
  have hrReal : 0 < (r : ℝ) := by
    exact_mod_cast Nat.pos_of_ne_zero hr
  let i0 : Fin r := ⟨0, Nat.pos_of_ne_zero hr⟩
  have hH : 0 ≤ H := (abs_nonneg (a i0)).trans (ha i0)
  have hsum : (∑ i, a i ^ 2) ≤ (r : ℝ) * H ^ 2 := by
    calc
      (∑ i, a i ^ 2) ≤ ∑ _i : Fin r, H ^ 2 := by
        apply Finset.sum_le_sum
        intro i _
        rw [← sq_abs]
        exact (sq_le_sq₀ (abs_nonneg _) hH).2 (ha i)
      _ = (r : ℝ) * H ^ 2 := by simp
  rw [coe_outerWeightLinearVarianceProxy, outerWeightVariance_coe]
  calc
    1 / (3 * (r : ℝ)) * ∑ i, a i ^ 2 ≤
        1 / (3 * (r : ℝ)) * ((r : ℝ) * H ^ 2) := by
      gcongr
    _ = H ^ 2 / 3 := by field_simp

end

end MMNNTrain
