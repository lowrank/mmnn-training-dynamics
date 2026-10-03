import MMNNTrain.Initialization.Compression.Taylor.InitializationHiddenTaylorFixedOrderTail

/-!
Deterministic variance control for the positive-order source-rescaled hidden
Taylor coefficients.  This is only the finite coefficient estimate behind the
row-wise Gaussian tail; it has no all-orders or probability assertion.
-/

namespace MMNNTrain

open scoped BigOperators NNReal

noncomputable section

/-- Under the manuscript frequency support, every positive-order
source-rescaled inner Taylor coefficient has squared size at most `4^m`. -/
theorem sourceRescaledInnerTaylorLinearCoefficient_sq_le_four_pow
    {n r : ℕ} (fixed : FixedParameters n r) (m : ℕ)
    (hfrequency : ∀ j, |fixed.innerFrequency j| ≤ 1) (j : Fin n) :
    sourceRescaledInnerTaylorLinearCoefficient fixed m j ^ 2 ≤ (4 : ℝ) ^ m := by
  have htwo : |2 * fixed.innerFrequency j| ≤ (2 : ℝ) := by
    rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    nlinarith [hfrequency j, abs_nonneg (fixed.innerFrequency j)]
  have hcoefficient : |sourceRescaledInnerTaylorLinearCoefficient fixed m j| ≤
      (2 : ℝ) ^ m :=
    (abs_sourceRescaledInnerTaylorLinearCoefficient_le fixed m j).trans
      (pow_le_pow_left₀ (by positivity) htwo m)
  rw [← sq_abs]
  calc
    |sourceRescaledInnerTaylorLinearCoefficient fixed m j| ^ 2 ≤ ((2 : ℝ) ^ m) ^ 2 :=
      pow_le_pow_left₀ (abs_nonneg _) hcoefficient 2
    _ = (4 : ℝ) ^ m := by
      rw [← pow_mul]
      rw [Nat.mul_comm, pow_mul]
      norm_num

/-- At nonzero width, the exact sub-Gaussian variance proxy of every
source-rescaled hidden Taylor derivative is at most `4^m / 3`. -/
theorem sourceRescaledHiddenTaylorVarianceProxy_le_four_pow_div_three
    {n r : ℕ} (fixed : FixedParameters n r) (m : ℕ) (hn : n ≠ 0)
    (hfrequency : ∀ j, |fixed.innerFrequency j| ≤ 1) :
    (sourceRescaledHiddenTaylorVarianceProxy fixed m : ℝ) ≤ (4 : ℝ) ^ m / 3 := by
  rw [coe_sourceRescaledHiddenTaylorVarianceProxy, trainableVariance_coe]
  have hnReal : 0 < (n : ℝ) := by
    exact_mod_cast Nat.pos_of_ne_zero hn
  have hsum : ∑ j, sourceRescaledInnerTaylorLinearCoefficient fixed m j ^ 2 ≤
      (n : ℝ) * (4 : ℝ) ^ m := by
    calc
      ∑ j, sourceRescaledInnerTaylorLinearCoefficient fixed m j ^ 2 ≤
          ∑ _j : Fin n, (4 : ℝ) ^ m := by
        exact Finset.sum_le_sum fun j _ =>
          sourceRescaledInnerTaylorLinearCoefficient_sq_le_four_pow fixed m hfrequency j
      _ = (n : ℝ) * (4 : ℝ) ^ m := by simp
  calc
    1 / (3 * (n : ℝ)) * ∑ j,
        sourceRescaledInnerTaylorLinearCoefficient fixed m j ^ 2 ≤
        1 / (3 * (n : ℝ)) * ((n : ℝ) * (4 : ℝ) ^ m) :=
      mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = (4 : ℝ) ^ m / 3 := by
      field_simp

end

end MMNNTrain
