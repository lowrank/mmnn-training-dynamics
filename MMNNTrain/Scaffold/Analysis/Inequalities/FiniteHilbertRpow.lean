import Mathlib.Analysis.MeanInequalities

/-!
# Finite Hilbert sums and real power moments

Role: reusable analysis/inequalities scaffold, not a standalone paper lemma.
Manuscript support: `MMNN_GD.tex`, `lem: exact kick upper`, moment aggregation.
Main entry: `sqrt_sum_sq_rpow_le_card_mul_sum_rpow`.

This module records the finite-dimensional comparison used to aggregate
coordinatewise moment bounds into a Hilbert-sum moment bound.
-/

namespace MMNNTrain

noncomputable section

/-- For nonnegative coordinates and `p ≥ 2`, the `p`th power of the Euclidean
norm is bounded by the cardinality factor times the sum of the coordinatewise
`p`th powers. This is the finite power-mean inequality applied to the squared
coordinates, followed by the square-root/power identity. -/
theorem sqrt_sum_sq_rpow_le_card_mul_sum_rpow
    {α : Type*} [Fintype α] (a : α → ℝ) {p : ℝ} (hp : 2 ≤ p)
    (ha : ∀ i, 0 ≤ a i) :
    (Real.sqrt (∑ i, (a i) ^ 2)) ^ p ≤
      (Fintype.card α : ℝ) ^ (p / 2 - 1) * ∑ i, (a i) ^ p := by
  classical
  have hp' : 1 ≤ p / 2 := by linarith
  have hsum_nonneg : 0 ≤ ∑ i, (a i) ^ 2 :=
    Finset.sum_nonneg fun i _ ↦ sq_nonneg (a i)
  have hmean :
      (∑ i, (a i) ^ 2) ^ (p / 2) ≤
        (Fintype.card α : ℝ) ^ (p / 2 - 1) *
          ∑ i, ((a i) ^ 2) ^ (p / 2) := by
    simpa only [Finset.card_univ] using
      (Real.rpow_sum_le_const_mul_sum_rpow_of_nonneg
        (s := Finset.univ) (f := fun i ↦ (a i) ^ 2) (p := p / 2) hp'
        (fun i _ ↦ sq_nonneg (a i)))
  have hterm (i : α) : ((a i) ^ 2) ^ (p / 2) = (a i) ^ p := by
    rw [Real.rpow_div_two_eq_sqrt p (sq_nonneg (a i)), Real.sqrt_sq (ha i)]
  calc
    (Real.sqrt (∑ i, (a i) ^ 2)) ^ p = (∑ i, (a i) ^ 2) ^ (p / 2) :=
      (Real.rpow_div_two_eq_sqrt p hsum_nonneg).symm
    _ ≤ (Fintype.card α : ℝ) ^ (p / 2 - 1) *
        ∑ i, ((a i) ^ 2) ^ (p / 2) := hmean
    _ = (Fintype.card α : ℝ) ^ (p / 2 - 1) * ∑ i, (a i) ^ p := by
      congr 1
      exact Finset.sum_congr rfl fun i _ ↦ hterm i

/-- The `Fin r × Fin 11` specialization used for the ten-derivative Hilbert
row. -/
theorem sqrt_finProduct_sum_sq_rpow_le
    {r : ℕ} (a : Fin r × Fin 11 → ℝ) {p : ℝ} (hp : 2 ≤ p)
    (ha : ∀ i, 0 ≤ a i) :
    (Real.sqrt (∑ i, (a i) ^ 2)) ^ p ≤
      (11 * r : ℝ) ^ (p / 2 - 1) * ∑ i, (a i) ^ p := by
  have h := sqrt_sum_sq_rpow_le_card_mul_sum_rpow a hp ha
  have hcard : (Fintype.card (Fin r × Fin 11) : ℝ) = (11 * r : ℝ) := by
    simp only [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul]
    ring
  simpa only [hcard] using h

end

end MMNNTrain
