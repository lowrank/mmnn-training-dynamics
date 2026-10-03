import MMNNTrain.Initialization.Fields.Uniform.InitializationHiddenQuadraticLiteralDiagonalSecondMoment

/-!
The off-diagonal Frobenius energy of the literal five-score quadratic
coefficient matrices.  The available outer-weight envelope controls each
entry but permits dense matrices; consequently its normalized off-diagonal
energy is bounded at constant order, not at inverse-width order.
-/

namespace MMNNTrain

noncomputable section

/-- The normalized squared Frobenius mass of the off-diagonal part of a
quadratic coefficient matrix. -/
def sourceInitialHiddenQuadraticOffDiagonalFrobeniusEnergy
    {n : ℕ} (C : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  (n : ℝ)⁻¹ ^ 2 * ∑ k : Fin n, ∑ l : Fin n, if k = l then 0 else C k l ^ 2

/-- An entrywise envelope yields only a constant-order off-diagonal
Frobenius bound. -/
theorem sourceInitialHiddenQuadraticOffDiagonalFrobeniusEnergy_le
    {n : ℕ} (hn : n ≠ 0) (C : Matrix (Fin n) (Fin n) ℝ)
    {K : ℝ} (hK : 0 ≤ K) (hC : ∀ k l, |C k l| ≤ K) :
    sourceInitialHiddenQuadraticOffDiagonalFrobeniusEnergy C ≤ K ^ 2 := by
  have hnpos : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
  have hsum : (∑ k : Fin n, ∑ l : Fin n, if k = l then 0 else C k l ^ 2) ≤
      ∑ _k : Fin n, ∑ _l : Fin n, K ^ 2 := by
    apply Finset.sum_le_sum
    intro k _
    apply Finset.sum_le_sum
    intro l _
    split_ifs with hkl
    · exact sq_nonneg K
    · rw [← sq_abs (C k l)]
      exact (sq_le_sq₀ (abs_nonneg _) hK).mpr (hC k l)
  unfold sourceInitialHiddenQuadraticOffDiagonalFrobeniusEnergy
  calc
    (n : ℝ)⁻¹ ^ 2 *
        (∑ k : Fin n, ∑ l : Fin n, if k = l then 0 else C k l ^ 2) ≤
      (n : ℝ)⁻¹ ^ 2 * (∑ _k : Fin n, ∑ _l : Fin n, K ^ 2) :=
        mul_le_mul_of_nonneg_left hsum (sq_nonneg _)
    _ = K ^ 2 := by
      simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
      field_simp

/-- Applied to the literal point-kernel coefficients, the current
outer-weight envelope supplies a `4 W²` off-diagonal energy bound. -/
theorem sourceInitialHiddenKickQuadraticCoefficientMatrix_offDiagonalFrobeniusEnergy_le
    {n r : ℕ} (hn : n ≠ 0) (fixed : FixedParameters n r)
    (x : Fin 5 → ℝ) (a : Fin 5 → Fin r)
    (e : NonAmplitudeEnvironment n r) (j : Fin 5)
    {W : ℝ} (hW : 0 ≤ W)
    (houter : ∀ l i, |initialOuterWeightFromEnvironment e l i| ≤ W) :
    sourceInitialHiddenQuadraticOffDiagonalFrobeniusEnergy
      (sourceInitialHiddenKickQuadraticCoefficientMatrix
        (fun j ↦ innerKernel fixed (x j)) a e j) ≤ 4 * W ^ 2 := by
  have hcoeff (k l : Fin n) :
      |sourceInitialHiddenKickQuadraticCoefficientMatrix
        (fun j ↦ innerKernel fixed (x j)) a e j k l| ≤ 2 * W := by
    change |initialHiddenKickScoreQuadraticCoefficient e
      (innerKernel fixed (x j)) (a j) k l| ≤ 2 * W
    exact (abs_initialHiddenKickScoreQuadraticCoefficient_innerKernel_le
      hn e fixed (x j) (a j) k l).trans
        (mul_le_mul_of_nonneg_left (houter l (a j)) (by norm_num))
  have hbound := sourceInitialHiddenQuadraticOffDiagonalFrobeniusEnergy_le
    hn (sourceInitialHiddenKickQuadraticCoefficientMatrix
      (fun j ↦ innerKernel fixed (x j)) a e j)
    (mul_nonneg (by norm_num) hW) hcoeff
  convert hbound using 1; ring

/-- A dense constant coefficient matrix saturates the constant-order
off-diagonal envelope up to the missing diagonal fraction `1/n`. -/
theorem sourceInitialHiddenQuadraticOffDiagonalFrobeniusEnergy_const
    {n : ℕ} (hn : n ≠ 0) (K : ℝ) :
    sourceInitialHiddenQuadraticOffDiagonalFrobeniusEnergy
      (fun _ _ : Fin n ↦ K) = (1 - (n : ℝ)⁻¹) * K ^ 2 := by
  have hnpos : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
  have hsum (k : Fin n) :
      (∑ l : Fin n, if k = l then (0 : ℝ) else K ^ 2) =
        ((n : ℝ) - 1) * K ^ 2 := by
    have hterm (l : Fin n) :
        (if k = l then (0 : ℝ) else K ^ 2) =
          K ^ 2 - if k = l then K ^ 2 else 0 := by
      split_ifs <;> ring
    simp_rw [hterm, Finset.sum_sub_distrib]
    simp
    ring
  unfold sourceInitialHiddenQuadraticOffDiagonalFrobeniusEnergy
  simp only [hsum, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
  field_simp

/-- The entrywise envelope cannot imply an additional inverse-width gain:
for every width at least two, the unit dense matrix retains at least half
its normalized off-diagonal Frobenius energy. -/
theorem sourceInitialHiddenQuadraticOffDiagonalFrobeniusEnergy_const_one_ge_half
    {n : ℕ} (hn : 2 ≤ n) :
    (1 / 2 : ℝ) ≤
      sourceInitialHiddenQuadraticOffDiagonalFrobeniusEnergy
        (fun _ _ : Fin n ↦ (1 : ℝ)) := by
  have hn0 : n ≠ 0 := by omega
  rw [sourceInitialHiddenQuadraticOffDiagonalFrobeniusEnergy_const hn0]
  have hnreal : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hnpos : (0 : ℝ) < n := by linarith
  have hinv : (n : ℝ)⁻¹ ≤ 1 / 2 := by
    calc
      (n : ℝ)⁻¹ ≤ (2 : ℝ)⁻¹ := (inv_le_inv₀ hnpos (by norm_num)).mpr hnreal
      _ = 1 / 2 := by norm_num
  norm_num at hinv ⊢
  linarith

end

end MMNNTrain
