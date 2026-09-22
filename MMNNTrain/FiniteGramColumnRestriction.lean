import Mathlib.Analysis.Matrix.PosDef

/-! A finite Gram only increases when further columns are retained. -/

namespace MMNNTrain

noncomputable section

namespace Matrix

/-- Restriction of a matrix to columns indexed by a finite subset. -/
def columnRestrict {m n : Type*} (B : Matrix m n ℝ) (S : Finset n) : Matrix m S ℝ :=
  fun i k ↦ B i k

/-- The quadratic form of a real row Gram is the sum of squared column pairings. -/
theorem dotProduct_self_mul_transpose_eq_sum_sq
    {m n : Type*} [Fintype m] [Fintype n] (B : Matrix m n ℝ) (a : m → ℝ) :
    dotProduct a ((B * B.transpose).mulVec a) =
      ∑ k, (∑ i, B i k * a i) ^ 2 := by
  rw [← Matrix.mulVec_mulVec]
  calc
    dotProduct a (B.mulVec (B.transpose.mulVec a)) =
        dotProduct (B.transpose.mulVec a) (B.transpose.mulVec a) := by
          symm
          exact Matrix.dotProduct_transpose_mulVec B (B.transpose.mulVec a) a
    _ = ∑ k, (∑ i, B i k * a i) ^ 2 := by
      simp only [dotProduct, Matrix.mulVec, Matrix.transpose_apply]
      apply Finset.sum_congr rfl
      intro k _
      ring

/-- Restricting a real matrix to a finite subset of columns can only decrease its row Gram. -/
theorem dotProduct_columnRestriction_gram_le
    {m n : Type*} [Fintype m] [Fintype n] (B : Matrix m n ℝ) (S : Finset n)
    (a : m → ℝ) :
    dotProduct a (Matrix.mulVec (columnRestrict B S * (columnRestrict B S).transpose) a) ≤
      dotProduct a ((B * B.transpose).mulVec a) := by
  rw [dotProduct_self_mul_transpose_eq_sum_sq, dotProduct_self_mul_transpose_eq_sum_sq]
  simp only [columnRestrict]
  rw [← Finset.sum_subtype S (by simp) (fun k ↦ (∑ i, B i k * a i) ^ 2)]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ ↦ sq_nonneg _)

end Matrix

end

end MMNNTrain
