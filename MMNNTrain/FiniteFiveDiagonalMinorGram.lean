import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Analysis.Matrix.Order

/-!
# A diagonal five-column minor certifies a positive row Gram

This finite-dimensional lemma lets a sparse-row witness prove strict Gram
positivity by five scalar nonvanishing conditions, without calculating the
full Gram determinant.
-/

namespace MMNNTrain

noncomputable section

/-- If five selected columns form a nonzero diagonal minor, the full
five-row real Gram has strictly positive determinant. -/
theorem det_pos_self_mul_transpose_of_diagonal_minor
    {n : ℕ} (M : Matrix (Fin 5) (Fin n) ℝ)
    (s : Fin 5 → Fin n) (d : Fin 5 → ℝ)
    (hdiag : ∀ i j, M i (s j) = if i = j then d i else 0)
    (hd : ∀ i, d i ≠ 0) :
    0 < (M * M.transpose).det := by
  have hsub : M.submatrix id s = Matrix.diagonal d := by
    ext i j
    simpa only [Matrix.submatrix_apply, id_eq, Matrix.diagonal_apply] using hdiag i j
  have hsubdet : (M.submatrix id s).det ≠ 0 := by
    rw [hsub, Matrix.det_diagonal]
    exact Finset.prod_ne_zero_iff.mpr (fun i _ ↦ hd i)
  have hrankLower : 5 ≤ M.rank := by
    calc
      5 = (M.submatrix id s).rank := by
        rw [Matrix.rank_of_det_ne_zero hsubdet]
        rfl
      _ ≤ M.rank := Matrix.rank_submatrix_le M id s
  have hrank : M.rank = 5 :=
    le_antisymm (by simpa using Matrix.rank_le_card_height M) hrankLower
  have hgramRank : (M * M.transpose).rank = 5 := by
    rw [Matrix.rank_self_mul_transpose, hrank]
  have hgramRows : LinearIndependent ℝ (M * M.transpose).row := by
    apply linearIndependent_iff_card_eq_finrank_span.mpr
    change Fintype.card (Fin 5) =
      Module.finrank ℝ (Submodule.span ℝ (Set.range (M * M.transpose).row))
    rw [← Matrix.rank_eq_finrank_span_row]
    simpa using hgramRank.symm
  have hgramUnit : IsUnit (M * M.transpose) :=
    Matrix.linearIndependent_rows_iff_isUnit.mp hgramRows
  have hgramDet : (M * M.transpose).det ≠ 0 :=
    isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det _).mp hgramUnit)
  have hpsd : (M * M.transpose).PosSemidef := by
    simpa using Matrix.posSemidef_self_mul_conjTranspose M
  exact (hpsd.posDef_iff_det_ne_zero.mpr hgramDet).det_pos

#print axioms det_pos_self_mul_transpose_of_diagonal_minor

end

end MMNNTrain
