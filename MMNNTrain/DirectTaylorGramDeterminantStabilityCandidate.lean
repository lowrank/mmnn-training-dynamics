import Mathlib.Analysis.Matrix.PosDef

/-!
An entrywise stability estimate for real two-by-two determinants.

This is a deterministic bridge from a reference Gram lower bound to an
observed Gram lower bound.  It deliberately makes no concentration claim.
-/

namespace MMNNTrain

noncomputable section

namespace Matrix

/-- Entrywise errors transfer a real two-by-two determinant lower bound.

The loss is the exact first- and second-order expansion error, with each
monomial bounded separately. -/
theorem det_lower_of_entrywise_abs_sub_le
    (A B : Matrix (Fin 2) (Fin 2) ℝ) {d e00 e01 e10 e11 : ℝ}
    (hd : d ≤ A.det) (h00 : |B 0 0 - A 0 0| ≤ e00)
    (h01 : |B 0 1 - A 0 1| ≤ e01) (h10 : |B 1 0 - A 1 0| ≤ e10)
    (h11 : |B 1 1 - A 1 1| ≤ e11) :
    d - (|A 0 0| * e11 + |A 1 1| * e00 + e00 * e11 + |A 0 1| * e10 +
      |A 1 0| * e01 + e01 * e10) ≤ B.det := by
  have he00 : 0 ≤ e00 := (abs_nonneg _).trans h00
  have he01 : 0 ≤ e01 := (abs_nonneg _).trans h01
  have he11 : 0 ≤ e11 := (abs_nonneg _).trans h11
  have hA00 : -(|A 0 0| * e11) ≤ A 0 0 * (B 1 1 - A 1 1) := by
    apply neg_le_of_abs_le
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left h11 (abs_nonneg _)
  have hA11 : -(|A 1 1| * e00) ≤ A 1 1 * (B 0 0 - A 0 0) := by
    apply neg_le_of_abs_le
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left h00 (abs_nonneg _)
  have h00h11 : -(e00 * e11) ≤ (B 0 0 - A 0 0) * (B 1 1 - A 1 1) := by
    apply neg_le_of_abs_le
    rw [abs_mul]
    exact mul_le_mul h00 h11 (abs_nonneg _) he00
  have hA01 : -(|A 0 1| * e10) ≤ -(A 0 1 * (B 1 0 - A 1 0)) := by
    apply neg_le_of_abs_le
    rw [abs_neg, abs_mul]
    exact mul_le_mul_of_nonneg_left h10 (abs_nonneg _)
  have hA10 : -(|A 1 0| * e01) ≤ -(A 1 0 * (B 0 1 - A 0 1)) := by
    apply neg_le_of_abs_le
    rw [abs_neg, abs_mul]
    exact mul_le_mul_of_nonneg_left h01 (abs_nonneg _)
  have h01h10 : -(e01 * e10) ≤ -((B 0 1 - A 0 1) * (B 1 0 - A 1 0)) := by
    apply neg_le_of_abs_le
    rw [abs_neg, abs_mul]
    exact mul_le_mul h01 h10 (abs_nonneg _) he01
  have hdet : B.det = A.det +
      (A 0 0 * (B 1 1 - A 1 1) + A 1 1 * (B 0 0 - A 0 0) +
        (B 0 0 - A 0 0) * (B 1 1 - A 1 1) - A 0 1 * (B 1 0 - A 1 0) -
          A 1 0 * (B 0 1 - A 0 1) - (B 0 1 - A 0 1) * (B 1 0 - A 1 0)) := by
    rw [Matrix.det_fin_two, Matrix.det_fin_two]
    ring
  rw [hdet]
  linarith

end Matrix

end

end MMNNTrain
