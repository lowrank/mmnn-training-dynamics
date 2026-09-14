import Mathlib.Analysis.Matrix.PosDef

/-!
The determinant of a real positive semidefinite two-by-two matrix is
monotone under adding another positive semidefinite matrix.
-/

namespace MMNNTrain

noncomputable section

namespace Matrix

/-- Adding a positive semidefinite real `2 × 2` matrix cannot decrease its determinant. -/
theorem det_le_det_add_of_posSemidef
    (A B : Matrix (Fin 2) (Fin 2) ℝ) (hA : A.PosSemidef) (hB : B.PosSemidef) :
    A.det ≤ (A + B).det := by
  have hAoff : A 1 0 = A 0 1 := by
    simpa using congrFun (congrFun hA.isHermitian.eq 0) 1
  have hBoff : B 1 0 = B 0 1 := by
    simpa using congrFun (congrFun hB.isHermitian.eq 0) 1
  have hA00 : 0 ≤ A 0 0 := hA.diag_nonneg
  have hA11 : 0 ≤ A 1 1 := hA.diag_nonneg
  have hB00 : 0 ≤ B 0 0 := hB.diag_nonneg
  have hB11 : 0 ≤ B 1 1 := hB.diag_nonneg
  have hAminor : A 0 1 ^ 2 ≤ A 0 0 * A 1 1 := by
    have hdet : 0 ≤ A.det := hA.det_nonneg
    rw [Matrix.det_fin_two, hAoff] at hdet
    linarith
  have hBminor : B 0 1 ^ 2 ≤ B 0 0 * B 1 1 := by
    have hdet : 0 ≤ B.det := hB.det_nonneg
    rw [Matrix.det_fin_two, hBoff] at hdet
    linarith
  have hproduct : (A 0 1 * B 0 1) ^ 2 ≤
      (A 0 0 * B 1 1) * (A 1 1 * B 0 0) := by
    calc
      (A 0 1 * B 0 1) ^ 2 = A 0 1 ^ 2 * B 0 1 ^ 2 := by ring
      _ ≤ (A 0 0 * A 1 1) * (B 0 0 * B 1 1) :=
        mul_le_mul hAminor hBminor (sq_nonneg _) (mul_nonneg hA00 hA11)
      _ = (A 0 0 * B 1 1) * (A 1 1 * B 0 0) := by ring
  have hsum : 0 ≤ A 0 0 * B 1 1 + A 1 1 * B 0 0 := by positivity
  have hsquares : (2 * A 0 1 * B 0 1) ^ 2 ≤
      (A 0 0 * B 1 1 + A 1 1 * B 0 0) ^ 2 := by
    nlinarith [sq_nonneg (A 0 0 * B 1 1 - A 1 1 * B 0 0)]
  have hcross : 0 ≤ A 0 0 * B 1 1 + A 1 1 * B 0 0 - 2 * A 0 1 * B 0 1 := by
    by_contra hnonneg
    have hlt : A 0 0 * B 1 1 + A 1 1 * B 0 0 < 2 * A 0 1 * B 0 1 := by
      linarith
    have hpositive : 0 < 2 * A 0 1 * B 0 1 := lt_of_le_of_lt hsum hlt
    have hfactor : 0 <
        (2 * A 0 1 * B 0 1 - (A 0 0 * B 1 1 + A 1 1 * B 0 0)) *
          (2 * A 0 1 * B 0 1 + (A 0 0 * B 1 1 + A 1 1 * B 0 0)) :=
      mul_pos (sub_pos.mpr hlt) (add_pos_of_pos_of_nonneg hpositive hsum)
    nlinarith
  have hidentity : (A + B).det - A.det = B.det +
      (A 0 0 * B 1 1 + A 1 1 * B 0 0 - 2 * A 0 1 * B 0 1) := by
    rw [Matrix.det_fin_two, Matrix.det_fin_two, Matrix.det_fin_two]
    simp only [Matrix.add_apply]
    rw [hAoff, hBoff]
    ring
  have hBdet : 0 ≤ B.det := hB.det_nonneg
  linarith

end Matrix

end

end MMNNTrain
