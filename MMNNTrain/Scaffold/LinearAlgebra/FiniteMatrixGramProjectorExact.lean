import MMNNTrain.Scaffold.LinearAlgebra.FiniteMatrixGramProjector
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Analysis.Matrix.Hermitian

/-!
Exact finite Gram projectors.  On a nonzero Gram-determinant stratum, the
measurable formula from `FiniteMatrixGramProjector` is an orthogonal projector.
-/

namespace MMNNTrain

noncomputable section

/-- On the nonsingular Gram stratum, the Gram formula is idempotent. -/
theorem matrixGramProjector_mul_self (r q : ℕ) (B : Matrix (Fin r) (Fin q) ℝ)
    (hB : IsUnit ((B.transpose * B).det)) :
    matrixGramProjector r q B * matrixGramProjector r q B = matrixGramProjector r q B := by
  let G : Matrix (Fin q) (Fin q) ℝ := B.transpose * B
  have hG : IsUnit G.det := by simpa [G] using hB
  change (B * G⁻¹ * B.transpose) * (B * G⁻¹ * B.transpose) = B * G⁻¹ * B.transpose
  calc
    (B * G⁻¹ * B.transpose) * (B * G⁻¹ * B.transpose) =
        B * G⁻¹ * (B.transpose * B) * G⁻¹ * B.transpose := by
      simp only [← Matrix.mul_assoc]
    _ = B * G⁻¹ * B.transpose := by
      simp only [G, Matrix.mul_assoc, Matrix.nonsing_inv_mul G hG, Matrix.one_mul]

/-- On the nonsingular Gram stratum, the Gram formula fixes every selected column. -/
theorem matrixGramProjector_mul (r q : ℕ) (B : Matrix (Fin r) (Fin q) ℝ)
    (hB : IsUnit ((B.transpose * B).det)) :
    matrixGramProjector r q B * B = B := by
  let G : Matrix (Fin q) (Fin q) ℝ := B.transpose * B
  have hG : IsUnit G.det := by simpa [G] using hB
  change B * G⁻¹ * B.transpose * B = B
  calc
    B * G⁻¹ * B.transpose * B = B * G⁻¹ * (B.transpose * B) := by
      simp only [Matrix.mul_assoc]
    _ = B * G⁻¹ * G := by simp only [G]
    _ = B := by simp only [Matrix.mul_assoc, Matrix.nonsing_inv_mul G hG, Matrix.mul_one]

/-- The Gram formula is symmetric, including at singular matrices where its total inverse is zero.
-/
theorem matrixGramProjector_isSymm (r q : ℕ) (B : Matrix (Fin r) (Fin q) ℝ) :
    (matrixGramProjector r q B).IsSymm := by
  unfold matrixGramProjector
  have hGram : (B.transpose * B).transpose = B.transpose * B := by
    rw [Matrix.transpose_mul]
    simp
  rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_nonsing_inv]
  simp only [Matrix.transpose_transpose]
  rw [hGram]
  simp only [Matrix.mul_assoc]

/-- On the nonsingular Gram stratum, the Gram formula is a symmetric projection in Euclidean
coordinates. -/
theorem matrixGramProjector_toEuclideanLin_isSymmetricProjection (r q : ℕ)
    (B : Matrix (Fin r) (Fin q) ℝ) (hB : IsUnit ((B.transpose * B).det)) :
    (matrixGramProjector r q B).toEuclideanLin.IsSymmetricProjection := by
  constructor
  · change (matrixGramProjector r q B).toEuclideanLin ∘ₗ
      (matrixGramProjector r q B).toEuclideanLin = (matrixGramProjector r q B).toEuclideanLin
    rw [← Matrix.toLpLin_mul_same]
    exact congrArg Matrix.toEuclideanLin (matrixGramProjector_mul_self r q B hB)
  · exact Matrix.isSymmetric_toEuclideanLin_iff.mpr (matrixGramProjector_isSymm r q B)

/-- On the nonsingular Gram stratum, the Gram formula and its selected columns have the same
Euclidean range. -/
theorem matrixGramProjector_toEuclideanLin_range_eq (r q : ℕ) (B : Matrix (Fin r) (Fin q) ℝ)
    (hB : IsUnit ((B.transpose * B).det)) :
    LinearMap.range (matrixGramProjector r q B).toEuclideanLin =
      LinearMap.range B.toEuclideanLin := by
  have hFactor : matrixGramProjector r q B = B * ((B.transpose * B)⁻¹ * B.transpose) := by
    unfold matrixGramProjector
    simp only [Matrix.mul_assoc]
  have hPB :
      (matrixGramProjector r q B).toEuclideanLin.comp B.toEuclideanLin = B.toEuclideanLin := by
    change Matrix.toLpLin 2 2 (matrixGramProjector r q B) ∘ₗ Matrix.toLpLin 2 2 B =
      Matrix.toLpLin 2 2 B
    rw [← Matrix.toLpLin_mul_same]
    exact congrArg (Matrix.toLpLin 2 2) (matrixGramProjector_mul r q B hB)
  apply le_antisymm
  · rw [hFactor, Matrix.toLpLin_mul_same]
    exact LinearMap.range_comp_le_range _ _
  · rintro y ⟨x, rfl⟩
    refine ⟨B.toEuclideanLin x, ?_⟩
    simpa only [LinearMap.comp_apply] using DFunLike.congr_fun hPB x

/-- On the nonsingular Gram stratum, the measurable Gram formula is exactly the Euclidean
orthogonal projection onto the selected-column range. -/
theorem matrixGramProjector_toEuclideanLin_eq_starProjection (r q : ℕ)
    (B : Matrix (Fin r) (Fin q) ℝ) (hB : IsUnit ((B.transpose * B).det)) :
    (matrixGramProjector r q B).toEuclideanLin =
      (LinearMap.range B.toEuclideanLin).starProjection := by
  obtain ⟨_, hProjection⟩ :=
    LinearMap.isSymmetricProjection_iff_eq_coe_starProjection_range.mp
      (matrixGramProjector_toEuclideanLin_isSymmetricProjection r q B hB)
  simpa only [matrixGramProjector_toEuclideanLin_range_eq r q B hB] using hProjection

end

end MMNNTrain
