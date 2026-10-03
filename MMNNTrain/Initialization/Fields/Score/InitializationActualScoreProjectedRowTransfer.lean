import MMNNTrain.Initialization.Fields.Score.InitializationActualScoreGaussianPolynomialBridge
import MMNNTrain.Initialization.Fields.Score.InitializationActualScoreProjectedRowSpectralSchedule
import Mathlib.Tactic

/-!
# Transfer the projected-row spectral estimate to the exact-score matrix

The exact-score polynomial bridge and the projected-row tail development use
separate definitions of the same compactified quadratic coefficient. This
file identifies them and transfers the sharper fixed-direction spectral
bound to the matrix appearing in the exact-score decomposition.
-/

namespace MMNNTrain

noncomputable section

/-- The compactified projected-row coefficient matrix is the coefficient
matrix used by the exact-score Gaussian-polynomial decomposition. -/
theorem actualScoreProjectedQuadraticCoefficientMatrix_eq_exactScoreProjectedQuadraticCoefficientMatrix
    {n r : ℕ} (z : InitializationCoordinate n r → ℝ)
    (fixed : FixedParameters n r) (x y : ℝ) (w : Fin r → ℝ) :
    actualScoreProjectedQuadraticCoefficientMatrix
        (nonAmplitudeEnvironmentTuple n r z) fixed x y w =
      exactScoreProjectedQuadraticCoefficientMatrix
        (nonAmplitudeEnvironmentTuple n r z)
        (innerKernelCompactifiedChord fixed x y) w := by
  ext k l
  simp only [actualScoreProjectedQuadraticCoefficientMatrix,
    exactScoreProjectedQuadraticCoefficientMatrix]
  rw [Matrix.sum_apply]
  simp only [Matrix.smul_apply, smul_eq_mul]
  rfl

/-- The standardized Hermitian compactified score matrix is exactly the
matrix used in the exact-score polynomial decomposition. -/
theorem actualScoreProjectedHermitianMatrix_eq_exactScoreProjectedHermitianMatrix
    {n r : ℕ} (z : InitializationCoordinate n r → ℝ)
    (fixed : FixedParameters n r) (x y : ℝ) (w : Fin r → ℝ) :
    actualScoreProjectedHermitianMatrix
        (nonAmplitudeEnvironmentTuple n r z) fixed x y w =
      exactScoreProjectedHermitianMatrix
        (nonAmplitudeEnvironmentTuple n r z)
        (innerKernelCompactifiedChord fixed x y) w := by
  rw [actualScoreProjectedHermitianMatrix, exactScoreProjectedHermitianMatrix,
    actualScoreProjectedSymmetricMatrix,
    actualScoreProjectedQuadraticCoefficientMatrix_eq_exactScoreProjectedQuadraticCoefficientMatrix]

/-- The fixed-direction projected-row tail controls the Hermitian matrix in
the exact-score Gaussian-polynomial decomposition. -/
theorem exactScoreProjectedHermitianMatrix_signedEigenvalue_sq_sum_le_of_scheduled_row_event
    {n r : ℕ} (hn : 0 < n) (hr : r ≠ 0) (B A W H : ℝ)
    (z : InitializationCoordinate n r → ℝ)
    (hentry : z ∈ fullEntryEvent n r B A W H)
    (w : Fin r → ℝ) {δ : ℝ} (hδ : 0 < δ)
    (hbudget : δ ≤ 2 * (n : ℝ)) (x y : ℝ)
    (hrow : z ∈ actualScoreProjectedOuterRowsGoodEvent w
      (actualScoreProjectedRowGaussianThreshold n r δ)) :
    ∑ k, (exactScoreProjectedHermitianMatrix_isHermitian
        (nonAmplitudeEnvironmentTuple n r z)
        (innerKernelCompactifiedChord (decodeInitialization z).1 x y) w).eigenvalues k ^ 2 ≤
      (2 / (3 * (r : ℝ))) * Real.log (2 * (n : ℝ) / δ) := by
  have hactual :=
    actualScoreProjectedHermitianMatrix_signedEigenvalue_sq_sum_le_of_scheduled_row_event
      hn hr B A W H z hentry w hδ hbudget x y hrow
  have hmatrix := actualScoreProjectedHermitianMatrix_eq_exactScoreProjectedHermitianMatrix
    z (decodeInitialization z).1 x y w
  simpa only [hmatrix] using hactual

end

#print axioms actualScoreProjectedQuadraticCoefficientMatrix_eq_exactScoreProjectedQuadraticCoefficientMatrix
#print axioms actualScoreProjectedHermitianMatrix_eq_exactScoreProjectedHermitianMatrix
#print axioms exactScoreProjectedHermitianMatrix_signedEigenvalue_sq_sum_le_of_scheduled_row_event

end MMNNTrain
