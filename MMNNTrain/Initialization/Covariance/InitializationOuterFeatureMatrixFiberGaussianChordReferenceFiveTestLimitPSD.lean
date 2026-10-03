import MMNNTrain.Initialization.Covariance.InitializationOuterFeatureMatrixFiberFivePopulationReferencePSD
import MMNNTrain.Initialization.Covariance.InitializationOuterFeatureMatrixFiberGaussianChordReferenceFiveTestLimit

/-!
Positive-semidefinite structure of the diagonal five-test reference limit.

The finite normalized references are positive semidefinite by rescaling the
already proved population-reference covariance.  Closedness then transfers
this to the explicit diagonal limit matrix.  Thus the remaining strictness
assembly only has to rule out a zero determinant.
-/

namespace MMNNTrain

open Filter Topology

noncomputable section

/-- Every nonzero diagonal normalized five-test reference is positive
semidefinite. -/
theorem posSemidef_diagonalGaussianChordReferenceFiveTestMatrix
    (t : ℕ) (ht : t ≠ 0) :
    Matrix.PosSemidef
      (initializationOuterFeatureMatrixFiberGaussianChordReferenceFiveTestMatrix t t) := by
  have htReal : (t : ℝ) ≠ 0 := by exact_mod_cast ht
  have hscale : 0 ≤ (t : ℝ)⁻¹ := inv_nonneg.mpr (Nat.cast_nonneg t)
  have hpopulation :=
    (posSemidef_initializationOuterFeatureMatrixFiberFivePopulationReference
      (n := t) (r := t) ht).smul hscale
  rw [initializationOuterFeatureMatrixFiberFivePopulationReference_eq_width_smul_gaussianChord
    ht] at hpopulation
  simpa only [smul_smul, inv_mul_cancel₀ htReal, one_smul] using hpopulation

/-- The explicit normalized five-test diagonal limit matrix is positive
semidefinite. -/
theorem posSemidef_diagonalGaussianChordReferenceFiveTestMatrixLimit :
    Matrix.PosSemidef diagonalGaussianChordReferenceFiveTestMatrixLimit := by
  apply Matrix.posSemidef_is_closed.mem_of_tendsto
    tendsto_diagonalGaussianChordReferenceFiveTestMatrix
  filter_upwards [eventually_ne_atTop 0] with t ht
  exact posSemidef_diagonalGaussianChordReferenceFiveTestMatrix t ht

/-- For the diagonal five-test limit, positive definiteness is equivalent to
the nonvanishing of its determinant. -/
theorem posDef_diagonalGaussianChordReferenceFiveTestMatrixLimit_iff_det_ne_zero :
    Matrix.PosDef diagonalGaussianChordReferenceFiveTestMatrixLimit ↔
      diagonalGaussianChordReferenceFiveTestMatrixLimit.det ≠ 0 :=
  (posSemidef_diagonalGaussianChordReferenceFiveTestMatrixLimit).posDef_iff_det_ne_zero

/-- The diagonal five-test limit determinant is nonnegative before the
strictness argument is applied. -/
theorem diagonalGaussianChordReferenceFiveTestMatrixLimit_det_nonneg :
    0 ≤ diagonalGaussianChordReferenceFiveTestMatrixLimit.det :=
  (posSemidef_diagonalGaussianChordReferenceFiveTestMatrixLimit).det_nonneg

end

end MMNNTrain
