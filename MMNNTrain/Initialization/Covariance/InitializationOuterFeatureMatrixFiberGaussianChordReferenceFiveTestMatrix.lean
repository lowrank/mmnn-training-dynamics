import MMNNTrain.Initialization.Covariance.InitializationOuterFeatureMatrixFiberGaussianChordReference

/-!
The width-normalized five-test matrix of the deterministic Gaussian-chord
reference covariance.
-/

namespace MMNNTrain

open MeasureTheory

noncomputable section

/-- The five-by-five Gaussian-chord reference covariance before the explicit
width factor in the initialized population reference. -/
def initializationOuterFeatureMatrixFiberGaussianChordReferenceFiveTestMatrix
    (n r : ℕ) : Matrix (Fin 5) (Fin 5) ℝ :=
  fun i j ↦ ∫ p : ℝ × ℝ,
    initializationOuterFeatureMatrixFiberGaussianChordReferenceKernel n r p.1 p.2 *
      trigonometricFiveTest i p.1 * trigonometricFiveTest j p.2
      ∂(normalizedIntervalMeasure.prod normalizedIntervalMeasure)

theorem initializationOuterFeatureMatrixFiberFivePopulationReference_eq_width_smul_gaussianChord
    {n r : ℕ} (hn : n ≠ 0) :
    initializationOuterFeatureMatrixFiberFivePopulationReference n r =
      (n : ℝ) • initializationOuterFeatureMatrixFiberGaussianChordReferenceFiveTestMatrix n r := by
  ext i j
  simpa only [initializationOuterFeatureMatrixFiberGaussianChordReferenceFiveTestMatrix,
    Matrix.smul_apply, smul_eq_mul] using
    fiberFivePopulationReference_apply_eq_gaussianChordReferenceKernel hn i j

theorem populationReference_det_eq_width_pow_mul_gaussianChord
    {n r : ℕ} (hn : n ≠ 0) :
    (initializationOuterFeatureMatrixFiberFivePopulationReference n r).det =
      (n : ℝ) ^ 5 *
        (initializationOuterFeatureMatrixFiberGaussianChordReferenceFiveTestMatrix n r).det := by
  rw [initializationOuterFeatureMatrixFiberFivePopulationReference_eq_width_smul_gaussianChord hn,
    Matrix.det_smul, Fintype.card_fin]

theorem gaussianChordFiveTest_det_lower_scales_populationReference
    {n r : ℕ} (hn : n ≠ 0) {d : ℝ}
    (hdet : d ≤
      (initializationOuterFeatureMatrixFiberGaussianChordReferenceFiveTestMatrix n r).det) :
    (n : ℝ) ^ 5 * d ≤ (initializationOuterFeatureMatrixFiberFivePopulationReference n r).det := by
  calc
    (n : ℝ) ^ 5 * d ≤ (n : ℝ) ^ 5 *
        (initializationOuterFeatureMatrixFiberGaussianChordReferenceFiveTestMatrix n r).det :=
      mul_le_mul_of_nonneg_left hdet (pow_nonneg (Nat.cast_nonneg n) _)
    _ = (initializationOuterFeatureMatrixFiberFivePopulationReference n r).det := by
      rw [populationReference_det_eq_width_pow_mul_gaussianChord hn]

end

end MMNNTrain
