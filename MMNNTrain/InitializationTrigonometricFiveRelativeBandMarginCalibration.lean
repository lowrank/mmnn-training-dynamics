import MMNNTrain.InitializationOuterFeatureMatrixFiberGaussianChordReferenceFiveTestMatrix
import MMNNTrain.InitializationTrigonometricFiveCovarianceRelativeBandProbability

/-!
Width scaling for the trigonometric determinant margin, conditional on a
width-normalized Gaussian-chord five-test determinant lower bound.
-/

namespace MMNNTrain

noncomputable section

namespace RealTrigPolynomial

theorem relativeBandTrigonometricFiveRowGramMargin_lower_of_gaussianChordFiveTest_det_lower
    {n r : ℕ} (hn : n ≠ 0) {d : ℝ} (hdet : d ≤
      (initializationOuterFeatureMatrixFiberGaussianChordReferenceFiveTestMatrix n r).det) :
    (n : ℝ) * d / 2500 ≤
      relativeBandTrigonometricFiveRowGramMargin n r ((n : ℝ) * d / 12500) := by
  have href : (n : ℝ) ^ 5 * d ≤
      (initializationOuterFeatureMatrixFiberFivePopulationReference n r).det :=
    gaussianChordFiveTest_det_lower_scales_populationReference hn hdet
  have hnReal : 0 < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
  have hden : 0 < 1250 * (n : ℝ) ^ 4 := by positivity
  apply (le_sub_iff_add_le).mpr
  rw [show (initializationOuterFeatureMatrixFiberFivePopulationReference n r).det / 2 /
      (5 * (n : ℝ)) ^ 4 =
        (initializationOuterFeatureMatrixFiberFivePopulationReference n r).det /
          (1250 * (n : ℝ) ^ 4) by
        field_simp [ne_of_gt hnReal]
        ring]
  apply (le_div_iff₀ hden).mpr
  calc
    ((n : ℝ) * d / 2500 + 5 * ((n : ℝ) * d / 12500)) * (1250 * (n : ℝ) ^ 4) =
        (n : ℝ) ^ 5 * d := by
      field_simp [ne_of_gt hnReal]
      ring
    _ ≤ (initializationOuterFeatureMatrixFiberFivePopulationReference n r).det := href

theorem relativeBandTrigonometricFiveRowGramMargin_nonneg_of_gaussianChordFiveTest_det_lower
    {n r : ℕ} (hn : n ≠ 0) {d : ℝ} (hd : 0 ≤ d) (hdet : d ≤
      (initializationOuterFeatureMatrixFiberGaussianChordReferenceFiveTestMatrix n r).det) :
    0 ≤ relativeBandTrigonometricFiveRowGramMargin n r ((n : ℝ) * d / 12500) := by
  exact (div_nonneg (mul_nonneg (Nat.cast_nonneg n) hd) (by norm_num)).trans
    (relativeBandTrigonometricFiveRowGramMargin_lower_of_gaussianChordFiveTest_det_lower hn hdet)

theorem relativeBandTrigonometricFiveRowGramDetFloor_lower_of_gaussianChordFiveTest_det_lower
    {n r : ℕ} (hn : n ≠ 0) {d : ℝ} (hd : 0 ≤ d) (hdet : d ≤
      (initializationOuterFeatureMatrixFiberGaussianChordReferenceFiveTestMatrix n r).det) :
    (d / 2500) ^ 5 ≤
      relativeBandTrigonometricFiveRowGramDetFloor n r ((n : ℝ) * d / 12500) := by
  have hnReal : 0 < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
  have hmargin : (n : ℝ) * d / 2500 ≤
      relativeBandTrigonometricFiveRowGramMargin n r ((n : ℝ) * d / 12500) :=
    relativeBandTrigonometricFiveRowGramMargin_lower_of_gaussianChordFiveTest_det_lower hn hdet
  unfold relativeBandTrigonometricFiveRowGramDetFloor
  apply (le_div_iff₀ (pow_pos hnReal 5)).mpr
  calc
    (d / 2500) ^ 5 * (n : ℝ) ^ 5 = ((n : ℝ) * d / 2500) ^ 5 := by ring
    _ ≤ (relativeBandTrigonometricFiveRowGramMargin n r ((n : ℝ) * d / 12500)) ^ 5 :=
      pow_le_pow_left₀ (div_nonneg (mul_nonneg (Nat.cast_nonneg n) hd) (by norm_num)) hmargin 5

end RealTrigPolynomial

end

end MMNNTrain
