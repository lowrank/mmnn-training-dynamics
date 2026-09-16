import MMNNTrain.InitializationOuterFeatureMatrixFiberGaussianChordReferenceFiveTestMatrixPositive
import MMNNTrain.InitializationTrigonometricFiveRelativeBandMarginCalibration

/-!
Positive margin and covariance-scale choices from the normalized five-test
determinant positivity theorem.
-/

namespace MMNNTrain

noncomputable section

namespace RealTrigPolynomial

/-- Every admissible width and rank have concrete positive relative-band
margin and covariance-scale choices. -/
theorem exists_pos_relativeBandTrigonometricFiveRowGramMargin_and_sigma (m s : ℕ) :
    ∃ d sigma : ℝ, 0 < d ∧
      0 ≤ relativeBandTrigonometricFiveRowGramMargin (5 + m) (1 + s)
        (((5 + m : ℕ) : ℝ) * d / 12500) ∧
      (d / 2500) ^ 5 ≤ relativeBandTrigonometricFiveRowGramDetFloor (5 + m) (1 + s)
        (((5 + m : ℕ) : ℝ) * d / 12500) ∧
      0 < sigma ∧ sigma ^ 2 ≤
        relativeBandTrigonometricFiveRowGramDetFloor (5 + m) (1 + s)
          (((5 + m : ℕ) : ℝ) * d / 12500) / 1875 := by
  let D :=
    (initializationOuterFeatureMatrixFiberGaussianChordReferenceFiveTestMatrix
      (5 + m) (1 + s)).det
  have hD : 0 < D := gaussianChordFiveTest_det_pos_nearIdentityFiveWidth m s
  let d := D / 2
  have hd : 0 < d := by
    dsimp only [d]
    exact div_pos hD (by norm_num)
  have hdet : d ≤ D := by
    dsimp only [d]
    linarith
  have hn : 5 + m ≠ 0 := by omega
  have hmargin : 0 ≤ relativeBandTrigonometricFiveRowGramMargin (5 + m) (1 + s)
      (((5 + m : ℕ) : ℝ) * d / 12500) :=
    relativeBandTrigonometricFiveRowGramMargin_nonneg_of_gaussianChordFiveTest_det_lower
      hn hd.le hdet
  have hfloor : (d / 2500) ^ 5 ≤
      relativeBandTrigonometricFiveRowGramDetFloor (5 + m) (1 + s)
        (((5 + m : ℕ) : ℝ) * d / 12500) :=
    relativeBandTrigonometricFiveRowGramDetFloor_lower_of_gaussianChordFiveTest_det_lower
      hn hd.le hdet
  let q := (d / 2500) ^ 5 / 1875
  have hq : 0 < q := by
    dsimp only [q]
    positivity
  refine ⟨d, Real.sqrt q / 2, hd, hmargin, hfloor, ?_, ?_⟩
  · exact div_pos (Real.sqrt_pos.2 hq) (by norm_num)
  · have hqfloor : q ≤
        relativeBandTrigonometricFiveRowGramDetFloor (5 + m) (1 + s)
          (((5 + m : ℕ) : ℝ) * d / 12500) / 1875 := by
      exact div_le_div_of_nonneg_right hfloor (by norm_num)
    calc
      (Real.sqrt q / 2) ^ 2 = q / 4 := by
        rw [div_pow, Real.sq_sqrt hq.le]
        ring
      _ ≤ q := by nlinarith [hq.le]
      _ ≤ relativeBandTrigonometricFiveRowGramDetFloor (5 + m) (1 + s)
          (((5 + m : ℕ) : ℝ) * d / 12500) / 1875 := hqfloor

end RealTrigPolynomial

end

end MMNNTrain
