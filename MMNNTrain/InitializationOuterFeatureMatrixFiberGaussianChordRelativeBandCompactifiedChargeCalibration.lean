import MMNNTrain.InitializationOuterFeatureMatrixFiberGaussianChordRelativeBandTailCalibration

/-!
Calibration of the compactified-grid multiple of the rank-relative charge.
-/

namespace MMNNTrain

open MeasureTheory ProbabilityTheory Set

noncomputable section

/-- At any fixed compactified mesh resolution, width, rank, and profile scale
can make the grid-squared rank-relative reference charge arbitrarily small. -/
theorem exists_relativeBandReferenceTail_compactifiedCharge_calibration
    (N : ℕ) {delta rho epsilon : ℝ} (hdelta : 0 < delta)
    (hdelta_lt_one : delta < 1) (hrho : 0 < rho) (hepsilon : 0 < epsilon) :
    ∃ n r : ℕ, 5 ≤ n ∧ 0 < r ∧ 2 / (9 * (r : ℝ) + 2) ≤ delta ∧ ∃ eta : ℝ,
      0 ≤ eta ∧
      (∀ x y : ℝ,
        initializationUniformFixedBlockGaussianChordProfileReferenceTailRadius n r x y eta < rho) ∧
      ((N + 1 : ℕ) : ℝ) ^ 2 *
        initializationOuterFeatureMatrixFiberGaussianChordRelativeBandReferenceTailRankCharge
          n r delta eta < epsilon := by
  let C : ℝ := ((N + 1 : ℕ) : ℝ) ^ 2
  have hC_nonneg : 0 ≤ C := sq_nonneg _
  have hC_one_pos : 0 < C + 1 := by linarith
  obtain ⟨n, r, hn, hr, hdelta_rank, eta, heta, hprofile, hcharge⟩ :=
    exists_relativeBandReferenceTail_twoTerm_calibration
      hdelta hdelta_lt_one hrho (div_pos hepsilon hC_one_pos)
  refine ⟨n, r, hn, hr, hdelta_rank, eta, heta, hprofile, ?_⟩
  have hcharge_nonneg : 0 ≤
      initializationOuterFeatureMatrixFiberGaussianChordRelativeBandReferenceTailRankCharge
        n r delta eta := by
    unfold initializationOuterFeatureMatrixFiberGaussianChordRelativeBandReferenceTailRankCharge
    exact add_nonneg (uniformFixedBlockGaussianChordRelativeBandUniversalCharge_nonneg r delta)
      (by positivity)
  change C *
    initializationOuterFeatureMatrixFiberGaussianChordRelativeBandReferenceTailRankCharge
      n r delta eta < epsilon
  calc
    C * initializationOuterFeatureMatrixFiberGaussianChordRelativeBandReferenceTailRankCharge
        n r delta eta ≤
      (C + 1) * initializationOuterFeatureMatrixFiberGaussianChordRelativeBandReferenceTailRankCharge
        n r delta eta := by gcongr; linarith
    _ < (C + 1) * (epsilon / (C + 1)) := by gcongr
    _ = epsilon := by field_simp

end

end MMNNTrain
