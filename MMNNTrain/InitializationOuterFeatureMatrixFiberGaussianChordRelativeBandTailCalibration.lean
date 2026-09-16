import MMNNTrain.InitializationOuterFeatureMatrixFiberGaussianChordRelativeBandRadiusEnvelopeGrid
import MMNNTrain.InitializationUniformFixedBlockGaussianChordProfileRadiusEnvelope

/-!
Joint scalar calibration for the relative-band Gaussian-chord reference tail.

The rank Chernoff term and common-block Hoeffding term can simultaneously be
made arbitrarily small while retaining a uniform profile-radius budget.  This
does not control the mesh cardinality or the row-energy term.
-/

namespace MMNNTrain

open MeasureTheory ProbabilityTheory Set

noncomputable section

/-- The two stochastic summands in the relative-band fixed-pair charge admit
a simultaneous parameter choice, with a source-uniform profile-radius budget. -/
theorem exists_relativeBandReferenceTail_twoTerm_calibration
    {delta rho epsilon : ℝ} (hdelta : 0 < delta) (hdelta_lt_one : delta < 1)
    (hrho : 0 < rho) (hepsilon : 0 < epsilon) :
    ∃ n r : ℕ, 5 ≤ n ∧ 0 < r ∧ 2 / (9 * (r : ℝ) + 2) ≤ delta ∧ ∃ eta : ℝ, 0 ≤ eta ∧
      (∀ x y : ℝ,
        initializationUniformFixedBlockGaussianChordProfileReferenceTailRadius n r x y eta < rho) ∧
      initializationOuterFeatureMatrixFiberGaussianChordRelativeBandReferenceTailRankCharge
        n r delta eta < epsilon := by
  obtain ⟨r, hr, hdelta_rank, hrank⟩ :=
    exists_uniformFixedBlockGaussianChordRelativeBand_rank_calibration
      hdelta hdelta_lt_one (half_pos hepsilon)
  obtain ⟨n, hn, eta, heta, hprofile, hhoeffding⟩ :=
    exists_initializationUniformFixedBlockGaussianChordProfileReferenceTail_calibration
      r hr hrho (half_pos hepsilon)
  refine ⟨n, r, hn, hr, hdelta_rank, eta, heta, hprofile, ?_⟩
  unfold initializationOuterFeatureMatrixFiberGaussianChordRelativeBandReferenceTailRankCharge
  linarith

/-- Every fixed finite source grid has a parameter choice with arbitrarily
small relative-band reference-tail probability and a uniform profile budget. -/
theorem exists_relativeBandReferenceTail_grid_calibration
    (sites : Finset ℝ) {delta rho epsilon : ℝ} (hdelta : 0 < delta)
    (hdelta_lt_one : delta < 1) (hrho : 0 < rho) (hepsilon : 0 < epsilon) :
    ∃ n r : ℕ, 5 ≤ n ∧ 0 < r ∧ 2 / (9 * (r : ℝ) + 2) ≤ delta ∧ ∃ eta : ℝ, 0 ≤ eta ∧
      (∀ x y : ℝ,
        initializationUniformFixedBlockGaussianChordProfileReferenceTailRadius n r x y eta < rho) ∧
      (initializationProbabilitySpace n r :
        Measure (InitializationCoordinate n r → ℝ)).real
        (initializationOuterFeatureMatrixFiberGaussianChordRelativeBandReferenceTailSourceGridEvent
          n r sites delta eta) < epsilon := by
  let C : ℝ := (sites.card : ℝ) ^ 2
  have hC_nonneg : 0 ≤ C := sq_nonneg _
  have hC_one_pos : 0 < C + 1 := by linarith
  obtain ⟨n, r, hn, hr, hdelta_rank, eta, heta, hprofile, hcharge⟩ :=
    exists_relativeBandReferenceTail_twoTerm_calibration
      hdelta hdelta_lt_one hrho (div_pos hepsilon hC_one_pos)
  refine ⟨n, r, hn, hr, hdelta_rank, eta, heta, hprofile, ?_⟩
  let k : Fin n := ⟨0, lt_of_lt_of_le (by norm_num) hn⟩
  have hbound := initialization_relativeBandReferenceTail_grid_measureReal_le
    k hr sites delta eta hdelta.le hdelta_lt_one hdelta_rank heta
  apply hbound.trans_lt
  have hcharge_nonneg : 0 ≤
      initializationOuterFeatureMatrixFiberGaussianChordRelativeBandReferenceTailRankCharge
        n r delta eta := by
    unfold initializationOuterFeatureMatrixFiberGaussianChordRelativeBandReferenceTailRankCharge
    exact add_nonneg (uniformFixedBlockGaussianChordRelativeBandUniversalCharge_nonneg r delta)
      (by positivity)
  calc
    (sites.card : ℝ) ^ 2 *
        initializationOuterFeatureMatrixFiberGaussianChordRelativeBandReferenceTailRankCharge
          n r delta eta = C *
        initializationOuterFeatureMatrixFiberGaussianChordRelativeBandReferenceTailRankCharge
          n r delta eta := rfl
    _ ≤ (C + 1) *
        initializationOuterFeatureMatrixFiberGaussianChordRelativeBandReferenceTailRankCharge
          n r delta eta := by gcongr; linarith
    _ < (C + 1) * (epsilon / (C + 1)) := by
      gcongr
    _ = epsilon := by field_simp

end

end MMNNTrain
