import MMNNTrain.InitializationOuterFeatureMatrixFiberGaussianChordRelativeBandTailCalibration
import MMNNTrain.InitializationOuterFeatureMatrixFiberGaussianChordRelativeBandRadiusEnvelopeMesh

/-!
Joint calibration of the relative-band profile mesh deviation and rank charge.
-/

namespace MMNNTrain

open MeasureTheory ProbabilityTheory Set

noncomputable section

/-- Width, rank, relative-band scale, and profile tolerance can make both the
explicit profile mesh deviation and the rank-relative charge arbitrarily small. -/
theorem exists_relativeBandReferenceTail_profileMesh_and_rankCharge_calibration
    {profileBudget chargeBudget : ℝ} (hprofileBudget : 0 < profileBudget)
    (hchargeBudget : 0 < chargeBudget) :
    ∃ n r : ℕ, 5 ≤ n ∧ 0 < r ∧ ∃ delta eta : ℝ,
      0 < delta ∧ delta < 1 ∧ 2 / (9 * (r : ℝ) + 2) ≤ delta ∧ 0 ≤ eta ∧
      initializationOuterFeatureMatrixFiberGaussianChordRelativeBandProfileMeshDeviation
        n delta eta < profileBudget ∧
      initializationOuterFeatureMatrixFiberGaussianChordRelativeBandReferenceTailRankCharge
        n r delta eta < chargeBudget := by
  let delta : ℝ := min (1 / 2) (9 * profileBudget / 8)
  have hdelta : 0 < delta := by
    dsimp only [delta]
    exact lt_min (by norm_num) (by positivity)
  have hdelta_lt_one : delta < 1 := by
    dsimp only [delta]
    exact lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  obtain ⟨r, hr, hdelta_rank, hrank⟩ :=
    exists_uniformFixedBlockGaussianChordRelativeBand_rank_calibration
      hdelta hdelta_lt_one (half_pos hchargeBudget)
  obtain ⟨n, hn, eta, heta, hprofile, htail⟩ :=
    exists_initializationUniformFixedBlockGaussianChordProfile_calibration
      (half_pos hprofileBudget) (half_pos hchargeBudget)
  refine ⟨n, r, hn, hr, delta, eta, hdelta, hdelta_lt_one, hdelta_rank, heta, ?_, ?_⟩
  · have hdelta_small : 2 * delta / 9 < profileBudget / 2 := by
      have hbound : delta ≤ 9 * profileBudget / 8 := by
        dsimp only [delta]
        exact min_le_right _ _
      calc
        2 * delta / 9 ≤ 2 * (9 * profileBudget / 8) / 9 := by gcongr
        _ = profileBudget / 4 := by ring
        _ < profileBudget / 2 := by linarith
    unfold initializationOuterFeatureMatrixFiberGaussianChordRelativeBandProfileMeshDeviation
    linarith
  · unfold initializationOuterFeatureMatrixFiberGaussianChordRelativeBandReferenceTailRankCharge
    linarith

end

end MMNNTrain
