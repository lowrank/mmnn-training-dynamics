import MMNNTrain.Initialization.Schedules.InitializationLogarithmicRankReferenceFloors
import MMNNTrain.Initialization.Schedules.InitializationLogarithmicRankSourceProfileSlack

/-!
The cofinal source determinant floor and its logarithmic-rank relative-band
profile data are packaged in the exact form used by the five-row tail.
-/

namespace MMNNTrain

open Filter

noncomputable section

/-- At every positive logarithmic rank exponent, eventually one normalized
source determinant floor supports one fixed relative-band profile choice. -/
theorem exists_sourceFiveRelativeBandData_logarithmicRank
    {R : ℝ} (hR : 0 < R) :
    ∃ d delta rho : ℝ, 0 < d ∧ 0 < delta ∧ delta < 1 ∧ 0 < rho ∧
      ∀ᶠ n : ℕ in atTop,
        (n : ℝ) ^ 5 * d ≤
          (initializationOuterFeatureMatrixFiberFivePopulationReference
            n (logarithmicHiddenRank R n)).det ∧
        2 / (9 * (logarithmicHiddenRank R n : ℝ) + 2) ≤ delta ∧
        (n : ℝ) * 4 *
            initializationOuterFeatureMatrixFiberGaussianChordRelativeBandProfileMeshDeviation
              n delta (9 * rho * (n : ℝ)) <
          relativeBandReferenceEntryRadius n ((n : ℝ) ^ 5 * d) / 2 := by
  obtain ⟨d, hd, hfloor⟩ :=
    RealTrigPolynomial.exists_pos_eventually_fivePopulationReference_det_lower_logarithmicRank hR
  obtain ⟨delta, rho, hdelta, hdelta_lt_one, hrho, hprofile⟩ :=
    exists_eventually_sourceFiveReference_profileParameters_logarithmicRank hR hd
  refine ⟨d, delta, rho, hd, hdelta, hdelta_lt_one, hrho, ?_⟩
  filter_upwards [hfloor, hprofile] with n hfloor hprofile
  exact ⟨hfloor, hprofile.1, hprofile.2⟩

end

end MMNNTrain
