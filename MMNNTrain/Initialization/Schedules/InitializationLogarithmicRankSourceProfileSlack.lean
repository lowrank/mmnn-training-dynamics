import MMNNTrain.Initialization.Covariance.InitializationOuterFeatureMatrixFiberGaussianChordRelativeBandExplicitMargin
import MMNNTrain.Initialization.Compression.Spectral.InitializationRelativeBandLogarithmicRankDecay

/-!
The source five-row determinant floor has exactly the scale needed to absorb
a fixed relative-band profile deviation at large widths.
-/

namespace MMNNTrain

open Filter Topology

noncomputable section

/-- If the normalized source determinant floor is `d`, then fixed profile
parameters satisfying the displayed scalar slack inequality eventually fit
the explicit five-row entry radius at the `n^5 d` determinant scale. -/
theorem eventually_sourceFiveReference_profileSlack_of_normalizedDetFloor
    {d delta rho : ℝ} (hd : 0 < d) (hrho : 0 < rho)
    (hslack : 4 * (2 * delta / 9 + rho / 2) < d / 12500) :
    ∀ᶠ n : ℕ in atTop,
      (n : ℝ) * 4 *
          initializationOuterFeatureMatrixFiberGaussianChordRelativeBandProfileMeshDeviation
            n delta (9 * rho * (n : ℝ)) <
        relativeBandReferenceEntryRadius n ((n : ℝ) ^ 5 * d) / 2 := by
  let c : ℝ := 81 * rho ^ 2 / 8
  have hc : 0 < c := by
    dsimp only [c]
    positivity
  have hgap : 0 < d / 12500 - 4 * (2 * delta / 9 + rho / 2) := by
    linarith
  have hlim : Tendsto (fun n : ℕ ↦ Real.exp (-(c * (n : ℝ)))) atTop (𝓝 0) :=
    Real.tendsto_exp_neg_atTop_nhds_zero.comp
      (tendsto_natCast_atTop_atTop.const_mul_atTop hc)
  have hsmall : ∀ᶠ n : ℕ in atTop,
      Real.exp (-(c * (n : ℝ))) <
        (d / 12500 - 4 * (2 * delta / 9 + rho / 2)) / 4 :=
    hlim.eventually (Iio_mem_nhds (div_pos hgap (by norm_num)))
  filter_upwards [eventually_gt_atTop 0, hsmall] with n hn hsmall
  have hnReal : 0 < (n : ℝ) := by exact_mod_cast hn
  have hnNe : (n : ℝ) ≠ 0 := hnReal.ne'
  have hsum : (∑ _j ∈ (Finset.univ : Finset (Fin n)),
      boundedIntervalSubgaussianVariance 0 4) = (4 : NNReal) * (n : NNReal) := by
    norm_num [boundedIntervalSubgaussianVariance, Finset.sum_const, nsmul_eq_mul]
    ring
  have hlinear : (9 * rho * (n : ℝ)) / (18 * (n : ℝ)) = rho / 2 := by
    field_simp
    ring
  have hquadratic : -(9 * rho * (n : ℝ)) ^ 2 /
      (2 * (↑(∑ _j ∈ (Finset.univ : Finset (Fin n)),
        boundedIntervalSubgaussianVariance 0 4) : ℝ)) = -(c * (n : ℝ)) := by
    rw [hsum]
    dsimp only [c]
    push_cast
    field_simp
    ring
  have hentry : relativeBandReferenceEntryRadius n ((n : ℝ) ^ 5 * d) =
      (n : ℝ) * d / 6250 := by
    unfold relativeBandReferenceEntryRadius relativeBandReferenceQuadraticMargin
    field_simp [hnNe]
    ring
  have hinner : 4 * (2 * delta / 9 + rho / 2 +
      Real.exp (-(c * (n : ℝ)))) < d / 12500 := by
    nlinarith
  rw [hentry]
  unfold initializationOuterFeatureMatrixFiberGaussianChordRelativeBandProfileMeshDeviation
  rw [hlinear, hquadratic]
  calc
    (n : ℝ) * 4 * (2 * delta / 9 + rho / 2 + Real.exp (-(c * (n : ℝ)))) =
        (n : ℝ) * (4 * (2 * delta / 9 + rho / 2 +
          Real.exp (-(c * (n : ℝ))))) := by ring
    _ < (n : ℝ) * (d / 12500) := mul_lt_mul_of_pos_left hinner hnReal
    _ = ((n : ℝ) * d / 6250) / 2 := by ring

/-- A positive normalized source determinant floor has fixed relative-band
parameters with enough deterministic profile slack. -/
theorem exists_sourceFiveReference_profileParameters_of_normalizedDetFloor
    {d : ℝ} (hd : 0 < d) :
    ∃ delta rho : ℝ, 0 < delta ∧ delta < 1 ∧ 0 < rho ∧
      4 * (2 * delta / 9 + rho / 2) < d / 12500 := by
  let delta : ℝ := min (1 / 2) (9 * d / 200000)
  let rho : ℝ := d / 200000
  have hdelta : 0 < delta := by
    dsimp only [delta]
    exact lt_min (by norm_num) (by positivity)
  have hdelta_lt_one : delta < 1 := by
    dsimp only [delta]
    exact lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  have hrho : 0 < rho := by
    dsimp only [rho]
    positivity
  refine ⟨delta, rho, hdelta, hdelta_lt_one, hrho, ?_⟩
  have hdelta_bound : delta ≤ 9 * d / 200000 := by
    dsimp only [delta]
    exact min_le_right _ _
  have hdelta_term : 2 * delta / 9 ≤ d / 100000 := by
    calc
      2 * delta / 9 ≤ 2 * (9 * d / 200000) / 9 := by gcongr
      _ = d / 100000 := by ring
  calc
    4 * (2 * delta / 9 + rho / 2) ≤ 4 * (d / 100000 + d / 400000) := by
      dsimp only [rho]
      nlinarith [hdelta_term]
    _ = d / 20000 := by ring
    _ < d / 12500 := by
      norm_num [div_eq_mul_inv] at ⊢
      nlinarith

/-- The fixed source profile parameters are eventually rank-admissible and
fit the five-row entrywise determinant radius at logarithmic hidden rank. -/
theorem exists_eventually_sourceFiveReference_profileParameters_logarithmicRank
    {R d : ℝ} (hR : 0 < R) (hd : 0 < d) :
    ∃ delta rho : ℝ, 0 < delta ∧ delta < 1 ∧ 0 < rho ∧
      ∀ᶠ n : ℕ in atTop,
        2 / (9 * (logarithmicHiddenRank R n : ℝ) + 2) ≤ delta ∧
        (n : ℝ) * 4 *
            initializationOuterFeatureMatrixFiberGaussianChordRelativeBandProfileMeshDeviation
              n delta (9 * rho * (n : ℝ)) <
          relativeBandReferenceEntryRadius n ((n : ℝ) ^ 5 * d) / 2 := by
  obtain ⟨delta, rho, hdelta, hdelta_lt_one, hrho, hslack⟩ :=
    exists_sourceFiveReference_profileParameters_of_normalizedDetFloor hd
  refine ⟨delta, rho, hdelta, hdelta_lt_one, hrho, ?_⟩
  filter_upwards [eventually_relativeBandRankAdmissible_logarithmicHiddenRank hR hdelta,
    eventually_sourceFiveReference_profileSlack_of_normalizedDetFloor hd hrho hslack]
    with n hrank hprofile
  exact ⟨hrank, hprofile⟩

/-- At logarithmic rank, a fixed admissible relative-band profile can be
made smaller than any prescribed positive scalar budget. -/
theorem exists_eventually_relativeBandProfileMeshDeviation_lt_logarithmicRank
    {R a : ℝ} (hR : 0 < R) (ha : 0 < a) :
    ∃ delta rho : ℝ, 0 < delta ∧ delta < 1 ∧ 0 < rho ∧
      ∀ᶠ n : ℕ in atTop,
        2 / (9 * (logarithmicHiddenRank R n : ℝ) + 2) ≤ delta ∧
        initializationOuterFeatureMatrixFiberGaussianChordRelativeBandProfileMeshDeviation
          n delta (9 * rho * (n : ℝ)) < a := by
  obtain ⟨delta, rho, hdelta, hdelta_lt_one, hrho, hprofile⟩ :=
    exists_eventually_sourceFiveReference_profileParameters_logarithmicRank
      hR (show 0 < 50000 * a by positivity)
  refine ⟨delta, rho, hdelta, hdelta_lt_one, hrho, ?_⟩
  filter_upwards [hprofile, eventually_gt_atTop 0] with n hprofile hn
  have hnReal : 0 < (n : ℝ) := by exact_mod_cast hn
  have hnNe : (n : ℝ) ≠ 0 := hnReal.ne'
  have hentry :
      relativeBandReferenceEntryRadius n ((n : ℝ) ^ 5 * (50000 * a)) / 2 =
        (n : ℝ) * 4 * a := by
    unfold relativeBandReferenceEntryRadius relativeBandReferenceQuadraticMargin
    field_simp [hnNe]
    ring
  refine ⟨hprofile.1, ?_⟩
  rw [hentry] at hprofile
  have hmul : (n : ℝ) * 4 *
      initializationOuterFeatureMatrixFiberGaussianChordRelativeBandProfileMeshDeviation
        n delta (9 * rho * (n : ℝ)) < (n : ℝ) * 4 * a := by
    exact hprofile.2
  exact lt_of_mul_lt_mul_left hmul (by positivity : 0 ≤ (n : ℝ) * 4)

end

end MMNNTrain
