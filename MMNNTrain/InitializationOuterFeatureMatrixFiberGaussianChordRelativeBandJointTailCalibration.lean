import MMNNTrain.InitializationOuterFeatureMatrixFiberGaussianChordRelativeBandProfileMeshCalibration
import MMNNTrain.InitializationOuterFeatureMatrixFiberTargetBasisTestCenteredTailWidthCalibration

/-!
One common width for the relative-band profile/rank and centered target-test tails.
-/

namespace MMNNTrain

open Filter MeasureTheory ProbabilityTheory Set Topology

noncomputable section

/-- A common width, rank, relative-band scale, and profile tolerance make the
profile mesh deviation, rank charge, and centered target-test charge small. -/
theorem exists_relativeBandReferenceTail_joint_tail_calibration
    (target : RealTrigPolynomial) {profileBudget rankBudget centeredBudget epsilon : ℝ}
    (hprofileBudget : 0 < profileBudget) (hrankBudget : 0 < rankBudget)
    (hcenteredBudget : 0 < centeredBudget) (hepsilon : 0 < epsilon) :
    ∃ n r : ℕ, 5 ≤ n ∧ 0 < r ∧ ∃ delta eta : ℝ,
      0 < delta ∧ delta < 1 ∧ 2 / (9 * (r : ℝ) + 2) ≤ delta ∧ 0 ≤ eta ∧
      initializationOuterFeatureMatrixFiberGaussianChordRelativeBandProfileMeshDeviation
        n delta eta < profileBudget ∧
      initializationOuterFeatureMatrixFiberGaussianChordRelativeBandReferenceTailRankCharge
        n r delta eta < rankBudget ∧
      8 * Real.exp (-epsilon ^ 2 /
        (2 * (target.centeredTargetL2BasisRepresentativeEnvelope ^ 4 / (n : ℝ)))) <
        centeredBudget := by
  let delta : ℝ := min (1 / 2) (9 * profileBudget / 8)
  have hdelta : 0 < delta := by
    dsimp only [delta]
    exact lt_min (by norm_num) (by positivity)
  have hdelta_lt_one : delta < 1 := by
    dsimp only [delta]
    exact lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  obtain ⟨r, hr, hdelta_rank, hrank⟩ :=
    exists_uniformFixedBlockGaussianChordRelativeBand_rank_calibration
      hdelta hdelta_lt_one (half_pos hrankBudget)
  let rho : ℝ := profileBudget / 2
  have hrho : 0 < rho := half_pos hprofileBudget
  let c : ℝ := 81 * rho ^ 2 / 8
  have hc : 0 < c := by
    dsimp only [c]
    positivity
  let C := target.centeredTargetL2BasisRepresentativeEnvelope
  have hC : 0 < C := by
    dsimp only [C]
    exact target.centeredTargetL2BasisRepresentativeEnvelope_pos
  let a : ℝ := epsilon ^ 2 / (2 * C ^ 4)
  have ha : 0 < a := by
    dsimp only [a]
    positivity
  have hprofileLim : Filter.Tendsto (fun n : ℕ ↦ Real.exp (-(c * (n : ℝ))))
      Filter.atTop (𝓝 0) :=
    Real.tendsto_exp_neg_atTop_nhds_zero.comp
      (tendsto_natCast_atTop_atTop.const_mul_atTop hc)
  have hcenteredLim : Filter.Tendsto (fun n : ℕ ↦
      8 * Real.exp (-(a * (n : ℝ)))) Filter.atTop (𝓝 0) := by
    have hraw : Filter.Tendsto (fun n : ℕ ↦ Real.exp (-(a * (n : ℝ))))
        Filter.atTop (𝓝 0) :=
      Real.tendsto_exp_neg_atTop_nhds_zero.comp
        (tendsto_natCast_atTop_atTop.const_mul_atTop ha)
    simpa only [mul_zero] using
      (tendsto_const_nhds.mul hraw : Filter.Tendsto (fun n : ℕ ↦
        (8 : ℝ) * Real.exp (-(a * (n : ℝ)))) Filter.atTop (𝓝 ((8 : ℝ) * 0)))
  have hprofileSmall : ∀ᶠ n : ℕ in Filter.atTop,
      Real.exp (-(c * (n : ℝ))) < min (rho / 2) (rankBudget / 4) :=
    hprofileLim.eventually
      (eventually_lt_nhds (lt_min (half_pos hrho) (by positivity)))
  have hcenteredSmall : ∀ᶠ n : ℕ in Filter.atTop,
      8 * Real.exp (-(a * (n : ℝ))) < centeredBudget :=
    hcenteredLim.eventually (Iio_mem_nhds hcenteredBudget)
  obtain ⟨n, ⟨hn, hprofileSmall⟩, hcenteredSmall⟩ :=
    ((eventually_ge_atTop 5).and hprofileSmall).and hcenteredSmall |>.exists
  let eta : ℝ := 9 * rho * (n : ℝ)
  have hnNat : 0 < n := lt_of_lt_of_le (by norm_num) hn
  have hnReal : 0 < (n : ℝ) := by exact_mod_cast hnNat
  have heta : 0 ≤ eta := by
    dsimp only [eta]
    positivity
  have hsum : (∑ _j : Fin n,
      boundedIntervalSubgaussianVariance 0 4) = (4 : NNReal) * (n : NNReal) := by
    norm_num [boundedIntervalSubgaussianVariance, Finset.sum_const, nsmul_eq_mul]
    ring
  have hlinear : eta / (18 * (n : ℝ)) = rho / 2 := by
    dsimp only [eta]
    field_simp
    ring
  have hquadratic : eta ^ 2 / (2 * (↑(∑ _j : Fin n,
      boundedIntervalSubgaussianVariance 0 4) : ℝ)) = c * (n : ℝ) := by
    rw [hsum]
    dsimp only [eta, c]
    push_cast
    field_simp
    ring
  have hquadratic_neg : -eta ^ 2 / (2 * (↑(∑ _j : Fin n,
      boundedIntervalSubgaussianVariance 0 4) : ℝ)) = -(c * (n : ℝ)) := by
    rw [show -eta ^ 2 / (2 * (↑(∑ _j : Fin n,
      boundedIntervalSubgaussianVariance 0 4) : ℝ)) =
      -(eta ^ 2 / (2 * (↑(∑ _j : Fin n,
        boundedIntervalSubgaussianVariance 0 4) : ℝ))) by ring]
    rw [hquadratic]
  have hprofile : eta / (18 * (n : ℝ)) +
      Real.exp (-eta ^ 2 / (2 * ∑ _j : Fin n,
        boundedIntervalSubgaussianVariance 0 4)) < rho := by
    rw [hlinear, hquadratic_neg]
    calc
      rho / 2 + Real.exp (-(c * (n : ℝ))) < rho / 2 + rho / 2 := by
        gcongr
        exact hprofileSmall.trans_le (min_le_left _ _)
      _ = rho := by ring
  have htail : 2 * Real.exp (-eta ^ 2 / (2 * ∑ _j : Fin n,
      boundedIntervalSubgaussianVariance 0 4)) < rankBudget / 2 := by
    rw [hquadratic_neg]
    nlinarith [hprofileSmall.trans_le (min_le_right _ _)]
  have hdelta_small : 2 * delta / 9 < profileBudget / 2 := by
    have hbound : delta ≤ 9 * profileBudget / 8 := by
      dsimp only [delta]
      exact min_le_right _ _
    calc
      2 * delta / 9 ≤ 2 * (9 * profileBudget / 8) / 9 := by gcongr
      _ = profileBudget / 4 := by ring
      _ < profileBudget / 2 := by linarith
  have hcentered :
      8 * Real.exp (-epsilon ^ 2 / (2 * (C ^ 4 / (n : ℝ)))) < centeredBudget := by
    have hnReal' : (n : ℝ) ≠ 0 := ne_of_gt hnReal
    have hCpow : C ^ 4 ≠ 0 := pow_ne_zero _ hC.ne'
    have hexponent :
        -epsilon ^ 2 / (2 * (C ^ 4 / (n : ℝ))) = -(a * (n : ℝ)) := by
      dsimp only [a]
      field_simp
    rw [hexponent]
    exact hcenteredSmall
  dsimp only [rho] at hprofile
  refine ⟨n, r, hn, hr, delta, eta, hdelta, hdelta_lt_one, hdelta_rank, heta, ?_, ?_, ?_⟩
  · unfold initializationOuterFeatureMatrixFiberGaussianChordRelativeBandProfileMeshDeviation
    linarith
  · unfold initializationOuterFeatureMatrixFiberGaussianChordRelativeBandReferenceTailRankCharge
    linarith
  · simpa only [C] using hcentered

end

end MMNNTrain
