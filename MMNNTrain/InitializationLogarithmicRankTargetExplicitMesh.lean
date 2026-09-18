import MMNNTrain.InitializationLogarithmicRankMeshCardinality
import MMNNTrain.InitializationLogarithmicRankReferenceFloors

/-!
An explicit compactified mesh calibration for the target-reference relative
tail at the manuscript logarithmic hidden rank.
-/

namespace MMNNTrain

open Filter Topology

noncomputable section

namespace RealTrigPolynomial

/-- Every positive target mean-reference budget has fixed relative-band
parameters and an explicit width-cutoff mesh satisfying that budget
eventually at every positive logarithmic rank exponent. -/
theorem exists_eventually_targetRelativeBandExplicitMeshCalibration_logarithmicRank
    (target : RealTrigPolynomial) {R meshBudget : ℝ} (hR : 0 < R)
    (hmeshBudget : 0 < meshBudget) :
    ∃ delta sigma : ℝ, 0 < delta ∧ delta < 1 ∧ 0 < sigma ∧
      ∀ᶠ n : ℕ in atTop,
        2 / (9 * (logarithmicHiddenRank R n : ℝ) + 2) ≤ delta ∧
        target.centeredTargetL2BasisRepresentativeEnvelope ^ 2 *
            (initializationOuterFeatureMatrixFiberGaussianChordRelativeBandProfileMeshDeviation
              n delta (9 * sigma * (n : ℝ)) +
            initializationOuterFeatureMatrixFiberGaussianChordReferenceAbsTailMeshExcess
              n (logarithmicHiddenRank R n)
              (initializationOuterFeatureMatrixFiberGaussianChordReferenceMeshResolutionChoice
                n (logarithmicHiddenRank R n) (n : ℝ)
                (meshBudget /
                  (4 * target.centeredTargetL2BasisRepresentativeEnvelope ^ 2)))
              (n : ℝ)) ≤ meshBudget := by
  let C := target.centeredTargetL2BasisRepresentativeEnvelope
  have hC : 0 < C := by
    dsimp only [C]
    exact target.centeredTargetL2BasisRepresentativeEnvelope_pos
  have hC2 : 0 < C ^ 2 := sq_pos_of_pos hC
  let a : ℝ := meshBudget / (4 * C ^ 2)
  have ha : 0 < a := by
    dsimp only [a]
    positivity
  let delta : ℝ := min (1 / 2) (9 * meshBudget / (64 * C ^ 2))
  have hdelta : 0 < delta := by
    dsimp only [delta]
    exact lt_min (by norm_num) (by positivity)
  have hdelta_lt_one : delta < 1 := by
    dsimp only [delta]
    exact lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  let sigma : ℝ := meshBudget / (8 * C ^ 2)
  have hsigma : 0 < sigma := by
    dsimp only [sigma]
    positivity
  let c : ℝ := 81 * sigma ^ 2 / 8
  have hc : 0 < c := by
    dsimp only [c]
    positivity
  have hrank : ∀ᶠ n : ℕ in atTop,
      2 / (9 * (logarithmicHiddenRank R n : ℝ) + 2) ≤ delta :=
    eventually_relativeBandRankAdmissible_logarithmicHiddenRank hR hdelta
  have henergy : ∀ᶠ n : ℕ in atTop,
      2 * (logarithmicHiddenRank R n : ℝ) * (n : ℝ) *
        Real.exp (-(3 * (n : ℝ) / 2)) < a / 2 :=
    (tendsto_logarithmicHiddenRank_widthEnergyCharge_zero R).eventually
      (Iio_mem_nhds (half_pos ha))
  have hprofileLim : Tendsto (fun n : ℕ ↦ Real.exp (-(c * (n : ℝ)))) atTop (𝓝 0) :=
    Real.tendsto_exp_neg_atTop_nhds_zero.comp
      (tendsto_natCast_atTop_atTop.const_mul_atTop hc)
  have hprofileExp : ∀ᶠ n : ℕ in atTop,
      Real.exp (-(c * (n : ℝ))) < meshBudget / (32 * C ^ 2) :=
    hprofileLim.eventually (Iio_mem_nhds (by positivity))
  refine ⟨delta, sigma, hdelta, hdelta_lt_one, hsigma, ?_⟩
  filter_upwards [eventually_gt_atTop 0,
    (tendsto_logarithmicHiddenRank_atTop hR).eventually (eventually_ge_atTop 1),
    hrank, henergy, hprofileExp] with n hn hpositiveRank hrank henergy hprofileExp
  have hnPos : 0 < n := Nat.ne_of_gt hn
  have hnNe : (n : ℝ) ≠ 0 := by exact_mod_cast hnPos.ne'
  have hrankPos : 0 < logarithmicHiddenRank R n :=
    lt_of_lt_of_le Nat.zero_lt_one hpositiveRank
  let N := initializationOuterFeatureMatrixFiberGaussianChordReferenceMeshResolutionChoice
    n (logarithmicHiddenRank R n) (n : ℝ) a
  have hmesh : initializationOuterFeatureMatrixFiberGaussianChordReferenceAbsTailMeshExcess
      n (logarithmicHiddenRank R n) N (n : ℝ) < a := by
    dsimp only [N]
    exact initializationOuterFeatureMatrixFiberGaussianChordReferenceAbsTailMeshExcess_lt_of_choice
      hnPos hrankPos (Nat.cast_nonneg _) ha henergy
  have hsum : (∑ _j ∈ (Finset.univ : Finset (Fin n)),
      boundedIntervalSubgaussianVariance 0 4) = (4 : NNReal) * (n : NNReal) := by
    norm_num [boundedIntervalSubgaussianVariance, Finset.sum_const, nsmul_eq_mul]
    ring
  have hlinear : (9 * sigma * (n : ℝ)) / (18 * (n : ℝ)) = sigma / 2 := by
    field_simp
    ring
  have hquadratic : -(9 * sigma * (n : ℝ)) ^ 2 /
      (2 * (↑(∑ _j ∈ (Finset.univ : Finset (Fin n)),
        boundedIntervalSubgaussianVariance 0 4) : ℝ)) = -(c * (n : ℝ)) := by
    rw [hsum]
    dsimp only [c]
    push_cast
    field_simp
    ring
  have hdeltaSmall : 2 * delta / 9 ≤ meshBudget / (32 * C ^ 2) := by
    have hbound : delta ≤ 9 * meshBudget / (64 * C ^ 2) := by
      dsimp only [delta]
      exact min_le_right _ _
    calc
      2 * delta / 9 ≤ 2 * (9 * meshBudget / (64 * C ^ 2)) / 9 := by gcongr
      _ = meshBudget / (32 * C ^ 2) := by ring
  have hsigmaHalf : sigma / 2 = meshBudget / (16 * C ^ 2) := by
    dsimp only [sigma]
    ring
  have hprofile : initializationOuterFeatureMatrixFiberGaussianChordRelativeBandProfileMeshDeviation
      n delta (9 * sigma * (n : ℝ)) < meshBudget / (8 * C ^ 2) := by
    unfold initializationOuterFeatureMatrixFiberGaussianChordRelativeBandProfileMeshDeviation
    rw [hlinear, hquadratic, hsigmaHalf]
    have hsixteenth : meshBudget / (16 * C ^ 2) =
        2 * (meshBudget / (32 * C ^ 2)) := by ring
    have heighth : meshBudget / (8 * C ^ 2) =
        4 * (meshBudget / (32 * C ^ 2)) := by ring
    rw [hsixteenth, heighth]
    nlinarith
  have hcombined :
      initializationOuterFeatureMatrixFiberGaussianChordRelativeBandProfileMeshDeviation
        n delta (9 * sigma * (n : ℝ)) +
      initializationOuterFeatureMatrixFiberGaussianChordReferenceAbsTailMeshExcess
        n (logarithmicHiddenRank R n) N (n : ℝ) < meshBudget / C ^ 2 := by
    calc
      initializationOuterFeatureMatrixFiberGaussianChordRelativeBandProfileMeshDeviation
          n delta (9 * sigma * (n : ℝ)) +
        initializationOuterFeatureMatrixFiberGaussianChordReferenceAbsTailMeshExcess
          n (logarithmicHiddenRank R n) N (n : ℝ) <
          meshBudget / (8 * C ^ 2) + meshBudget / (4 * C ^ 2) := by gcongr
      _ = 3 * meshBudget / (8 * C ^ 2) := by ring
      _ < meshBudget / C ^ 2 := by
        rw [show 3 * meshBudget / (8 * C ^ 2) =
          (3 * meshBudget / 8) / C ^ 2 by ring]
        apply (div_lt_div_iff_of_pos_right hC2).mpr
        nlinarith
  have hbudget : C ^ 2 *
      (initializationOuterFeatureMatrixFiberGaussianChordRelativeBandProfileMeshDeviation
          n delta (9 * sigma * (n : ℝ)) +
        initializationOuterFeatureMatrixFiberGaussianChordReferenceAbsTailMeshExcess
          n (logarithmicHiddenRank R n) N (n : ℝ)) ≤ meshBudget := by
    apply le_of_lt
    calc
      C ^ 2 *
          (initializationOuterFeatureMatrixFiberGaussianChordRelativeBandProfileMeshDeviation
              n delta (9 * sigma * (n : ℝ)) +
            initializationOuterFeatureMatrixFiberGaussianChordReferenceAbsTailMeshExcess
              n (logarithmicHiddenRank R n) N (n : ℝ)) <
          C ^ 2 * (meshBudget / C ^ 2) := mul_lt_mul_of_pos_left hcombined hC2
      _ = meshBudget := by field_simp [hC.ne']
  refine ⟨hrank, ?_⟩
  simpa only [C, N, a] using hbudget

/-- Positive centered target energy supplies a cofinal determinant floor and
the explicit relative-band mesh data needed by its target-reference tail. -/
theorem exists_eventually_targetReferenceRelativeBandExplicitMeshData_logarithmicRank
    (target : RealTrigPolynomial) {R meshBudget : ℝ} (hR : 0 < R)
    (henergy : 0 < target.centeredTargetL2Energy) (hmeshBudget : 0 < meshBudget) :
    ∃ d delta sigma : ℝ, 0 < d ∧ 0 < delta ∧ delta < 1 ∧ 0 < sigma ∧
      ∀ᶠ n : ℕ in atTop,
        d ≤ (initializationOuterFeatureMatrixFiberTargetBasisTestPopulationReference
          target n (logarithmicHiddenRank R n)).det ∧
        2 / (9 * (logarithmicHiddenRank R n : ℝ) + 2) ≤ delta ∧
        target.centeredTargetL2BasisRepresentativeEnvelope ^ 2 *
            (initializationOuterFeatureMatrixFiberGaussianChordRelativeBandProfileMeshDeviation
              n delta (9 * sigma * (n : ℝ)) +
            initializationOuterFeatureMatrixFiberGaussianChordReferenceAbsTailMeshExcess
              n (logarithmicHiddenRank R n)
              (initializationOuterFeatureMatrixFiberGaussianChordReferenceMeshResolutionChoice
                n (logarithmicHiddenRank R n) (n : ℝ)
                (meshBudget /
                  (4 * target.centeredTargetL2BasisRepresentativeEnvelope ^ 2)))
              (n : ℝ)) ≤ meshBudget := by
  obtain ⟨d, hd, hdet⟩ :=
    exists_pos_eventually_targetBasisTestPopulationReference_det_lower_logarithmicRank
      target hR henergy
  obtain ⟨delta, sigma, hdelta, hdelta_lt_one, hsigma, hmesh⟩ :=
    exists_eventually_targetRelativeBandExplicitMeshCalibration_logarithmicRank
      target hR hmeshBudget
  refine ⟨d, delta, sigma, hd, hdelta, hdelta_lt_one, hsigma, ?_⟩
  filter_upwards [hdet, hmesh] with n hdet hmesh
  exact ⟨hdet, hmesh.1, hmesh.2⟩

/-- The literal target-reference relative-band failure charge, including its
centered target-test and all-hidden-row-energy summands, has every fixed
inverse-logarithmic rate at the explicit manuscript mesh. -/
theorem eventually_four_mul_targetReferenceRelativeBandFailureCharge_lt
    (target : RealTrigPolynomial) {R a delta rho epsilon D : ℝ} (hR : 2 ≤ R)
    (ha : 0 < a) (hdelta : 0 < delta) (hdelta_lt_one : delta < 1)
    (hrho : 0 < rho) (hepsilon : 0 < epsilon) (hD : 0 ≤ D) :
    ∀ᶠ n : ℕ in atTop,
      4 *
          (8 * Real.exp (-epsilon ^ 2 /
            (2 * (target.centeredTargetL2BasisRepresentativeEnvelope ^ 4 / (n : ℝ)))) +
          (((initializationOuterFeatureMatrixFiberGaussianChordReferenceMeshResolutionChoice
            n (logarithmicHiddenRank R n) (n : ℝ) a + 1 : ℕ) : ℝ) ^ 2 *
              initializationOuterFeatureMatrixFiberGaussianChordRelativeBandReferenceTailRankCharge
                n (logarithmicHiddenRank R n) delta (9 * rho * (n : ℝ)) +
            2 * (logarithmicHiddenRank R n : ℝ) * (n : ℝ) *
              Real.exp (-(3 * (n : ℝ) / 2)))) <
        logarithmicTailTolerance n D := by
  let C := target.centeredTargetL2BasisRepresentativeEnvelope
  have hC : 0 < C := by
    dsimp only [C]
    exact target.centeredTargetL2BasisRepresentativeEnvelope_pos
  let c : ℝ := epsilon ^ 2 / (2 * C ^ 4)
  have hc : 0 < c := by
    dsimp only [c]
    positivity
  have hDsucc : 0 ≤ D + 1 := by linarith
  have hreference :=
    eventually_four_mul_logarithmicRankMesh_gridSquared_mul_relativeBandReferenceCharge_lt
      hR ha hdelta hdelta_lt_one hrho hDsucc
  have hcenterRate := eventually_natCast_pow_mul_exp_neg_mul_lt_logarithmicTailTolerance
    32 c (D + 1) 0 (by norm_num) hc hDsucc
  have henergy := eventually_const_mul_logarithmicHiddenRank_widthEnergyCharge_lt
    R 4 (D + 1) (by norm_num) hDsucc
  have hscale := eventually_const_mul_logarithmicTailTolerance_succ_lt 4 D (by norm_num)
  filter_upwards [eventually_gt_atTop 0, hreference, hcenterRate, henergy, hscale]
    with n hn hreference hcenterRate henergy hscale
  have hnNe : (n : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hn)
  have hCpow : C ^ 4 ≠ 0 := pow_ne_zero _ hC.ne'
  have hcenterExponent :
      -epsilon ^ 2 / (2 * (C ^ 4 / (n : ℝ))) = -(c * (n : ℝ)) := by
    dsimp only [c]
    field_simp
  have hcenter : 4 * (8 * Real.exp (-epsilon ^ 2 /
      (2 * (C ^ 4 / (n : ℝ)))) ) < logarithmicTailTolerance n (D + 1) := by
    rw [hcenterExponent]
    simpa only [pow_zero, one_mul] using hcenterRate
  dsimp only [C] at hcenter
  nlinarith

/-- In the positive-centered-energy branch, the implemented relative-band
determinant tail has every fixed inverse-logarithmic failure rate at the
literal logarithmic hidden-rank schedule. -/
theorem exists_eventually_targetReferenceDetLowerTail_logarithmicRank
    (target : RealTrigPolynomial) {R meshBudget epsilon D : ℝ} (hR : 2 ≤ R)
    (henergy : 0 < target.centeredTargetL2Energy) (hmeshBudget : 0 < meshBudget)
    (hepsilon : 0 < epsilon) (hD : 0 ≤ D) :
    ∃ d delta sigma : ℝ, 0 < d ∧ 0 < delta ∧ delta < 1 ∧ 0 < sigma ∧
      ∀ᶠ n : ℕ in atTop,
        (initializationProbabilitySpace n (logarithmicHiddenRank R n) :
          Measure (InitializationCoordinate n (logarithmicHiddenRank R n) → ℝ)).real
          (initializationOuterFeatureMatrixFiberTargetBasisTestReferenceDetLowerEvent
            target n (logarithmicHiddenRank R n)
            (d - finiteTwoDeterminantEntrywiseLoss
              (initializationOuterFeatureMatrixFiberTargetBasisTestPopulationReference
                target n (logarithmicHiddenRank R n))
              (epsilon + meshBudget)))ᶜ < logarithmicTailTolerance n D := by
  have hRpos : 0 < R := lt_of_lt_of_le (by norm_num) hR
  obtain ⟨d, delta, sigma, hd, hdelta, hdelta_lt_one, hsigma, hdata⟩ :=
    exists_eventually_targetReferenceRelativeBandExplicitMeshData_logarithmicRank
      target hRpos henergy hmeshBudget
  let C := target.centeredTargetL2BasisRepresentativeEnvelope
  let a : ℝ := meshBudget / (4 * C ^ 2)
  have ha : 0 < a := by
    dsimp only [a, C]
    positivity
  have hrate := eventually_four_mul_targetReferenceRelativeBandFailureCharge_lt
    target hR ha hdelta hdelta_lt_one hsigma hepsilon hD
  refine ⟨d, delta, sigma, hd, hdelta, hdelta_lt_one, hsigma, ?_⟩
  filter_upwards [eventually_ge_atTop 1,
    (tendsto_logarithmicHiddenRank_atTop hRpos).eventually (eventually_ge_atTop 1),
    hdata, hrate] with n hn hpositiveRank hdata hrate
  have hnPos : 0 < n := lt_of_lt_of_le Nat.zero_lt_one hn
  have hnNe : n ≠ 0 := Nat.ne_of_gt hnPos
  have hrPos : 0 < logarithmicHiddenRank R n :=
    lt_of_lt_of_le Nat.zero_lt_one hpositiveRank
  let N := initializationOuterFeatureMatrixFiberGaussianChordReferenceMeshResolutionChoice
    n (logarithmicHiddenRank R n) (n : ℝ) a
  have hN : 0 < N := by
    dsimp only [N]
    exact initializationOuterFeatureMatrixFiberGaussianChordReferenceMeshResolutionChoice_pos
      n (logarithmicHiddenRank R n) (n : ℝ) a
  have htail := measureReal_targetBasisTestReferenceDetLowerEvent_compl_le_relativeBand
    (0 : Fin n) hnNe hrPos hN target delta (9 * sigma * (n : ℝ)) (n : ℝ)
      epsilon meshBudget d hdelta.le hdelta_lt_one hdata.2.1 (by positivity)
      (Nat.cast_nonneg _) hepsilon.le hdata.2.2 hdata.1
  have hcharge :
      8 * Real.exp (-epsilon ^ 2 /
        (2 * ∑ _k : Fin n, boundedIntervalSubgaussianVariance
          (-target.outerFeatureMatrixFiberTargetBasisTestGramEntryEnvelope n)
          (target.outerFeatureMatrixFiberTargetBasisTestGramEntryEnvelope n))) +
        (((N + 1 : ℕ) : ℝ) ^ 2 *
            initializationOuterFeatureMatrixFiberGaussianChordRelativeBandReferenceTailRankCharge
              n (logarithmicHiddenRank R n) delta (9 * sigma * (n : ℝ)) +
          2 * (logarithmicHiddenRank R n : ℝ) * (n : ℝ) *
            Real.exp (-(3 * (n : ℝ) / 2))) < logarithmicTailTolerance n D := by
    have hvariance :
        (↑(∑ _k : Fin n, boundedIntervalSubgaussianVariance
          (-target.outerFeatureMatrixFiberTargetBasisTestGramEntryEnvelope n)
          (target.outerFeatureMatrixFiberTargetBasisTestGramEntryEnvelope n)) : ℝ) =
          C ^ 4 / (n : ℝ) := by
      simpa only [C, NNReal.coe_sum] using targetBasisTestGramEntry_varianceSum_eq target hnNe
    have hnonneg : 0 ≤
        8 * Real.exp (-epsilon ^ 2 /
          (2 * ∑ _k : Fin n, boundedIntervalSubgaussianVariance
            (-target.outerFeatureMatrixFiberTargetBasisTestGramEntryEnvelope n)
            (target.outerFeatureMatrixFiberTargetBasisTestGramEntryEnvelope n))) +
          (((N + 1 : ℕ) : ℝ) ^ 2 *
              initializationOuterFeatureMatrixFiberGaussianChordRelativeBandReferenceTailRankCharge
                n (logarithmicHiddenRank R n) delta (9 * sigma * (n : ℝ)) +
            2 * (logarithmicHiddenRank R n : ℝ) * (n : ℝ) *
              Real.exp (-(3 * (n : ℝ) / 2))) := by
      unfold initializationOuterFeatureMatrixFiberGaussianChordRelativeBandReferenceTailRankCharge
      positivity
    have hscaled : 4 *
        (8 * Real.exp (-epsilon ^ 2 /
          (2 * ∑ _k : Fin n, boundedIntervalSubgaussianVariance
            (-target.outerFeatureMatrixFiberTargetBasisTestGramEntryEnvelope n)
            (target.outerFeatureMatrixFiberTargetBasisTestGramEntryEnvelope n))) +
          (((N + 1 : ℕ) : ℝ) ^ 2 *
              initializationOuterFeatureMatrixFiberGaussianChordRelativeBandReferenceTailRankCharge
                n (logarithmicHiddenRank R n) delta (9 * sigma * (n : ℝ)) +
            2 * (logarithmicHiddenRank R n : ℝ) * (n : ℝ) *
              Real.exp (-(3 * (n : ℝ) / 2)))) < logarithmicTailTolerance n D := by
      rw [hvariance]
      dsimp only [N, a, C] at hrate ⊢
      exact hrate
    nlinarith
  exact htail.trans_lt hcharge

end RealTrigPolynomial

end

end MMNNTrain
