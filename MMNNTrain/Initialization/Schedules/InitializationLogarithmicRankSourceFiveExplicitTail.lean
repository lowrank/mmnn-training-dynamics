import MMNNTrain.Initialization.Schedules.InitializationLogarithmicRankSourceFiveExplicitMesh
import MMNNTrain.Initialization.Covariance.InitializationTrigonometricFiveDiagonalHoeffdingDecay
import MMNNTrain.Initialization.Covariance.InitializationTrigonometricFiveGramMarginTailBridge

/-!
The source five-row determinant tail at the manuscript logarithmic hidden
rank.  Unlike the older existential mesh wrapper, this module keeps the
explicit width cutoff `tau = n`; its all-hidden-row charge is then directly
controlled by the logarithmic-rank scalar estimates.
-/

namespace MMNNTrain

open Filter MeasureTheory Topology

noncomputable section

namespace RealTrigPolynomial

/-- At arbitrary positive width and hidden rank, an explicit width-cutoff
mesh gives the five-row determinant tail with no auxiliary failure budget. -/
theorem sourceTrigonometricFiveRowGramDetEvent_compl_measureReal_le_explicitWidthCutoff
    {n r N : ℕ} {d delta eta : ℝ} (hn : n ≠ 0) (hr : 0 < r) (hN : 0 < N)
    (hd : 0 < d) (hpopulation : (n : ℝ) ^ 5 * d ≤
      (initializationOuterFeatureMatrixFiberFivePopulationReference n r).det)
    (hdelta : 0 < delta) (hdelta_lt_one : delta < 1)
    (hdelta_rank : 2 / (9 * (r : ℝ) + 2) ≤ delta) (heta : 0 ≤ eta)
    (hmesh : ∀ i j : Fin 5, (n : ℝ) * 4 *
      (initializationOuterFeatureMatrixFiberGaussianChordRelativeBandProfileMeshDeviation
          n delta eta +
        initializationOuterFeatureMatrixFiberGaussianChordReferenceAbsTailMeshExcess n r N
          (n : ℝ)) < relativeBandReferenceEntryRadius n ((n : ℝ) ^ 5 * d)) :
    ((initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).map
      (nonAmplitudeEnvironmentTuple n r)).real
      (sourceTrigonometricFiveOutputAnalysisRowGramDetEvent (n := n) (r := r)
        ((d / 2500) ^ 5))ᶜ ≤
      50 * Real.exp (-((n : ℝ) * d / 12500) ^ 2 /
        (2 * ∑ _k : Fin n, boundedIntervalSubgaussianVariance (-1) 1)) +
        (((N + 1 : ℕ) : ℝ) ^ 2 *
            initializationOuterFeatureMatrixFiberGaussianChordRelativeBandReferenceTailRankCharge
              n r delta eta +
          2 * (r : ℝ) * (n : ℝ) * Real.exp (-(3 * (n : ℝ) / 2))) := by
  have hnPos : 0 < n := Nat.pos_of_ne_zero hn
  have hnReal : 0 < (n : ℝ) := by exact_mod_cast hnPos
  have hnReal_ne : (n : ℝ) ≠ 0 := hnReal.ne'
  let gamma : ℝ := relativeBandReferenceQuadraticMargin n ((n : ℝ) ^ 5 * d) / 2
  let epsilon : ℝ := (n : ℝ) * d / 12500
  have hepsilon : 0 ≤ epsilon := by
    dsimp only [epsilon]
    positivity
  have hmargin_eq : gamma - 5 * epsilon = (n : ℝ) * d / 2500 := by
    dsimp only [gamma, epsilon]
    unfold relativeBandReferenceQuadraticMargin
    field_simp [hnReal_ne]
    ring
  have hmargin : 0 ≤ gamma - 5 * epsilon := by
    rw [hmargin_eq]
    positivity
  have hzeroFin : Fin n := ⟨0, hnPos⟩
  have hfinite := relativeBandReferenceTail_fiveGramMargin_measureReal_le_explicitMargin
    hzeroFin hn hr hN delta eta (n : ℝ) hdelta.le hdelta_lt_one hdelta_rank heta
    (Nat.cast_nonneg _) (show 0 ≤ (n : ℝ) ^ 5 * d by positivity) hpopulation hmesh hepsilon
  have hsource :=
    sourceTrigonometricFiveRowGramDetEvent_compl_measureReal_le_finiteFiveGramMarginBad
      (r := r) hn hmargin
  have hthreshold_eq : (gamma - 5 * epsilon) ^ 5 / (n : ℝ) ^ 5 = (d / 2500) ^ 5 := by
    rw [hmargin_eq]
    field_simp [hnReal_ne]
  rw [hthreshold_eq] at hsource
  calc
    ((initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).map
        (nonAmplitudeEnvironmentTuple n r)).real
        (sourceTrigonometricFiveOutputAnalysisRowGramDetEvent (n := n) (r := r)
          ((d / 2500) ^ 5))ᶜ ≤
        (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).real
          (finiteFiveGramQuadraticMarginBadEvent
            (initializationOuterFeatureMatrixFiberFiveNormalizedRowGramMatrix (n := n) (r := r))
            gamma epsilon) := hsource
    _ ≤ 50 * Real.exp (-epsilon ^ 2 /
          (2 * ∑ _k : Fin n, boundedIntervalSubgaussianVariance (-1) 1)) +
          (((N + 1 : ℕ) : ℝ) ^ 2 *
              initializationOuterFeatureMatrixFiberGaussianChordRelativeBandReferenceTailRankCharge
                n r delta eta +
            2 * (r : ℝ) * (n : ℝ) * Real.exp (-(3 * (n : ℝ) / 2))) := by
      simpa only [gamma, epsilon] using hfinite
    _ = 50 * Real.exp (-((n : ℝ) * d / 12500) ^ 2 /
          (2 * ∑ _k : Fin n, boundedIntervalSubgaussianVariance (-1) 1)) +
          (((N + 1 : ℕ) : ℝ) ^ 2 *
              initializationOuterFeatureMatrixFiberGaussianChordRelativeBandReferenceTailRankCharge
                n r delta eta +
            2 * (r : ℝ) * (n : ℝ) * Real.exp (-(3 * (n : ℝ) / 2))) := by
      rfl

/-- The three literal source five-row charges at the explicit width-cutoff
mesh have every fixed inverse-logarithmic rate. -/
theorem eventually_sourceFiveRelativeBandExplicitWidthCutoffCharge_lt
    {R d delta rho D : ℝ} (hR : 2 ≤ R) (hd : 0 < d) (hdelta : 0 < delta)
    (hdelta_lt_one : delta < 1) (hrho : 0 < rho) (hD : 0 ≤ D) :
    ∀ᶠ n : ℕ in atTop,
      50 * Real.exp (-((n : ℝ) * d / 12500) ^ 2 /
        (2 * ∑ _k : Fin n, boundedIntervalSubgaussianVariance (-1) 1)) +
        (((initializationOuterFeatureMatrixFiberGaussianChordReferenceMeshResolutionChoice
          n (logarithmicHiddenRank R n) (n : ℝ) (d / 100000) + 1 : ℕ) : ℝ) ^ 2 *
            initializationOuterFeatureMatrixFiberGaussianChordRelativeBandReferenceTailRankCharge
              n (logarithmicHiddenRank R n) delta (9 * rho * (n : ℝ)) +
          2 * (logarithmicHiddenRank R n : ℝ) * (n : ℝ) *
            Real.exp (-(3 * (n : ℝ) / 2))) < logarithmicTailTolerance n D := by
  have hDsucc : 0 ≤ D + 1 := by linarith
  have hmeshRate :=
    eventually_four_mul_logarithmicRankMesh_gridSquared_mul_relativeBandReferenceCharge_lt
      hR (show 0 < d / 100000 by positivity) hdelta hdelta_lt_one hrho hDsucc
  have hhoeffding :=
    eventually_two_mul_diagonal_trigonometricFiveHoeffdingCharge_lt_logarithmicTailTolerance
      hd hDsucc
  have henergy := eventually_const_mul_logarithmicHiddenRank_widthEnergyCharge_lt
    R 4 (D + 1) (by norm_num) hDsucc
  have hscale := eventually_const_mul_logarithmicTailTolerance_succ_lt 4 D (by norm_num)
  filter_upwards [hmeshRate, hhoeffding, henergy, hscale] with n hmeshRate hhoeffding
    henergy hscale
  have hnonneg : 0 ≤
      50 * Real.exp (-((n : ℝ) * d / 12500) ^ 2 /
        (2 * ∑ _k : Fin n, boundedIntervalSubgaussianVariance (-1) 1)) +
        (((initializationOuterFeatureMatrixFiberGaussianChordReferenceMeshResolutionChoice
          n (logarithmicHiddenRank R n) (n : ℝ) (d / 100000) + 1 : ℕ) : ℝ) ^ 2 *
            initializationOuterFeatureMatrixFiberGaussianChordRelativeBandReferenceTailRankCharge
              n (logarithmicHiddenRank R n) delta (9 * rho * (n : ℝ)) +
          2 * (logarithmicHiddenRank R n : ℝ) * (n : ℝ) *
            Real.exp (-(3 * (n : ℝ) / 2))) := by
    have hcharge : 0 ≤
        initializationOuterFeatureMatrixFiberGaussianChordRelativeBandReferenceTailRankCharge
          n (logarithmicHiddenRank R n) delta (9 * rho * (n : ℝ)) := by
      unfold initializationOuterFeatureMatrixFiberGaussianChordRelativeBandReferenceTailRankCharge
      exact add_nonneg
        (uniformFixedBlockGaussianChordRelativeBandUniversalCharge_nonneg _ _)
        (by positivity)
    positivity
  nlinarith

/-- In the positive-rank manuscript schedule, a fixed normalized source floor
supplies a five-row determinant tail below every inverse-logarithmic budget. -/
theorem exists_pos_eventually_sourceTrigonometricFiveRowGramDetEvent_compl_lt_logarithmicRank
    {R D : ℝ} (hR : 2 ≤ R) (hD : 0 ≤ D) :
    ∃ d : ℝ, 0 < d ∧ ∀ᶠ n : ℕ in atTop,
      ((initializationProbabilitySpace n (logarithmicHiddenRank R n) :
        Measure (InitializationCoordinate n (logarithmicHiddenRank R n) → ℝ)).map
        (nonAmplitudeEnvironmentTuple n (logarithmicHiddenRank R n))).real
        (sourceTrigonometricFiveOutputAnalysisRowGramDetEvent (n := n)
          (r := logarithmicHiddenRank R n) ((d / 2500) ^ 5))ᶜ <
          logarithmicTailTolerance n D := by
  have hRpos : 0 < R := lt_of_lt_of_le (by norm_num) hR
  obtain ⟨d, delta, rho, hd, hdelta, hdelta_lt_one, hrho, hdata⟩ :=
    exists_eventually_sourceFiveRelativeBandExplicitMeshData_logarithmicRank hRpos
  have hrate := eventually_sourceFiveRelativeBandExplicitWidthCutoffCharge_lt
    hR hd hdelta hdelta_lt_one hrho hD
  refine ⟨d, hd, ?_⟩
  filter_upwards [eventually_ge_atTop 1,
    (tendsto_logarithmicHiddenRank_atTop hRpos).eventually (eventually_ge_atTop 1),
    hdata, hrate] with n hn hpositiveRank hdata hrate
  have hnPos : 0 < n := lt_of_lt_of_le Nat.zero_lt_one hn
  have hnNe : n ≠ 0 := Nat.ne_of_gt hnPos
  have hrPos : 0 < logarithmicHiddenRank R n :=
    lt_of_lt_of_le Nat.zero_lt_one hpositiveRank
  let N := initializationOuterFeatureMatrixFiberGaussianChordReferenceMeshResolutionChoice
    n (logarithmicHiddenRank R n) (n : ℝ) (d / 100000)
  have hN : 0 < N := by
    dsimp only [N]
    exact initializationOuterFeatureMatrixFiberGaussianChordReferenceMeshResolutionChoice_pos
      n (logarithmicHiddenRank R n) (n : ℝ) (d / 100000)
  have htail := sourceTrigonometricFiveRowGramDetEvent_compl_measureReal_le_explicitWidthCutoff
    (eta := 9 * rho * (n : ℝ))
    hnNe hrPos hN hd hdata.1 hdelta hdelta_lt_one hdata.2.1 (by positivity) (by
      intro i j
      exact hdata.2.2)
  have htail' :
      ((initializationProbabilitySpace n (logarithmicHiddenRank R n) :
        Measure (InitializationCoordinate n (logarithmicHiddenRank R n) → ℝ)).map
        (nonAmplitudeEnvironmentTuple n (logarithmicHiddenRank R n))).real
        (sourceTrigonometricFiveOutputAnalysisRowGramDetEvent (n := n)
          (r := logarithmicHiddenRank R n) ((d / 2500) ^ 5))ᶜ ≤
        50 * Real.exp (-((n : ℝ) * d / 12500) ^ 2 /
          (2 * ∑ _k : Fin n, boundedIntervalSubgaussianVariance (-1) 1)) +
          (((N + 1 : ℕ) : ℝ) ^ 2 *
              initializationOuterFeatureMatrixFiberGaussianChordRelativeBandReferenceTailRankCharge
                n (logarithmicHiddenRank R n) delta (9 * rho * (n : ℝ)) +
            2 * (logarithmicHiddenRank R n : ℝ) * (n : ℝ) *
              Real.exp (-(3 * (n : ℝ) / 2))) := by
    simpa only [N] using htail
  exact htail'.trans_lt hrate

end RealTrigPolynomial

end

end MMNNTrain
