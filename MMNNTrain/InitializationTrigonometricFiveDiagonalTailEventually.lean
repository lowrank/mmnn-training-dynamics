import MMNNTrain.InitializationOuterFeatureMatrixFiberGaussianChordDiagonalMeshTailRate
import MMNNTrain.InitializationOuterFeatureMatrixFiberGaussianChordReferenceFiveTestLimitStrict
import MMNNTrain.InitializationOuterFeatureMatrixFiberGaussianChordRelativeBandExplicitMargin
import MMNNTrain.InitializationTrigonometricFiveDiagonalHoeffdingDecay
import MMNNTrain.InitializationTrigonometricFiveGramMarginTailBridge

/-!
An eventual diagonal probability tail for the trigonometric five-row Gram.

The strict limiting normalized determinant supplies a fixed floor.  At that
floor, the explicit relative-band margin has a linear-in-width covariance
tolerance, so the entrywise Hoeffding term and the already calibrated
compactified mesh charge both vanish.  This removes the former opaque
five-row determinant-event complement from the initialization ledger.
-/

namespace MMNNTrain

open Filter MeasureTheory Topology

noncomputable section

namespace RealTrigPolynomial

/-- At one diagonal width, the five-row determinant-event complement is
bounded by its entrywise Hoeffding charge plus the literal relative-band
hidden-energy failure. -/
theorem
    sourceTrigonometricFiveRowGramDetEvent_compl_measureReal_le_hoeffding_add_relativeBandFailure
    (target : RealTrigPolynomial) {t N : ℕ} {d delta eta failureBudget : ℝ}
    (hd : 0 < d) (ht : 5 ≤ t)
    (hpopulation : (t : ℝ) ^ 5 * d ≤
      (initializationOuterFeatureMatrixFiberFivePopulationReference t t).det)
    (hN : 0 < N) (hdelta : 0 < delta) (hdelta_lt_one : delta < 1)
    (hdelta_rank : 2 / (9 * (t : ℝ) + 2) ≤ delta) (heta : 0 ≤ eta)
    (hfailureBudget : 0 < failureBudget)
    (hfailureBudget_le : failureBudget ≤ 4 * (t : ℝ) * (t : ℝ))
    (hmesh : target.centeredTargetL2BasisRepresentativeEnvelope ^ 2 *
        (initializationOuterFeatureMatrixFiberGaussianChordRelativeBandProfileMeshDeviation
          t delta eta +
        initializationOuterFeatureMatrixFiberGaussianChordReferenceAbsTailMeshExcess t t N
          (initializationAllHiddenWeightRowEnergyThreshold t t failureBudget)) ≤
      target.centeredTargetL2BasisRepresentativeEnvelope ^ 2 * d / 50000) :
    ((initializationProbabilitySpace t t : Measure (InitializationCoordinate t t → ℝ)).map
      (nonAmplitudeEnvironmentTuple t t)).real
      (sourceTrigonometricFiveOutputAnalysisRowGramDetEvent (n := t) (r := t)
        ((d / 2500) ^ 5))ᶜ ≤
      50 * Real.exp (-((t : ℝ) * d / 12500) ^ 2 /
        (2 * ∑ _k : Fin t, boundedIntervalSubgaussianVariance (-1) 1)) +
      target.targetBasisTestPopulationReferenceRelativeBandHiddenEnergyFailure
        t t N delta eta 1 failureBudget := by
  let C := target.centeredTargetL2BasisRepresentativeEnvelope
  have hC : 0 < C := by
    dsimp only [C]
    exact target.centeredTargetL2BasisRepresentativeEnvelope_pos
  have hC2 : 0 < C ^ 2 := sq_pos_of_pos hC
  have htpos : 0 < t := lt_of_lt_of_le (by norm_num) ht
  have htne : t ≠ 0 := Nat.ne_of_gt htpos
  have htReal : 0 < (t : ℝ) := by exact_mod_cast htpos
  have htReal_ne : (t : ℝ) ≠ 0 := ne_of_gt htReal
  have hsum :
      initializationOuterFeatureMatrixFiberGaussianChordRelativeBandProfileMeshDeviation
          t delta eta +
        initializationOuterFeatureMatrixFiberGaussianChordReferenceAbsTailMeshExcess t t N
          (initializationAllHiddenWeightRowEnergyThreshold t t failureBudget) ≤ d / 50000 := by
    have hscaled : C ^ 2 *
        (initializationOuterFeatureMatrixFiberGaussianChordRelativeBandProfileMeshDeviation
            t delta eta +
          initializationOuterFeatureMatrixFiberGaussianChordReferenceAbsTailMeshExcess t t N
            (initializationAllHiddenWeightRowEnergyThreshold t t failureBudget)) ≤
          C ^ 2 * (d / 50000) := by
      dsimp only [C]
      convert hmesh using 1 <;> ring
    exact le_of_mul_le_mul_left hscaled hC2
  have hradius : relativeBandReferenceEntryRadius t ((t : ℝ) ^ 5 * d) =
      (t : ℝ) * d / 6250 := by
    unfold relativeBandReferenceEntryRadius relativeBandReferenceQuadraticMargin
    field_simp [htReal_ne]
    ring
  have hbudget : ∀ i j : Fin 5, (t : ℝ) * 4 *
      (initializationOuterFeatureMatrixFiberGaussianChordRelativeBandProfileMeshDeviation
          t delta eta +
        initializationOuterFeatureMatrixFiberGaussianChordReferenceAbsTailMeshExcess t t N
          (initializationAllHiddenWeightRowEnergyThreshold t t failureBudget)) <
        relativeBandReferenceEntryRadius t ((t : ℝ) ^ 5 * d) := by
    intro i j
    rw [hradius]
    calc
      (t : ℝ) * 4 *
          (initializationOuterFeatureMatrixFiberGaussianChordRelativeBandProfileMeshDeviation
              t delta eta +
            initializationOuterFeatureMatrixFiberGaussianChordReferenceAbsTailMeshExcess t t N
              (initializationAllHiddenWeightRowEnergyThreshold t t failureBudget)) ≤
          (t : ℝ) * 4 * (d / 50000) := by gcongr
      _ = (t : ℝ) * d / 12500 := by ring
      _ < (t : ℝ) * d / 6250 := by
        have htd : 0 < (t : ℝ) * d := mul_pos htReal hd
        linarith
  let gamma : ℝ := relativeBandReferenceQuadraticMargin t ((t : ℝ) ^ 5 * d) / 2
  let epsilon : ℝ := (t : ℝ) * d / 12500
  have hepsilon : 0 ≤ epsilon := by
    dsimp only [epsilon]
    positivity
  have hmargin_eq : gamma - 5 * epsilon = (t : ℝ) * d / 2500 := by
    dsimp only [gamma, epsilon]
    unfold relativeBandReferenceQuadraticMargin
    field_simp [htReal_ne]
    ring
  have hmargin : 0 ≤ gamma - 5 * epsilon := by
    rw [hmargin_eq]
    positivity
  have hzeroFin : Fin t := ⟨0, Nat.zero_lt_of_lt htpos⟩
  have hfinite := relativeBandReferenceTail_fiveGramMargin_measureReal_le_explicitMargin
    hzeroFin htne htpos hN delta eta
    (initializationAllHiddenWeightRowEnergyThreshold t t failureBudget)
    hdelta.le hdelta_lt_one hdelta_rank heta
    (initializationAllHiddenWeight_rowEnergyThreshold_nonneg t t htne htne
      hfailureBudget hfailureBudget_le)
    (show 0 ≤ (t : ℝ) ^ 5 * d by positivity) hpopulation hbudget hepsilon
  have hfinite' :
      (initializationProbabilitySpace t t : Measure (InitializationCoordinate t t → ℝ)).real
        (finiteFiveGramQuadraticMarginBadEvent
          (initializationOuterFeatureMatrixFiberFiveNormalizedRowGramMatrix (n := t) (r := t))
          gamma epsilon) ≤
        50 * Real.exp (-epsilon ^ 2 /
          (2 * ∑ _k : Fin t, boundedIntervalSubgaussianVariance (-1) 1)) +
          (((N + 1 : ℕ) : ℝ) ^ 2 *
            initializationOuterFeatureMatrixFiberGaussianChordRelativeBandReferenceTailRankCharge
              t t delta eta + failureBudget / 2) := by
    simpa only [gamma, epsilon,
      initializationAllHiddenWeight_rowEnergyTail_charge_eq_half_failureBudget
        t t htne htne hfailureBudget] using hfinite
  have hmeshLedger : ((N + 1 : ℕ) : ℝ) ^ 2 *
      initializationOuterFeatureMatrixFiberGaussianChordRelativeBandReferenceTailRankCharge
        t t delta eta + failureBudget / 2 ≤
      target.targetBasisTestPopulationReferenceRelativeBandHiddenEnergyFailure
        t t N delta eta 1 failureBudget := by
    unfold targetBasisTestPopulationReferenceRelativeBandHiddenEnergyFailure
    have hfirst : 0 ≤ 8 * Real.exp (-((1 : ℝ) ^ 2 /
        (2 * ∑ _k : Fin t,
          boundedIntervalSubgaussianVariance
            (-target.outerFeatureMatrixFiberTargetBasisTestGramEntryEnvelope t)
            (target.outerFeatureMatrixFiberTargetBasisTestGramEntryEnvelope t)))) := by
      positivity
    have htarget :
        ((N + 1 : ℕ) : ℝ) ^ 2 *
            initializationOuterFeatureMatrixFiberGaussianChordRelativeBandReferenceTailRankCharge
              t t delta eta + failureBudget / 2 ≤
          8 * Real.exp (-((1 : ℝ) ^ 2 /
            (2 * ∑ _k : Fin t,
              boundedIntervalSubgaussianVariance
                (-target.outerFeatureMatrixFiberTargetBasisTestGramEntryEnvelope t)
                (target.outerFeatureMatrixFiberTargetBasisTestGramEntryEnvelope t)))) +
            (((N + 1 : ℕ) : ℝ) ^ 2 *
              initializationOuterFeatureMatrixFiberGaussianChordRelativeBandReferenceTailRankCharge
                t t delta eta + failureBudget / 2) := by
      linarith
    convert htarget using 1 <;> ring
  have hsource :=
    sourceTrigonometricFiveRowGramDetEvent_compl_measureReal_le_finiteFiveGramMarginBad
      (n := t) (r := t) htne hmargin
  have hthreshold_eq : (gamma - 5 * epsilon) ^ 5 / (t : ℝ) ^ 5 = (d / 2500) ^ 5 := by
    rw [hmargin_eq]
    field_simp [htReal_ne]
  rw [hthreshold_eq] at hsource
  calc
    ((initializationProbabilitySpace t t : Measure (InitializationCoordinate t t → ℝ)).map
        (nonAmplitudeEnvironmentTuple t t)).real
        (sourceTrigonometricFiveOutputAnalysisRowGramDetEvent (n := t) (r := t)
          ((d / 2500) ^ 5))ᶜ ≤
        (initializationProbabilitySpace t t : Measure (InitializationCoordinate t t → ℝ)).real
          (finiteFiveGramQuadraticMarginBadEvent
            (initializationOuterFeatureMatrixFiberFiveNormalizedRowGramMatrix (n := t) (r := t))
            gamma epsilon) := hsource
    _ ≤ 50 * Real.exp (-epsilon ^ 2 /
          (2 * ∑ _k : Fin t, boundedIntervalSubgaussianVariance (-1) 1)) +
          (((N + 1 : ℕ) : ℝ) ^ 2 *
            initializationOuterFeatureMatrixFiberGaussianChordRelativeBandReferenceTailRankCharge
              t t delta eta + failureBudget / 2) := hfinite'
    _ ≤ 50 * Real.exp (-((t : ℝ) * d / 12500) ^ 2 /
          (2 * ∑ _k : Fin t, boundedIntervalSubgaussianVariance (-1) 1)) +
          target.targetBasisTestPopulationReferenceRelativeBandHiddenEnergyFailure
            t t N delta eta 1 failureBudget := by
      simpa only [epsilon, add_comm, add_left_comm, add_assoc] using
        add_le_add_left hmeshLedger
          (50 * Real.exp (-epsilon ^ 2 /
            (2 * ∑ _k : Fin t, boundedIntervalSubgaussianVariance (-1) 1)))

/-- A fixed positive determinant threshold has arbitrarily small complement
probability for the five-row source Gram at every sufficiently large diagonal
width. -/
theorem exists_pos_eventually_sourceTrigonometricFiveRowGramDetEvent_compl_lt
    (target : RealTrigPolynomial) :
    ∃ d : ℝ, 0 < d ∧ ∀ q : ℝ, 0 < q → ∀ᶠ t : ℕ in atTop,
      ((initializationProbabilitySpace t t : Measure (InitializationCoordinate t t → ℝ)).map
        (nonAmplitudeEnvironmentTuple t t)).real
        (sourceTrigonometricFiveOutputAnalysisRowGramDetEvent (n := t) (r := t)
          ((d / 2500) ^ 5))ᶜ < q := by
  obtain ⟨d, hd, hdetEvent⟩ :=
    exists_pos_eventually_diagonalGaussianChordReferenceFiveTest_det_lower
  refine ⟨d, hd, ?_⟩
  intro q hq
  let C := target.centeredTargetL2BasisRepresentativeEnvelope
  have hC : 0 < C := by
    dsimp only [C]
    exact target.centeredTargetL2BasisRepresentativeEnvelope_pos
  have hC2 : 0 < C ^ 2 := sq_pos_of_pos hC
  let rho : ℝ := C ^ 2 * d / 50000
  have hrho : 0 < rho := by
    dsimp only [rho]
    positivity
  have hhoeffEvent : ∀ᶠ t : ℕ in atTop,
      50 * Real.exp (-((t : ℝ) * d / 12500) ^ 2 /
        (2 * ∑ _k : Fin t, boundedIntervalSubgaussianVariance (-1) 1)) < q / 2 :=
    (tendsto_diagonal_trigonometricFiveHoeffdingCharge_zero hd).eventually
      (Iio_mem_nhds (half_pos hq))
  have hmeshEvent :=
    eventually_diagonalGaussianChord_mesh_actualRelativeBandCalibration target hrho
      (show (0 : ℝ) < 1 by norm_num) (half_pos hq)
  filter_upwards [hdetEvent, hhoeffEvent, hmeshEvent] with t hdet hhoeff
    ⟨N, delta, eta, failureBudget, ht, hN, hdelta, hdelta_lt_one, hdelta_rank, heta,
      hfailureBudget, hfailureBudget_le, hthreshold, hmesh, hledger⟩
  have htpos : 0 < t := lt_of_lt_of_le (by norm_num) ht
  have htne : t ≠ 0 := Nat.ne_of_gt htpos
  have htReal : 0 < (t : ℝ) := by exact_mod_cast htpos
  have htReal_ne : (t : ℝ) ≠ 0 := ne_of_gt htReal
  have hpopulation : (t : ℝ) ^ 5 * d ≤
      (initializationOuterFeatureMatrixFiberFivePopulationReference t t).det :=
    gaussianChordFiveTest_det_lower_scales_populationReference htne hdet
  have hsum :
      initializationOuterFeatureMatrixFiberGaussianChordRelativeBandProfileMeshDeviation
          t delta eta +
        initializationOuterFeatureMatrixFiberGaussianChordReferenceAbsTailMeshExcess t t N
          (initializationAllHiddenWeightRowEnergyThreshold t t failureBudget) ≤ d / 50000 := by
    have hscaled : C ^ 2 *
        (initializationOuterFeatureMatrixFiberGaussianChordRelativeBandProfileMeshDeviation
            t delta eta +
          initializationOuterFeatureMatrixFiberGaussianChordReferenceAbsTailMeshExcess t t N
            (initializationAllHiddenWeightRowEnergyThreshold t t failureBudget)) ≤
          C ^ 2 * (d / 50000) := by
      calc
        C ^ 2 *
            (initializationOuterFeatureMatrixFiberGaussianChordRelativeBandProfileMeshDeviation
                t delta eta +
              initializationOuterFeatureMatrixFiberGaussianChordReferenceAbsTailMeshExcess t t N
                (initializationAllHiddenWeightRowEnergyThreshold t t failureBudget)) ≤
            rho := by
              dsimp only [C]
              convert hmesh using 1 <;> ring
        _ = C ^ 2 * (d / 50000) := by
          dsimp only [rho]
          ring
    exact le_of_mul_le_mul_left hscaled hC2
  have hradius : relativeBandReferenceEntryRadius t ((t : ℝ) ^ 5 * d) =
      (t : ℝ) * d / 6250 := by
    unfold relativeBandReferenceEntryRadius relativeBandReferenceQuadraticMargin
    field_simp [htReal_ne]
    ring
  have hbudget : ∀ i j : Fin 5, (t : ℝ) * 4 *
      (initializationOuterFeatureMatrixFiberGaussianChordRelativeBandProfileMeshDeviation
          t delta eta +
        initializationOuterFeatureMatrixFiberGaussianChordReferenceAbsTailMeshExcess t t N
          (initializationAllHiddenWeightRowEnergyThreshold t t failureBudget)) <
        relativeBandReferenceEntryRadius t ((t : ℝ) ^ 5 * d) := by
    intro i j
    rw [hradius]
    calc
      (t : ℝ) * 4 *
          (initializationOuterFeatureMatrixFiberGaussianChordRelativeBandProfileMeshDeviation
              t delta eta +
            initializationOuterFeatureMatrixFiberGaussianChordReferenceAbsTailMeshExcess t t N
              (initializationAllHiddenWeightRowEnergyThreshold t t failureBudget)) ≤
          (t : ℝ) * 4 * (d / 50000) := by
            gcongr
      _ = (t : ℝ) * d / 12500 := by ring
      _ < (t : ℝ) * d / 6250 := by
        have htd : 0 < (t : ℝ) * d := mul_pos htReal hd
        linarith
  let gamma : ℝ := relativeBandReferenceQuadraticMargin t ((t : ℝ) ^ 5 * d) / 2
  let epsilon : ℝ := (t : ℝ) * d / 12500
  have hepsilon : 0 ≤ epsilon := by
    dsimp only [epsilon]
    positivity
  have hmargin_eq : gamma - 5 * epsilon = (t : ℝ) * d / 2500 := by
    dsimp only [gamma, epsilon]
    unfold relativeBandReferenceQuadraticMargin
    field_simp [htReal_ne]
    ring
  have hmargin : 0 ≤ gamma - 5 * epsilon := by
    rw [hmargin_eq]
    positivity
  have hzeroFin : Fin t := ⟨0, Nat.zero_lt_of_lt htpos⟩
  have hfinite := relativeBandReferenceTail_fiveGramMargin_measureReal_le_explicitMargin
    hzeroFin htne htpos hN delta eta
    (initializationAllHiddenWeightRowEnergyThreshold t t failureBudget)
    hdelta.le hdelta_lt_one hdelta_rank heta
    (initializationAllHiddenWeight_rowEnergyThreshold_nonneg t t htne htne
      hfailureBudget hfailureBudget_le)
    (show 0 ≤ (t : ℝ) ^ 5 * d by positivity) hpopulation hbudget hepsilon
  have hfinite' :
      (initializationProbabilitySpace t t : Measure (InitializationCoordinate t t → ℝ)).real
        (finiteFiveGramQuadraticMarginBadEvent
          (initializationOuterFeatureMatrixFiberFiveNormalizedRowGramMatrix (n := t) (r := t))
          gamma epsilon) ≤
        50 * Real.exp (-epsilon ^ 2 /
          (2 * ∑ _k : Fin t, boundedIntervalSubgaussianVariance (-1) 1)) +
          (((N + 1 : ℕ) : ℝ) ^ 2 *
            initializationOuterFeatureMatrixFiberGaussianChordRelativeBandReferenceTailRankCharge
              t t delta eta + failureBudget / 2) := by
    simpa only [gamma, epsilon,
      initializationAllHiddenWeight_rowEnergyTail_charge_eq_half_failureBudget
        t t htne htne hfailureBudget] using hfinite
  have hmeshLedger : ((N + 1 : ℕ) : ℝ) ^ 2 *
      initializationOuterFeatureMatrixFiberGaussianChordRelativeBandReferenceTailRankCharge
        t t delta eta + failureBudget / 2 < q / 2 := by
    have hfirst : 0 ≤ 8 * Real.exp (-((1 : ℝ) ^ 2 /
        (2 * ∑ _k : Fin t,
          boundedIntervalSubgaussianVariance
            (-target.outerFeatureMatrixFiberTargetBasisTestGramEntryEnvelope t)
            (target.outerFeatureMatrixFiberTargetBasisTestGramEntryEnvelope t)))) := by
      positivity
    unfold targetBasisTestPopulationReferenceRelativeBandHiddenEnergyFailure at hledger
    calc
      ((N + 1 : ℕ) : ℝ) ^ 2 *
          initializationOuterFeatureMatrixFiberGaussianChordRelativeBandReferenceTailRankCharge
            t t delta eta + failureBudget / 2 ≤
        8 * Real.exp (-((1 : ℝ) ^ 2 /
          (2 * ∑ _k : Fin t,
            boundedIntervalSubgaussianVariance
              (-target.outerFeatureMatrixFiberTargetBasisTestGramEntryEnvelope t)
              (target.outerFeatureMatrixFiberTargetBasisTestGramEntryEnvelope t)))) +
          (((N + 1 : ℕ) : ℝ) ^ 2 *
            initializationOuterFeatureMatrixFiberGaussianChordRelativeBandReferenceTailRankCharge
              t t delta eta + failureBudget / 2) := by
            linarith
      _ < q / 2 := by
        convert hledger using 1 <;> ring
  have hsource :=
    sourceTrigonometricFiveRowGramDetEvent_compl_measureReal_le_finiteFiveGramMarginBad
      (n := t) (r := t) htne hmargin
  have hthreshold_eq : (gamma - 5 * epsilon) ^ 5 / (t : ℝ) ^ 5 = (d / 2500) ^ 5 := by
    rw [hmargin_eq]
    field_simp [htReal_ne]
  rw [hthreshold_eq] at hsource
  calc
    ((initializationProbabilitySpace t t : Measure (InitializationCoordinate t t → ℝ)).map
        (nonAmplitudeEnvironmentTuple t t)).real
        (sourceTrigonometricFiveOutputAnalysisRowGramDetEvent (n := t) (r := t)
          ((d / 2500) ^ 5))ᶜ ≤
        (initializationProbabilitySpace t t : Measure (InitializationCoordinate t t → ℝ)).real
          (finiteFiveGramQuadraticMarginBadEvent
            (initializationOuterFeatureMatrixFiberFiveNormalizedRowGramMatrix (n := t) (r := t))
            gamma epsilon) := hsource
    _ ≤ 50 * Real.exp (-epsilon ^ 2 /
          (2 * ∑ _k : Fin t, boundedIntervalSubgaussianVariance (-1) 1)) +
          (((N + 1 : ℕ) : ℝ) ^ 2 *
            initializationOuterFeatureMatrixFiberGaussianChordRelativeBandReferenceTailRankCharge
              t t delta eta + failureBudget / 2) := hfinite'
    _ < q := by
      have hepsilon_eq : epsilon = (t : ℝ) * d / 12500 := rfl
      rw [hepsilon_eq]
      have hsum_lt := add_lt_add hhoeff hmeshLedger
      linarith

/-- A fixed positive five-row determinant threshold has inverse-logarithmic
complement probability at every sufficiently large diagonal width. -/
theorem
    exists_pos_eventually_sourceTrigonometricFiveRowGramDetEvent_compl_lt_logarithmicTailTolerance
    (target : RealTrigPolynomial) :
    ∃ d : ℝ, 0 < d ∧ ∀ D : ℝ, 0 ≤ D → ∀ᶠ t : ℕ in atTop,
      ((initializationProbabilitySpace t t : Measure (InitializationCoordinate t t → ℝ)).map
        (nonAmplitudeEnvironmentTuple t t)).real
        (sourceTrigonometricFiveOutputAnalysisRowGramDetEvent (n := t) (r := t)
          ((d / 2500) ^ 5))ᶜ < logarithmicTailTolerance t D := by
  obtain ⟨d, hd, hdetEvent⟩ :=
    exists_pos_eventually_diagonalGaussianChordReferenceFiveTest_det_lower
  refine ⟨d, hd, ?_⟩
  intro D hD
  let C := target.centeredTargetL2BasisRepresentativeEnvelope
  have hC : 0 < C := by
    dsimp only [C]
    exact target.centeredTargetL2BasisRepresentativeEnvelope_pos
  let rho : ℝ := C ^ 2 * d / 50000
  have hrho : 0 < rho := by
    dsimp only [rho]
    positivity
  have hhoeffEvent :=
    eventually_two_mul_diagonal_trigonometricFiveHoeffdingCharge_lt_logarithmicTailTolerance
      hd hD
  have hmeshEvent :=
    eventually_diagonalGaussianChord_mesh_actualRelativeBandCalibration_lt_logarithmicTailTolerance
      target hrho (show (0 : ℝ) < 1 by norm_num) hD
  filter_upwards [hdetEvent, hhoeffEvent, hmeshEvent] with t hdet hhoeff
    ⟨N, delta, eta, failureBudget, ht, hN, hdelta, hdelta_lt_one, hdelta_rank, heta,
      hfailureBudget, hfailureBudget_le, hthreshold, hmesh, hfailure⟩
  have htpos : 0 < t := lt_of_lt_of_le (by norm_num) ht
  have htne : t ≠ 0 := Nat.ne_of_gt htpos
  have hpopulation : (t : ℝ) ^ 5 * d ≤
      (initializationOuterFeatureMatrixFiberFivePopulationReference t t).det :=
    gaussianChordFiveTest_det_lower_scales_populationReference htne hdet
  have hmeshScaled : C ^ 2 *
      (initializationOuterFeatureMatrixFiberGaussianChordRelativeBandProfileMeshDeviation
          t delta eta +
        initializationOuterFeatureMatrixFiberGaussianChordReferenceAbsTailMeshExcess t t N
          (initializationAllHiddenWeightRowEnergyThreshold t t failureBudget)) ≤
      C ^ 2 * d / 50000 := by
    calc
      C ^ 2 *
          (initializationOuterFeatureMatrixFiberGaussianChordRelativeBandProfileMeshDeviation
              t delta eta +
            initializationOuterFeatureMatrixFiberGaussianChordReferenceAbsTailMeshExcess t t N
              (initializationAllHiddenWeightRowEnergyThreshold t t failureBudget)) ≤ rho := by
        simpa only [C] using hmesh
      _ = C ^ 2 * d / 50000 := by
        dsimp only [rho]
  have hbound :=
    sourceTrigonometricFiveRowGramDetEvent_compl_measureReal_le_hoeffding_add_relativeBandFailure
      target hd ht hpopulation hN hdelta hdelta_lt_one hdelta_rank heta hfailureBudget
      hfailureBudget_le hmeshScaled
  calc
    ((initializationProbabilitySpace t t : Measure (InitializationCoordinate t t → ℝ)).map
        (nonAmplitudeEnvironmentTuple t t)).real
        (sourceTrigonometricFiveOutputAnalysisRowGramDetEvent (n := t) (r := t)
          ((d / 2500) ^ 5))ᶜ ≤
        50 * Real.exp (-((t : ℝ) * d / 12500) ^ 2 /
          (2 * ∑ _k : Fin t, boundedIntervalSubgaussianVariance (-1) 1)) +
          target.targetBasisTestPopulationReferenceRelativeBandHiddenEnergyFailure
            t t N delta eta 1 failureBudget := hbound
    _ < logarithmicTailTolerance t D := by
      nlinarith [hhoeff, hfailure]

end RealTrigPolynomial

end

end MMNNTrain
