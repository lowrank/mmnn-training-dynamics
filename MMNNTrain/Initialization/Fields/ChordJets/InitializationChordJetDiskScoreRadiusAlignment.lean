import MMNNTrain.Initialization.Fields.ChordJets.InitializationFrozenHiddenTaylorChordJetScheduledExactScoreSmallTail
import MMNNTrain.Initialization.Fields.Score.InitializationInitialHiddenDiskStrictProjectionScheduleBridge
import MMNNTrain.Initialization.Fields.Score.InitializationInitialHiddenDiskCalibratedTail

/-!
# Aligning the chart-jet score tail with the initial-disk chord schedule

One additional inverse-logarithmic power absorbs the fixed constants in the
chart-jet radius. The resulting smaller score event can be used in the
disk-localized post-kick chord argument without a new Gaussian estimate.
-/

namespace MMNNTrain

open Filter MeasureTheory Set

noncomputable section

/-- The calibrated complex-disk event used by the strict-chord ledger has
failure at most the scheduled inverse-log budget.  The node, energy, and
bias thresholds are exactly those in the paper-facing disk certificate. -/
theorem eventually_measure_chordJet_scheduledFullHiddenDiskGoodEvent_compl_le
    {R D : ℝ} (hR : 2 ≤ R) (hD : 0 ≤ D) (_target : RealTrigPolynomial) :
    ∀ᶠ n : ℕ in atTop,
      let r := logarithmicHiddenRank R n
      let q := logarithmicTailTolerance n (D + 5)
      let nodeBound := complexDiskLatticeNodeThreshold r 2 n (q / 2)
      let energyBound := complexDiskLatticeEnergyThreshold n r (q / 2)
      let biasBound := initializationComplexDiskLatticeFullHiddenBiasThreshold n r q
      (initializationProbabilitySpace n r :
        Measure (InitializationCoordinate n r → ℝ))
        (initializationComplexDiskLatticeFullHiddenGoodEvent n r 2 n
          nodeBound energyBound biasBound)ᶜ ≤ ENNReal.ofReal q := by
  have htol := eventually_logarithmicTailTolerance_lt
    (show 0 < D + 5 by linarith) (by norm_num : (0 : ℝ) < 1)
  have hrank := (tendsto_logarithmicHiddenRank_atTop
    (show 0 < R by linarith)).eventually (eventually_ge_atTop 1)
  filter_upwards [eventually_gt_atTop (1 : ℕ), htol, hrank] with n hn htol hrank
  dsimp only at htol ⊢
  let r := logarithmicHiddenRank R n
  let q := logarithmicTailTolerance n (D + 5)
  have hn0 : n ≠ 0 := by omega
  have hr0 : r ≠ 0 := by
    dsimp [r]
    omega
  have hN : 0 < n := by omega
  have hrReal : 1 ≤ (r : ℝ) := by exact_mod_cast hrank
  have hnReal : 1 ≤ (n : ℝ) := by
    exact_mod_cast (show (1 : ℕ) ≤ n by omega)
  have hqPos : 0 < q := logarithmicTailTolerance_pos (by omega) (D + 5)
  have hqLe : q ≤ 1 := htol.le
  have hnodeCount : 0 < complexDiskLatticeNodeTailCount r n := by
    unfold complexDiskLatticeNodeTailCount
    positivity
  have hnodeBudget : q / 2 <
      8 * (complexDiskLatticeNodeTailCount r n : ℝ) := by
    have hcount : (1 : ℝ) ≤ (complexDiskLatticeNodeTailCount r n : ℝ) := by
      exact_mod_cast Nat.succ_le_of_lt hnodeCount
    nlinarith
  have henergyBudget : q / 2 ≤ 4 * (r : ℝ) * (n : ℝ) := by nlinarith
  have hbiasBudget : q ≤ 4 * (r : ℝ) := by nlinarith
  simpa only [r, q, complexDiskLatticeNodeThreshold,
    complexDiskLatticeEnergyThreshold,
    initializationComplexDiskLatticeFullHiddenBiasThreshold] using
    measure_initializationComplexDiskLatticeFullHiddenGoodEvent_compl_le_calibrated
      n r 2 n hn0 hr0 hN hqPos hnodeBudget henergyBudget hbiasBudget

/-- The disk schedule's score radius is eventually below the radius of the
unconditional chart-jet exact-score tail. -/
theorem eventually_chordJetDiskScoreRadius_le_scheduledExactScoreRadius
    {R D : ℝ} (hD : 0 ≤ D) (target : RealTrigPolynomial) :
    ∀ᶠ n : ℕ in atTop,
      let r := logarithmicHiddenRank R n
      let q := logarithmicTailTolerance n (D + 5)
      let B := fullEntryGaussianTrainableThreshold n r q
      let cap := B + target.coefficientSum +
        frozenResidualNormLogarithmicRadius n (D + 3)
      let u := logarithmicTailTolerance n (D + 2) / (8 * (1 + cap))
      logarithmicTailTolerance n (D + 4) ≤ Real.sqrt ((u ^ 2 / 6) / 100) / 16 := by
  let C : ℝ := 7 + target.coefficientSum + D
  have hC : 0 < C := by
    dsimp [C]
    have ht := target.coefficientSum_nonneg
    linarith
  have hfloor := eventually_compactifiedChordActualScore_energyFloorParameter_lower
    (R := R) hD target
  have hscale := eventually_const_mul_logarithmicTailTolerance_succ_lt
    (3200 * C) (D + 3) (by positivity)
  filter_upwards [hfloor, hscale, eventually_gt_atTop 1] with n hfloor hscale hn
  dsimp only at hfloor ⊢
  let r := logarithmicHiddenRank R n
  let B := fullEntryGaussianTrainableThreshold n r
    (logarithmicTailTolerance n (D + 5))
  let cap := B + target.coefficientSum + frozenResidualNormLogarithmicRadius n (D + 3)
  let u := logarithmicTailTolerance n (D + 2) / (8 * (1 + cap))
  change logarithmicTailTolerance n (D + 3) / (8 * C) ≤ u at hfloor
  have hu : 0 ≤ u := by
    have hcap : 0 ≤ cap := by
      dsimp [cap]
      exact add_nonneg (add_nonneg (Real.sqrt_nonneg _) target.coefficientSum_nonneg)
        (frozenResidualNormLogarithmicRadius_nonneg n (D + 3))
    dsimp [u]
    exact div_nonneg (logarithmicTailTolerance_pos hn (D + 2)).le (by positivity)
  have hq : logarithmicTailTolerance n (D + 4) ≤
      logarithmicTailTolerance n (D + 3) / (3200 * C) := by
    apply (le_div_iff₀ (by positivity : 0 < 3200 * C)).2
    simpa only [show D + 3 + 1 = D + 4 by ring, mul_comm] using hscale.le
  have hbase : logarithmicTailTolerance n (D + 3) / (3200 * C) ≤ u / 400 := by
    have hh := div_le_div_of_nonneg_right hfloor (by norm_num : (0 : ℝ) ≤ 400)
    calc
      logarithmicTailTolerance n (D + 3) / (3200 * C) =
          (logarithmicTailTolerance n (D + 3) / (8 * C)) / 400 := by
            field_simp [ne_of_gt hC]
            ring
      _ ≤ u / 400 := hh
  have hroot : u / 25 ≤ Real.sqrt ((u ^ 2 / 6) / 100) := by
    apply Real.le_sqrt_of_sq_le
    nlinarith [sq_nonneg u]
  calc
    logarithmicTailTolerance n (D + 4) ≤
        logarithmicTailTolerance n (D + 3) / (3200 * C) := hq
    _ ≤ u / 400 := hbase
    _ = (u / 25) / 16 := by ring
    _ ≤ Real.sqrt ((u ^ 2 / 6) / 100) / 16 := by gcongr

/-- The smaller disk-schedule score event inherits the nine-tolerance
unconditional chart-jet tail. -/
theorem exists_eventually_compactifiedExactScoreEndpointSmallEvent_le_diskNineLogTail
    {R D : ℝ} (hR : 2 ≤ R) (hD : 0 ≤ D) (target : RealTrigPolynomial) :
    ∃ N₀ : ℕ, ∃ deltaEnv : ℝ, 0 < N₀ ∧ 0 < deltaEnv ∧
      ∀ᶠ n : ℕ in atTop,
        let r := logarithmicHiddenRank R n
        (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
          (compactifiedExactScoreEndpointSmallEvent target
            (logarithmicTailTolerance n (D + 4))) ≤
          ENNReal.ofReal (9 * logarithmicTailTolerance n D) := by
  obtain ⟨N₀, deltaEnv, hN₀, hdeltaEnv, htail⟩ :=
    exists_eventually_compactifiedExactScoreEndpointSmallEvent_le_chordJetNineLogTail
      hR hD target
  have hradius := eventually_chordJetDiskScoreRadius_le_scheduledExactScoreRadius
    (R := R) hD target
  refine ⟨N₀, deltaEnv, hN₀, hdeltaEnv, ?_⟩
  filter_upwards [htail, hradius] with n htail hradius
  dsimp only at htail hradius ⊢
  let r := logarithmicHiddenRank R n
  let q := logarithmicTailTolerance n (D + 5)
  let B := fullEntryGaussianTrainableThreshold n r q
  let cap := B + target.coefficientSum + frozenResidualNormLogarithmicRadius n (D + 3)
  let u := logarithmicTailTolerance n (D + 2) / (8 * (1 + cap))
  have hinclusion : compactifiedExactScoreEndpointSmallEvent (n := n) (r := r) target
      (logarithmicTailTolerance n (D + 4)) ⊆
      compactifiedExactScoreEndpointSmallEvent target (Real.sqrt ((u ^ 2 / 6) / 100) / 16) := by
    intro z hz
    obtain ⟨k, hk⟩ := hz
    exact ⟨k, hk.trans hradius⟩
  exact (measure_mono hinclusion).trans htail

/-- With the disk, entry, and source charges supplied separately, the
manuscript-scheduled strict projected chord fails only by their sum plus the
unconditional nine-tolerance exact-score charge. -/
theorem exists_eventually_diskScheduledStrictProjectedChordLower_tail_of_otherCharges
    {R D : ℝ} (hR : 2 ≤ R) (hD : 0 ≤ D) (target : RealTrigPolynomial) :
    ∃ N₀ : ℕ, ∃ deltaEnv : ℝ, 0 < N₀ ∧ 0 < deltaEnv ∧
      ∀ᶠ n : ℕ in atTop,
        let r := logarithmicHiddenRank R n
        let q := logarithmicTailTolerance n (D + 5)
        let B := fullEntryGaussianTrainableThreshold n r q
        let expansion := (Real.log (n : ℝ)) ^ (manuscriptLambdaExponent (D + 4) 1 1)
        let highRadius := (n : ℝ) ^ 3 + 1 / (n : ℝ) ^ 10
        let complementRadius := 1 / (n : ℝ) ^ 10
        let nodeBound := complexDiskLatticeNodeThreshold r 2 n (q / 2)
        let energyBound := complexDiskLatticeEnergyThreshold n r (q / 2)
        let biasBound := initializationComplexDiskLatticeFullHiddenBiasThreshold n r q
        ∀ (M : ℕ) (A W H tau : ℝ)
          (entryFailure highFailure complementFailure diskFailure : ENNReal),
          (initializationProbabilitySpace n r :
            Measure (InitializationCoordinate n r → ℝ))
              (fullEntryEvent n r B A W H)ᶜ ≤ entryFailure →
          (initializationProbabilitySpace n r :
            Measure (InitializationCoordinate n r → ℝ))
              (initializationActualStrictHighSourceTailEvent n r M tau highRadius) ≤
                highFailure →
          (initializationProbabilitySpace n r :
            Measure (InitializationCoordinate n r → ℝ))
              (initializationActualStrictComplementSourceTailEvent
                n r M tau complementRadius) ≤ complementFailure →
          (initializationProbabilitySpace n r :
            Measure (InitializationCoordinate n r → ℝ))
              (initializationComplexDiskLatticeFullHiddenGoodEvent
                n r 2 n nodeBound energyBound biasBound)ᶜ ≤ diskFailure →
          (initializationProbabilitySpace n r :
            Measure (InitializationCoordinate n r → ℝ))
              {z | initializationPostFirstKickStrictFrozenHighSample
                (initializationActualStrictEnvironmentHigh (n := n) (r := r) M tau z).1
                (initializationActualStrictEnvironmentHigh (n := n) (r := r) M tau z).2
                  ∉ initializationPostFirstKickCompactifiedChordUniformEnergyLowerEvent
                    n r target expansion
                      (postKickPopulationGaussianCanonicalLowerChordThreshold r)} ≤
            entryFailure + ENNReal.ofReal (9 * logarithmicTailTolerance n D) +
              highFailure + complementFailure + diskFailure := by
  obtain ⟨N₀, deltaEnv, hN₀, hdeltaEnv, htail⟩ :=
    exists_eventually_compactifiedExactScoreEndpointSmallEvent_le_diskNineLogTail
      hR hD target
  have hmargin := eventually_initialHiddenDisk_strictProjectedCanonicalChordLower_sharedGaussian
    target (by linarith : 0 < R) (D + 5) (D + 5) (D + 4) 1 1
      (by linarith) (by linarith) (by norm_num) (by norm_num)
  refine ⟨N₀, deltaEnv, hN₀, hdeltaEnv, ?_⟩
  filter_upwards [htail, hmargin] with n htail hmargin
  dsimp only at htail hmargin ⊢
  intro M A W H tau entryFailure highFailure complementFailure diskFailure
    hentry hhigh hcomplement hdisk
  let r := logarithmicHiddenRank R n
  let q := logarithmicTailTolerance n (D + 5)
  let B := fullEntryGaussianTrainableThreshold n r q
  let u := logarithmicTailTolerance n (D + 4)
  let expansion := (Real.log (n : ℝ)) ^ (manuscriptLambdaExponent (D + 4) 1 1)
  let highRadius := (n : ℝ) ^ 3 + 1 / (n : ℝ) ^ 10
  let complementRadius := 1 / (n : ℝ) ^ 10
  let nodeBound := complexDiskLatticeNodeThreshold r 2 n (q / 2)
  let energyBound := complexDiskLatticeEnergyThreshold n r (q / 2)
  let biasBound := initializationComplexDiskLatticeFullHiddenBiasThreshold n r q
  let μ : Measure (InitializationCoordinate n r → ℝ) := initializationProbabilitySpace n r
  have hscore : μ (fullEntryEvent n r B A W H ∩
      compactifiedExactScoreEndpointSmallEvent target u) ≤
      ENNReal.ofReal (9 * logarithmicTailTolerance n D) :=
    (measure_mono inter_subset_right).trans htail
  have hledger := measure_initializationFullHiddenDiskStrictProjectionChordLowerGoodEvent_compl_le
    (M := M) (N := n) target B A W H tau highRadius complementRadius u 2
      nodeBound energyBound biasBound hentry hscore hhigh hcomplement hdisk
  have hbad : {z | initializationPostFirstKickStrictFrozenHighSample
      (initializationActualStrictEnvironmentHigh (n := n) (r := r) M tau z).1
      (initializationActualStrictEnvironmentHigh (n := n) (r := r) M tau z).2
        ∉ initializationPostFirstKickCompactifiedChordUniformEnergyLowerEvent
          n r target expansion (postKickPopulationGaussianCanonicalLowerChordThreshold r)} ⊆
      (initializationFullHiddenDiskStrictProjectionChordLowerGoodEvent
        n r M n target B A W H tau highRadius complementRadius u 2
          nodeBound energyBound biasBound)ᶜ := by
    intro z hz hzgood
    exact hz (hmargin M A W H tau z hzgood)
  exact (measure_mono hbad).trans hledger

#print axioms eventually_chordJetDiskScoreRadius_le_scheduledExactScoreRadius
#print axioms exists_eventually_compactifiedExactScoreEndpointSmallEvent_le_diskNineLogTail
#print axioms exists_eventually_diskScheduledStrictProjectedChordLower_tail_of_otherCharges

end

end MMNNTrain
