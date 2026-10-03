import MMNNTrain.Initialization.EntryKick.Schedules.InitializationPostKickProjectedAmplitudeFineNetSchedule
import MMNNTrain.Initialization.Fields.Score.InitializationInitialHiddenDiskStrictLocalizedSharpTail
import MMNNTrain.Initialization.Fields.ChordJets.InitializationChordJetDiskScoreRadiusAlignment
import MMNNTrain.Initialization.EntryEvent.InitializationFullEntryGaussianBudgetLogarithmicRank

/-!
# Fine-accuracy disk-localized covariance event

The projected-cap fine net is combined with the already calibrated entry,
source, disk, and exact-score events. The charge is kept in its explicit
additive form; scalar absorption can be done separately.
-/

namespace MMNNTrain

open Filter MeasureTheory Set Topology

noncomputable section

/-- A fixed polylogarithmic kick expansion is eventually at most the width. -/
theorem eventually_manuscriptDiskKickExpansion_le_width
    (D : ℝ) :
    ∀ᶠ n : ℕ in atTop,
      |(Real.log (n : ℝ)) ^ (manuscriptLambdaExponent (D + 4) 1 1)| ≤
        (n : ℝ) := by
  have hsmall :=
    (isLittleO_log_rpow_rpow_atTop
      (manuscriptLambdaExponent (D + 4) 1 1) (by norm_num : (0 : ℝ) < 1)).comp_tendsto
      tendsto_natCast_atTop_atTop
  filter_upwards [hsmall.eventuallyLE, eventually_ge_atTop 2] with n hsmall hn
  have hnPos : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  simpa only [Function.comp_apply, Real.norm_eq_abs, Real.rpow_one,
    abs_of_pos hnPos] using hsmall

/-- The disk-localized good event with the projected-cap fine analytic net. -/
def strictLocalizedCovarianceFineScheduledGoodEvent
    (target : RealTrigPolynomial) (Dnet : ℕ) (R D : ℝ) (n : ℕ) :
    Set (InitializationCoordinate n (logarithmicHiddenRank R n) → ℝ) :=
  let r := logarithmicHiddenRank R n
  let q := logarithmicTailTolerance n (D + 5)
  let B := fullEntryGaussianTrainableThreshold n r q
  let W := fullEntryGaussianOuterThreshold n r q
  let Aproj := Real.sqrt (n : ℝ) * B + 1
  let d := analyticCurveNetTaylorDegree (41 + Dnet) n
  let L := analyticCurveNetPolynomialGridParameter 40 n
  let expansion := (Real.log (n : ℝ)) ^ (manuscriptLambdaExponent (D + 4) 1 1)
  let step := postKickMixedAnalyticCurveCanonicalStep
    target n r L B Aproj W B expansion
  initializationFullHiddenDiskStrictLocalizedGoodEvent
    (d := d) (L := L) (N := n ^ 25 - 1)
    (M := generalDeltaStrictTailDegree n r q 1 (1 / (n : ℝ) ^ 20))
    (Ndisk := n) target B B Aproj W B step
      (postKickMixedRenewalHoeffdingAccuracy n) expansion 0
      ((n : ℝ) ^ 3 + 1 / (n : ℝ) ^ 10) (1 / (n : ℝ) ^ 10)
      (logarithmicTailTolerance n (D + 4)) 2
      (complexDiskLatticeNodeThreshold r 2 n (q / 2))
      (complexDiskLatticeEnergyThreshold n r (q / 2))
      (initializationComplexDiskLatticeFullHiddenBiasThreshold n r q)

/-- Every component charge of the fine disk-localized event is unconditional;
the explicit ledger avoids hiding any remaining scale calculation. -/
theorem eventually_measure_strictLocalizedCovarianceFineScheduledGoodEvent_compl_le
    (target : RealTrigPolynomial) (Dnet : ℕ)
    {R D : ℝ} (hR : 2 ≤ R) (hD : 0 ≤ D) :
    ∀ᶠ n : ℕ in atTop,
      let r := logarithmicHiddenRank R n
      let q := logarithmicTailTolerance n (D + 5)
      let netCharge := Real.exp (-((n : ℝ) ^ ((1 : ℝ) / 5) / 4))
      (initializationProbabilitySpace n r :
        Measure (InitializationCoordinate n r → ℝ))
        (strictLocalizedCovarianceFineScheduledGoodEvent target Dnet R D n)ᶜ ≤
      ENNReal.ofReal q + ENNReal.ofReal netCharge +
        ENNReal.ofReal (9 * logarithmicTailTolerance n D) +
        ((ENNReal.ofReal q + ENNReal.ofReal (1 / (n : ℝ) ^ 2)) +
          (ENNReal.ofReal (2 * q) +
            ENNReal.ofReal ((1 / 3 : ℝ) / (n : ℝ) ^ 20))) +
        (ENNReal.ofReal (2 * q) +
          ENNReal.ofReal ((1 / 3 : ℝ) / (n : ℝ) ^ 20)) +
        ENNReal.ofReal q := by
  have hexp := eventually_manuscriptDiskKickExpansion_le_width D
  have hfine := eventually_postKickProjectedAmplitudeFineNet_failure_and_operatorError
    target Dnet (by linarith : 0 < R) (by linarith : 0 ≤ D + 5)
      (fun n ↦ (Real.log (n : ℝ)) ^ (manuscriptLambdaExponent (D + 4) 1 1)) hexp
  have hfull := eventually_fullEntryGaussianFailureBudget_sharedQuantile_logarithmicRank_le
    (by linarith : 0 < R) (by linarith : 0 < D + 5)
  have hquant := eventually_sharedGaussianQuantiles_le_width
    (R := R) (by linarith : 0 ≤ D + 5)
  have hrank := eventually_logarithmicHiddenRank_cast_le_two_mul (R := R)
  have hrankPos :=
    (tendsto_logarithmicHiddenRank_atTop (by linarith : 0 < R)).eventually
      (eventually_gt_atTop 0)
  have hqOne := eventually_logarithmicTailTolerance_lt
    (show 0 < D + 5 by linarith) zero_lt_one
  obtain ⟨_, _, _, _, hscoreTail⟩ :=
    exists_eventually_compactifiedExactScoreEndpointSmallEvent_le_diskNineLogTail
      hR hD target
  filter_upwards [eventually_ge_atTop 2, hfine, hfull, hquant, hrank,
    hrankPos, hqOne, hscoreTail] with n hn hfine hfull hquant hrank
      hrankPos hqOne hscoreTail
  dsimp only at hfine hfull hquant hscoreTail ⊢
  let r := logarithmicHiddenRank R n
  let q := logarithmicTailTolerance n (D + 5)
  let B := fullEntryGaussianTrainableThreshold n r q
  let W := fullEntryGaussianOuterThreshold n r q
  let Aproj := Real.sqrt (n : ℝ) * B + 1
  let d := analyticCurveNetTaylorDegree (41 + Dnet) n
  let L := analyticCurveNetPolynomialGridParameter 40 n
  let expansion := (Real.log (n : ℝ)) ^ (manuscriptLambdaExponent (D + 4) 1 1)
  let step := postKickMixedAnalyticCurveCanonicalStep target n r L B Aproj W B expansion
  let epsilon := postKickMixedRenewalHoeffdingAccuracy n
  let netCharge := Real.exp (-((n : ℝ) ^ ((1 : ℝ) / 5) / 4))
  let μ : Measure (InitializationCoordinate n r → ℝ) := initializationProbabilitySpace n r
  have hn0 : n ≠ 0 := by omega
  have hr0 : r ≠ 0 := by dsimp only [r]; omega
  have hN : 0 < n ^ 25 - 1 := by
    have hp : 1 < n ^ 25 := Nat.one_lt_pow (by omega) (by omega)
    omega
  have hq : 0 < q := logarithmicTailTolerance_pos (by omega) (D + 5)
  have hB : 0 ≤ B := Real.sqrt_nonneg _
  have hW : 0 ≤ W := Real.sqrt_nonneg _
  have hentry : μ (fullEntryEvent n r B B W B)ᶜ ≤ ENNReal.ofReal q := by
    exact (measure_fullEntryEvent_compl_le_gaussianBudget n r B B W B
      hB hB hW hB).trans (ENNReal.ofReal_le_ofReal hfull)
  have hnet : μ (initializationPostKickFiniteCurveNetEndpointGridBadEvent
      (n := n) (N := n ^ 25 - 1)
      (postKickAnalyticTaylorCoefficientGrid r d L
        (initializationPostFirstKickAnalyticTaylorCoefficientRadius
          n r B Aproj W B target expansion) step) epsilon) ≤
      ENNReal.ofReal netCharge := by
    rw [← ENNReal.ofReal_toReal (measure_ne_top _ _)]
    exact ENNReal.ofReal_le_ofReal hfine.1
  have hscore : μ (fullEntryEvent n r B B W B ∩
      compactifiedExactScoreEndpointSmallEvent target
        (logarithmicTailTolerance n (D + 4))) ≤
      ENNReal.ofReal (9 * logarithmicTailTolerance n D) :=
    (measure_mono inter_subset_right).trans hscoreTail
  have hdisk := fullHiddenDisk_calibrationBudgets_of_le_one n r hn0 hr0 hq hqOne.le
  have hsharp := measure_initializationFullHiddenDiskStrictLocalizedGoodEvent_compl_le_sharp
    (n := n) (r := r) (d := d) (L := L) (N := n ^ 25 - 1)
    (by omega : 1 ≤ n) hn0 hr0 target B B Aproj W B step epsilon expansion
    (logarithmicTailTolerance n (D + 4)) hW hquant.2 hrank
    hq hqOne.le (by norm_num : (0 : ℝ) < 1) hq
    hdisk.1 hdisk.2.1 hdisk.2.2 hentry hnet hscore
  simpa only [strictLocalizedCovarianceFineScheduledGoodEvent, r, q, B, W,
    Aproj, d, L, expansion, step, epsilon, netCharge, μ] using hsharp

#print axioms eventually_manuscriptDiskKickExpansion_le_width
#print axioms eventually_measure_strictLocalizedCovarianceFineScheduledGoodEvent_compl_le

end

end MMNNTrain
