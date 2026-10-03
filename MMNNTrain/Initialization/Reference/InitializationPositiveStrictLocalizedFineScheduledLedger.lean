import MMNNTrain.Initialization.Reference.InitializationPositiveStrictLocalizedSharpTail
import MMNNTrain.Initialization.Reference.InitializationStrictLocalizedCovarianceFineScheduledLedger

/-!
# Scheduled positive-cutoff disk-localized event

This reuses the fine analytic-net and exact-score schedule while changing
the source split to the positive renewal cutoff. The source Gaussian
allocation is a quarter of the shared tolerance, leaving room for the
two new positive-cutoff charges in the final scalar ledger.
-/

namespace MMNNTrain

open Filter MeasureTheory Set Topology
open scoped ENNReal

noncomputable section

/-- The fine scheduled event with a positive singular cutoff and rank-sized
high-source radius. -/
def positiveStrictLocalizedFineScheduledGoodEvent
    (target : RealTrigPolynomial) (Dnet : ℕ) (R D : ℝ) (n : ℕ) :
    Set (InitializationCoordinate n (logarithmicHiddenRank R n) → ℝ) :=
  let r := logarithmicHiddenRank R n
  let q := logarithmicTailTolerance n (D + 5)
  let deltaSource := q / 4
  let B := fullEntryGaussianTrainableThreshold n r q
  let W := fullEntryGaussianOuterThreshold n r q
  let Aproj := Real.sqrt (n : ℝ) * B + 1
  let d := analyticCurveNetTaylorDegree (41 + Dnet) n
  let L := analyticCurveNetPolynomialGridParameter 40 n
  let expansion := (Real.log (n : ℝ)) ^ (manuscriptLambdaExponent (D + 4) 1 1)
  let step := postKickMixedAnalyticCurveCanonicalStep
    target n r L B Aproj W B expansion
  let M := generalDeltaStrictTailDegree n r deltaSource 1 (1 / (n : ℝ) ^ 20)
  initializationFullHiddenDiskStrictLocalizedGoodEvent
    (d := d) (L := L) (N := n ^ 25 - 1) (M := M) (Ndisk := n)
    target B B Aproj W B step (postKickMixedRenewalHoeffdingAccuracy n)
      expansion (renewalScalePositiveStrictCutoff n r M)
      (initializationStrictHighFiniteRankGaussianSourceRadius r M W deltaSource)
      ((n : ℝ) ^ (-(1 : ℝ) / 10)) (logarithmicTailTolerance n (D + 4)) 2
      (complexDiskLatticeNodeThreshold r 2 n (q / 2))
      (complexDiskLatticeEnergyThreshold n r (q / 2))
      (initializationComplexDiskLatticeFullHiddenBiasThreshold n r q)

/-- All components of the positive-cutoff scheduled event have their
explicit additive probability charges at sufficiently large widths. -/
theorem eventually_measure_positiveStrictLocalizedFineScheduledGoodEvent_compl_le
    (target : RealTrigPolynomial) (Dnet : ℕ)
    {R D : ℝ} (hR : 2 ≤ R) (hD : 0 ≤ D) :
    ∀ᶠ n : ℕ in atTop,
      let r := logarithmicHiddenRank R n
      let q := logarithmicTailTolerance n (D + 5)
      let netCharge := Real.exp (-((n : ℝ) ^ ((1 : ℝ) / 5) / 4))
      (initializationProbabilitySpace n r :
        Measure (InitializationCoordinate n r → ℝ))
        (positiveStrictLocalizedFineScheduledGoodEvent target Dnet R D n)ᶜ ≤
      ENNReal.ofReal q + ENNReal.ofReal netCharge +
        ENNReal.ofReal (9 * logarithmicTailTolerance n D) +
        (ENNReal.ofReal (fullEntryGaussianFailureBudget n r
          (fullEntryGaussianTrainableThreshold n r q)
          (fullEntryGaussianTrainableThreshold n r q)
          (fullEntryGaussianOuterThreshold n r q)
          (fullEntryGaussianTrainableThreshold n r q)) + ENNReal.ofReal (q / 4)) +
        (ENNReal.ofReal (2 * (q / 4)) +
          ENNReal.ofReal ((4 / 3 : ℝ) * (n : ℝ) ^ (-(1 : ℝ) / 20))) +
        ENNReal.ofReal q := by
  have hexp := eventually_manuscriptDiskKickExpansion_le_width D
  have hfine := eventually_postKickProjectedAmplitudeFineNet_failure_and_operatorError
    target Dnet (by linarith : 0 < R) (by linarith : 0 ≤ D + 5)
      (fun n ↦ (Real.log (n : ℝ)) ^ (manuscriptLambdaExponent (D + 4) 1 1)) hexp
  have hfull := eventually_fullEntryGaussianFailureBudget_sharedQuantile_logarithmicRank_le
    (by linarith : 0 < R) (by linarith : 0 < D + 5)
  have hrankPos :=
    (tendsto_logarithmicHiddenRank_atTop (by linarith : 0 < R)).eventually
      (eventually_gt_atTop 0)
  have hqOne := eventually_logarithmicTailTolerance_lt
    (show 0 < D + 5 by linarith) zero_lt_one
  obtain ⟨_, _, _, _, hscoreTail⟩ :=
    exists_eventually_compactifiedExactScoreEndpointSmallEvent_le_diskNineLogTail
      hR hD target
  filter_upwards [eventually_ge_atTop 2, hfine, hfull, hrankPos, hqOne,
    hscoreTail] with n hn hfine hfull hrankPos hqOne hscoreTail
  dsimp only at hfine hfull hscoreTail ⊢
  let r := logarithmicHiddenRank R n
  let q := logarithmicTailTolerance n (D + 5)
  let deltaSource := q / 4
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
  have hdeltaSource : 0 < deltaSource := by dsimp [deltaSource]; positivity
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
  have hsharp := measure_initializationFullHiddenDiskStrictLocalizedGoodEvent_compl_le_positiveCutoff
    (n := n) (r := r) (d := d) (L := L) (N := n ^ 25 - 1)
    (by omega : 1 ≤ n) hn0 hr0 target B B Aproj W B step epsilon expansion
    (logarithmicTailTolerance n (D + 4)) hB hB hW hB
    hdeltaSource (by dsimp [deltaSource]; linarith [hqOne.le]) hq
    hdisk.1 hdisk.2.1 hdisk.2.2 hentry hnet hscore
  simpa only [positiveStrictLocalizedFineScheduledGoodEvent, r, q, deltaSource,
    B, W, Aproj, d, L, expansion, step, epsilon, netCharge, μ] using hsharp

#print axioms eventually_measure_positiveStrictLocalizedFineScheduledGoodEvent_compl_le

end

end MMNNTrain
