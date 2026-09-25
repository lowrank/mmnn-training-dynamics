import MMNNTrain.InitializationStrictLocalizedCovarianceFineEnvironmentShell
import MMNNTrain.InitializationInitialHiddenDiskScaledSchurMargin

/-!
# Shrinking covariance shell on the fine shared-Gaussian event

The strengthened disk chord floor and fine projected-cap net jointly give a
Borel exposed-pair shell whose strict-reference covariance is of order
`(log n)⁻²`.  The shell retains the ten-tolerance failure charge of the
original fine event.
-/

namespace MMNNTrain

open Filter Topology MeasureTheory Set

noncomputable section

/-- The fine exposed-pair shell at the quadratic-log chord floor. -/
def strictLocalizedCovarianceFineShrinkingEnvironmentShell
    (target : RealTrigPolynomial) (Dnet : ℕ) (R D : ℝ) (n : ℕ) :
    Set (NonAmplitudeEnvironment n (logarithmicHiddenRank R n) ×
      InitialAmplitudeEuclideanSpace n) :=
  let r := logarithmicHiddenRank R n
  let q := logarithmicTailTolerance n (D + 5)
  let B := fullEntryGaussianTrainableThreshold n r q
  let W := fullEntryGaussianOuterThreshold n r q
  let Aproj := Real.sqrt (n : ℝ) * B + 1
  let d := analyticCurveNetTaylorDegree (41 + Dnet) n
  let L := analyticCurveNetPolynomialGridParameter 40 n
  let expansion := (Real.log (n : ℝ)) ^ (manuscriptLambdaExponent (D + 4) 1 1)
  let step := postKickMixedAnalyticCurveCanonicalStep target n r L B Aproj W B expansion
  let K := Real.sqrt (6144 * Real.pi * (r : ℝ)) * (Real.log (n : ℝ)) ^ 2
  initializationPostKickStrictReferenceLocalizedCovarianceEnvironmentShell
    d L (n ^ 25 - 1) target B Aproj W B step
      (postKickMixedRenewalHoeffdingAccuracy n) expansion
      (initializationPostKickStrictProjectionChordLowerEnvironmentShell
        target expansion (K ^ 2))

theorem measurableSet_strictLocalizedCovarianceFineShrinkingEnvironmentShell
    (target : RealTrigPolynomial) (Dnet : ℕ) (R D : ℝ) (n : ℕ) :
    MeasurableSet (strictLocalizedCovarianceFineShrinkingEnvironmentShell
      target Dnet R D n) := by
  unfold strictLocalizedCovarianceFineShrinkingEnvironmentShell
  exact measurableSet_initializationPostKickStrictProjectionLocalizedCovarianceEnvironmentShell
    target _ _ _ _ _ _ _ _

/-- Every fine good sample belongs to the stronger, shrinking shell. -/
theorem eventually_fineScheduledGoodEvent_mem_shrinkingEnvironmentShell
    (target : RealTrigPolynomial) (Dnet : ℕ)
    {R D : ℝ} (hR : 2 ≤ R) (hD : 0 ≤ D) :
    ∀ᶠ n : ℕ in atTop, ∀ z : InitializationCoordinate n (logarithmicHiddenRank R n) → ℝ,
      z ∈ strictLocalizedCovarianceFineScheduledGoodEvent target Dnet R D n →
        initializationActualStrictEnvironmentHigh
          (generalDeltaStrictTailDegree n (logarithmicHiddenRank R n)
            (logarithmicTailTolerance n (D + 5)) 1 (1 / (n : ℝ) ^ 20)) 0 z ∈
          strictLocalizedCovarianceFineShrinkingEnvironmentShell target Dnet R D n := by
  have hmargin := eventually_initialHiddenDisk_scaledProjectedChordMarginPremises_sharedGaussian
    target (by linarith : 0 < R) (D + 5) (D + 5) (D + 4) 1 1
      (by linarith) (by linarith) (by norm_num) (by norm_num)
  filter_upwards [eventually_ge_atTop 5, hmargin] with n hn hmargin
  dsimp only at hmargin ⊢
  intro z hz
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
  let highRadius := (n : ℝ) ^ 3 + 1 / (n : ℝ) ^ 10
  let complementRadius := 1 / (n : ℝ) ^ 10
  let u := logarithmicTailTolerance n (D + 4)
  let nodeBound := complexDiskLatticeNodeThreshold r 2 n (q / 2)
  let energyBound := complexDiskLatticeEnergyThreshold n r (q / 2)
  let biasBound := initializationComplexDiskLatticeFullHiddenBiasThreshold n r q
  let K := Real.sqrt (6144 * Real.pi * (r : ℝ)) * (Real.log (n : ℝ)) ^ 2
  have hB : 0 ≤ B := Real.sqrt_nonneg _
  have hAproj : Real.sqrt (n : ℝ) * B < Aproj := by dsimp [Aproj]; linarith
  have hhigh : 0 ≤ highRadius := by dsimp [highRadius]; positivity
  have hcomp : 0 ≤ complementRadius := by dsimp [complementRadius]; positivity
  have hnode : 0 ≤ nodeBound := by
    dsimp [nodeBound, complexDiskLatticeNodeThreshold]
    exact Real.sqrt_nonneg _
  have hbias : 0 ≤ biasBound := by
    dsimp [biasBound, initializationComplexDiskLatticeFullHiddenBiasThreshold]
    exact Real.sqrt_nonneg _
  have hu : 0 ≤ u := (logarithmicTailTolerance_pos (by omega) (D + 4)).le
  have hlower : 0 ≤ K ^ 2 := sq_nonneg _
  change z ∈ initializationFullHiddenDiskStrictLocalizedGoodEvent
    (d := d) (L := L) (N := n ^ 25 - 1)
    (M := generalDeltaStrictTailDegree n r q 1 (1 / (n : ℝ) ^ 20))
    (Ndisk := n) target B B Aproj W B step epsilon expansion 0
      highRadius complementRadius u 2 nodeBound energyBound biasBound at hz
  change initializationActualStrictEnvironmentHigh
    (generalDeltaStrictTailDegree n r q 1 (1 / (n : ℝ) ^ 20)) 0 z ∈
    initializationPostKickStrictReferenceLocalizedCovarianceEnvironmentShell
      d L (n ^ 25 - 1) target B Aproj W B step epsilon expansion
      (initializationPostKickStrictProjectionChordLowerEnvironmentShell
        target expansion (K ^ 2))
  exact initializationFullHiddenDiskStrictLocalizedGoodEvent_mem_covarianceShell
    target B B Aproj W B step epsilon expansion 0 highRadius complementRadius u
      (K ^ 2) 2 nodeBound energyBound biasBound (by omega) hB hAproj hB hhigh hcomp
      (by norm_num) (by omega) (by norm_num) hnode hbias hu hlower
      hmargin.1 hmargin.2 hz

/-- The strict-reference covariance is uniformly inverse-square-logarithmic
on the entire Borel exposed-pair shell. -/
theorem eventually_fineShrinkingEnvironmentShell_covariance_le_inverseLogSq
    (target : RealTrigPolynomial) (Dnet : ℕ)
    {R D : ℝ} (hR : 2 ≤ R) (hD : 0 ≤ D) :
    ∀ᶠ n : ℕ in atTop,
      let r := logarithmicHiddenRank R n
      let expansion := (Real.log (n : ℝ)) ^ (manuscriptLambdaExponent (D + 4) 1 1)
      ∀ (e : NonAmplitudeEnvironment n r) (high : InitialAmplitudeEuclideanSpace n),
        (e, high) ∈ strictLocalizedCovarianceFineShrinkingEnvironmentShell
          target Dnet R D n →
        ‖finiteSourceFeatureCovariance
          (initializationPostFirstKickStrictReferenceCandidateFeatureMap target
            (etaKick n r expansion) e high)‖ ≤ logarithmicTailTolerance n 2 / 64 := by
  have hexp := eventually_manuscriptDiskKickExpansion_le_width D
  have herror := eventually_postKickProjectedAmplitudeFineNetOperatorError_le_inverseLogSqShare
    target Dnet (R := R) (by linarith : 0 ≤ D + 5)
      (fun n ↦ (Real.log (n : ℝ)) ^ (manuscriptLambdaExponent (D + 4) 1 1)) hexp
  have hrankPos :=
    (tendsto_logarithmicHiddenRank_atTop (by linarith : 0 < R)).eventually
      (eventually_gt_atTop 0)
  filter_upwards [eventually_ge_atTop 5, hrankPos, herror] with n hn hrankPos herror
  dsimp only at herror ⊢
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
  let κ := logarithmicTailTolerance n 2
  let K := Real.sqrt (6144 * Real.pi * (r : ℝ)) * (Real.log (n : ℝ)) ^ 2
  have hn0 : n ≠ 0 := by omega
  have hr0 : r ≠ 0 := by dsimp only [r]; omega
  have hN : 0 < n ^ 25 - 1 := by
    have hp : 1 < n ^ 25 := Nat.one_lt_pow (by omega) (by omega)
    omega
  have hB : 0 ≤ B := Real.sqrt_nonneg _
  have hW : 0 ≤ W := Real.sqrt_nonneg _
  have hAproj0 : 0 ≤ Aproj := by dsimp [Aproj]; positivity
  have hstepReach := postKickMixedAnalyticCurve_manuscriptCanonicalStep_calibration
    target 38 0 n r (expansion := expansion) (by omega : 2 ≤ n)
      hB hAproj0 hW hB
  have hstep : 0 < step := by
    simpa only [step, L, show 38 + 0 + 2 = 40 by omega] using hstepReach.1
  have hreach : 2 * initializationPostFirstKickAnalyticTaylorCoefficientRadius
      n r B Aproj W B target expansion ≤ step * L := by
    simpa only [step, L, show 38 + 0 + 2 = 40 by omega] using hstepReach.2.1
  have hepsilon : 0 ≤ epsilon := by
    dsimp [epsilon, postKickMixedRenewalHoeffdingAccuracy]
    positivity
  have hκ : 0 < κ := logarithmicTailTolerance_pos (by omega) 2
  have hlog : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast
    (show 1 < n by omega))
  have hlower : 0 < K ^ 2 := by
    have hrReal : 0 < (r : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hr0
    dsimp [K]
    positivity
  have hgrowth : 6144 * Real.pi * (r : ℝ) ≤ K ^ 2 * κ ^ 2 := by
    have heq := scaledSchurLower_mul_inverseLogSq_sq r hlog
    have hκeq : κ = 1 / (Real.log (n : ℝ)) ^ 2 := by
      dsimp only [κ, logarithmicTailTolerance]
      rw [Real.rpow_neg hlog.le, ← one_div, Real.rpow_two]
    rw [hκeq]
    exact heq.ge
  change ∀ (e : NonAmplitudeEnvironment n r) (high : InitialAmplitudeEuclideanSpace n),
    (e, high) ∈ initializationPostKickStrictReferenceLocalizedCovarianceEnvironmentShell
      d L (n ^ 25 - 1) target B Aproj W B step epsilon expansion
        (initializationPostKickStrictProjectionChordLowerEnvironmentShell
          target expansion (K ^ 2)) →
    ‖finiteSourceFeatureCovariance
      (initializationPostFirstKickStrictReferenceCandidateFeatureMap target
        (etaKick n r expansion) e high)‖ ≤ κ / 64
  exact finiteSourceFeatureCovariance_strictReferenceCandidate_le_scaled_on_localizedShell
    hn0 hr0 hN target expansion hB hAproj0 hW hB hstep hepsilon hreach
      hlower hκ hgrowth herror (by intro e high hh; exact hh)

/-- Failure to select the shrinking shell inherits the fine good-event tail. -/
theorem eventually_measure_fineShrinkingEnvironmentShell_failure_le_tenLogTail
    (target : RealTrigPolynomial) (Dnet : ℕ)
    {R D : ℝ} (hR : 2 ≤ R) (hD : 0 ≤ D) :
    ∀ᶠ n : ℕ in atTop,
      let r := logarithmicHiddenRank R n
      let q := logarithmicTailTolerance n (D + 5)
      let M := generalDeltaStrictTailDegree n r q 1 (1 / (n : ℝ) ^ 20)
      (initializationProbabilitySpace n r :
        Measure (InitializationCoordinate n r → ℝ))
        {z | initializationActualStrictEnvironmentHigh M 0 z ∉
          strictLocalizedCovarianceFineShrinkingEnvironmentShell target Dnet R D n} ≤
        ENNReal.ofReal (10 * logarithmicTailTolerance n D) := by
  have hgood := eventually_fineScheduledGoodEvent_mem_shrinkingEnvironmentShell
    target Dnet hR hD
  have hprob :=
    eventually_measure_strictLocalizedCovarianceFineScheduledGoodEvent_compl_le_tenLogTail
      target Dnet hR hD
  filter_upwards [hgood, hprob] with n hgood hprob
  dsimp only at hgood ⊢
  exact (measure_mono (show
      {z | initializationActualStrictEnvironmentHigh
        (generalDeltaStrictTailDegree n (logarithmicHiddenRank R n)
          (logarithmicTailTolerance n (D + 5)) 1 (1 / (n : ℝ) ^ 20)) 0 z ∉
            strictLocalizedCovarianceFineShrinkingEnvironmentShell target Dnet R D n} ⊆
        (strictLocalizedCovarianceFineScheduledGoodEvent target Dnet R D n)ᶜ from by
      intro z hz hzgood
      exact hz (hgood z hzgood))).trans hprob

#print axioms eventually_fineScheduledGoodEvent_mem_shrinkingEnvironmentShell
#print axioms eventually_fineShrinkingEnvironmentShell_covariance_le_inverseLogSq
#print axioms eventually_measure_fineShrinkingEnvironmentShell_failure_le_tenLogTail

end

end MMNNTrain
