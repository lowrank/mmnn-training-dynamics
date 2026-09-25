import MMNNTrain.InitializationPositiveStrictLocalizedProjectionErrorScale
import MMNNTrain.InitializationStrictLocalizedCovarianceFineShrinkingShell

/-!
# Positive-cutoff fine event and the shrinking covariance shell

The scheduled event enters the same measurable shrinking shell as the
zero-cutoff event once its explicit finite-rank high-source radius obeys
the subpower cap. That cap is kept visible as the sole outstanding scalar
input to this geometric transfer.
-/

namespace MMNNTrain

open Filter Topology MeasureTheory Set

noncomputable section

/-- The positive-cutoff event enters the quadratic-log covariance shell
once its actual finite-rank high-source radius is subpower-bounded. -/
theorem eventually_positiveFineScheduledGoodEvent_mem_shrinkingEnvironmentShell_of_radiusCap
    (target : RealTrigPolynomial) (Dnet : ℕ)
    {R D : ℝ} (hR : 2 ≤ R) (hD : 0 ≤ D)
    (hcap : ∀ᶠ n : ℕ in atTop,
      let r := logarithmicHiddenRank R n
      let q := logarithmicTailTolerance n (D + 5)
      let W := fullEntryGaussianOuterThreshold n r q
      let M := generalDeltaStrictTailDegree n r (q / 4) 1 (1 / (n : ℝ) ^ 20)
      initializationStrictHighFiniteRankGaussianSourceRadius r M W (q / 4) ≤
        (n : ℝ) ^ ((1 : ℝ) / 40)) :
    ∀ᶠ n : ℕ in atTop, ∀ z : InitializationCoordinate n (logarithmicHiddenRank R n) → ℝ,
      z ∈ positiveStrictLocalizedFineScheduledGoodEvent target Dnet R D n →
        initializationActualStrictEnvironmentHigh
          (generalDeltaStrictTailDegree n (logarithmicHiddenRank R n)
            (logarithmicTailTolerance n (D + 5) / 4) 1 (1 / (n : ℝ) ^ 20))
          (renewalScalePositiveStrictCutoff n (logarithmicHiddenRank R n)
            (generalDeltaStrictTailDegree n (logarithmicHiddenRank R n)
              (logarithmicTailTolerance n (D + 5) / 4) 1 (1 / (n : ℝ) ^ 20))) z ∈
          strictLocalizedCovarianceFineShrinkingEnvironmentShell target Dnet R D n := by
  have herror := eventually_positiveCutoff_projectionChordError_le_one_of_highRadiusCap
    target R (manuscriptLambdaExponent (D + 4) 1 1) (D + 5) (by linarith)
  have hslack := eventually_initialHiddenDiskEnvelope_add_scaledSchurRoot_add_one_le_kickScore
    (by linarith : 0 < R) (D + 5) (D + 4) 1 1
      (by linarith) (by norm_num) (by norm_num)
  have hrank :=
    (tendsto_logarithmicHiddenRank_atTop (by linarith : 0 < R)).eventually
      (eventually_ge_atTop 1)
  filter_upwards [eventually_ge_atTop 5, hcap, herror, hslack, hrank] with
    n hn hcap herror hslack hrank
  dsimp only at hcap herror hslack ⊢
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
  let M := generalDeltaStrictTailDegree n r (q / 4) 1 (1 / (n : ℝ) ^ 20)
  let tau := renewalScalePositiveStrictCutoff n r M
  let highRadius := initializationStrictHighFiniteRankGaussianSourceRadius r M W (q / 4)
  let complementRadius := (n : ℝ) ^ (-(1 : ℝ) / 10)
  let u := logarithmicTailTolerance n (D + 4)
  let nodeBound := complexDiskLatticeNodeThreshold r 2 n (q / 2)
  let energyBound := complexDiskLatticeEnergyThreshold n r (q / 2)
  let biasBound := initializationComplexDiskLatticeFullHiddenBiasThreshold n r q
  let C := initializationComplexDiskLatticeFullHiddenEnvelope n 2 n
    nodeBound energyBound biasBound
  let K := Real.sqrt (6144 * Real.pi * (r : ℝ)) * (Real.log (n : ℝ)) ^ 2
  let error := (r : ℝ) * |expansion| *
    (complementRadius * (B + target.coefficientSum + 2 * highRadius + complementRadius))
  have hB : 0 ≤ B := Real.sqrt_nonneg _
  have hAproj : Real.sqrt (n : ℝ) * B < Aproj := by dsimp [Aproj]; linarith
  have hhigh : 0 ≤ highRadius := by
    dsimp [highRadius, initializationStrictHighFiniteRankGaussianSourceRadius,
      initializationStrictHighFiniteRankGaussianAmplitudeRadius]
    positivity
  have hcomp : 0 ≤ complementRadius := by dsimp [complementRadius]; positivity
  have hnode : 0 ≤ nodeBound := Real.sqrt_nonneg _
  have hbias : 0 ≤ biasBound := Real.sqrt_nonneg _
  have hC : 0 ≤ C :=
    initializationComplexDiskLatticeFullHiddenEnvelope_nonneg n 2 n
      nodeBound energyBound biasBound (by norm_num) (by omega) hnode hbias
  have hu : 0 ≤ u :=
    (logarithmicTailTolerance_pos (by omega) (D + 4)).le
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have herror' : error ≤ 1 := by
    simpa only [error, r, q, B, W, M, highRadius, expansion,
      complementRadius] using herror highRadius hhigh (by
        simpa only [highRadius, M, W, q, r] using hcap)
  have hslack' : C + Real.sqrt (6144 * Real.pi) * (Real.log (n : ℝ)) ^ 2 + 1 ≤
      expansion * u := by
    simpa only [C, r, q, nodeBound, energyBound, biasBound, expansion, u]
      using hslack
  have hexp0 : 0 ≤ expansion := by
    dsimp only [expansion]
    exact Real.rpow_nonneg (Real.log_nonneg (by exact_mod_cast
      (show 1 ≤ n by omega))) _
  have hdominance : Real.sqrt (r : ℝ) * C + K + error ≤
      Real.sqrt (r : ℝ) * |expansion| * u := by
    exact projectedChordMargin_of_unit_error_scaled r C expansion u error
      (Real.log (n : ℝ)) hrank hexp0 herror' hslack'
  have hbracket : 0 ≤ B + target.coefficientSum + 2 * highRadius +
      complementRadius := by
    linarith [target.coefficientSum_nonneg]
  have herror0 : 0 ≤ error := by
    dsimp only [error]
    exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (abs_nonneg _))
      (mul_nonneg hcomp hbracket)
  have hscore : 0 ≤ Real.sqrt (r : ℝ) * |expansion| * Real.sqrt (u ^ 2) -
      Real.sqrt ((r : ℝ) * C ^ 2) := by
    rw [Real.sqrt_sq_eq_abs, abs_of_nonneg hu,
      Real.sqrt_mul (Nat.cast_nonneg r), Real.sqrt_sq_eq_abs, abs_of_nonneg hC]
    linarith
  have hlow : Real.sqrt (K ^ 2) + error ≤
      Real.sqrt ((Real.sqrt (r : ℝ) * |expansion| * Real.sqrt (u ^ 2) -
        Real.sqrt ((r : ℝ) * C ^ 2)) ^ 2) := by
    exact scaledSchurRoot_disk_projection_margin r hC hu herror0 hK hdominance
  change z ∈ initializationFullHiddenDiskStrictLocalizedGoodEvent
    (d := d) (L := L) (N := n ^ 25 - 1) (M := M) (Ndisk := n)
    target B B Aproj W B step epsilon expansion tau highRadius complementRadius
      u 2 nodeBound energyBound biasBound at hz
  change initializationActualStrictEnvironmentHigh M tau z ∈
    initializationPostKickStrictReferenceLocalizedCovarianceEnvironmentShell
      d L (n ^ 25 - 1) target B Aproj W B step epsilon expansion
      (initializationPostKickStrictProjectionChordLowerEnvironmentShell
        target expansion (K ^ 2))
  exact initializationFullHiddenDiskStrictLocalizedGoodEvent_mem_covarianceShell
    target B B Aproj W B step epsilon expansion tau highRadius complementRadius u
      (K ^ 2) 2 nodeBound energyBound biasBound (by omega) hB hAproj hB
      hhigh hcomp (by norm_num) (by omega) (by norm_num) hnode hbias hu
      (sq_nonneg _) hscore (by simpa only [C, K, error] using hlow) hz

/-- The positive-cutoff sample-selected shrinking shell inherits the full
ten-tolerance probability ledger, subject only to the actual radius cap. -/
theorem eventually_measure_positiveFineShrinkingEnvironmentShell_failure_le_tenLogTail_of_radiusCap
    (target : RealTrigPolynomial) (Dnet : ℕ)
    {R D : ℝ} (hR : 2 ≤ R) (hD : 0 ≤ D)
    (hcap : ∀ᶠ n : ℕ in atTop,
      let r := logarithmicHiddenRank R n
      let q := logarithmicTailTolerance n (D + 5)
      let W := fullEntryGaussianOuterThreshold n r q
      let M := generalDeltaStrictTailDegree n r (q / 4) 1 (1 / (n : ℝ) ^ 20)
      initializationStrictHighFiniteRankGaussianSourceRadius r M W (q / 4) ≤
        (n : ℝ) ^ ((1 : ℝ) / 40)) :
    ∀ᶠ n : ℕ in atTop,
      let r := logarithmicHiddenRank R n
      let q := logarithmicTailTolerance n (D + 5)
      let M := generalDeltaStrictTailDegree n r (q / 4) 1 (1 / (n : ℝ) ^ 20)
      (initializationProbabilitySpace n r :
        Measure (InitializationCoordinate n r → ℝ))
        {z | initializationActualStrictEnvironmentHigh M
          (renewalScalePositiveStrictCutoff n r M) z ∉
            strictLocalizedCovarianceFineShrinkingEnvironmentShell target Dnet R D n} ≤
        ENNReal.ofReal (10 * logarithmicTailTolerance n D) := by
  have hgood := eventually_positiveFineScheduledGoodEvent_mem_shrinkingEnvironmentShell_of_radiusCap
    target Dnet hR hD hcap
  have hprob :=
    eventually_measure_positiveStrictLocalizedFineScheduledGoodEvent_compl_le_tenLogTail
      target Dnet hR hD
  filter_upwards [hgood, hprob] with n hgood hprob
  dsimp only at hgood ⊢
  exact (measure_mono (show
      {z | initializationActualStrictEnvironmentHigh
        (generalDeltaStrictTailDegree n (logarithmicHiddenRank R n)
          (logarithmicTailTolerance n (D + 5) / 4) 1 (1 / (n : ℝ) ^ 20))
        (renewalScalePositiveStrictCutoff n (logarithmicHiddenRank R n)
          (generalDeltaStrictTailDegree n (logarithmicHiddenRank R n)
            (logarithmicTailTolerance n (D + 5) / 4) 1 (1 / (n : ℝ) ^ 20))) z ∉
          strictLocalizedCovarianceFineShrinkingEnvironmentShell target Dnet R D n} ⊆
        (positiveStrictLocalizedFineScheduledGoodEvent target Dnet R D n)ᶜ from by
      intro z hz hzgood
      exact hz (hgood z hzgood))).trans hprob

/-- Failure of the actual positive-cutoff strict-reference covariance bound
at the inverse-square-logarithmic scale. -/
def positiveFineStrictReferenceCovarianceBadEvent
    (target : RealTrigPolynomial) (R D : ℝ) (n : ℕ) :
    Set (InitializationCoordinate n (logarithmicHiddenRank R n) → ℝ) :=
  let r := logarithmicHiddenRank R n
  let q := logarithmicTailTolerance n (D + 5)
  let expansion := (Real.log (n : ℝ)) ^ (manuscriptLambdaExponent (D + 4) 1 1)
  let M := generalDeltaStrictTailDegree n r (q / 4) 1 (1 / (n : ℝ) ^ 20)
  let tau := renewalScalePositiveStrictCutoff n r M
  {z | ¬ ‖finiteSourceFeatureCovariance
    (initializationPostFirstKickStrictReferenceCandidateFeatureMap target
      (etaKick n r expansion)
      (initializationActualStrictEnvironmentHigh (n := n) (r := r) M tau z).1
      (initializationActualStrictEnvironmentHigh (n := n) (r := r) M tau z).2)‖ ≤
    logarithmicTailTolerance n 2 / 64}

/-- The positive-cutoff strict-reference covariance inherits the same
ten-tolerance failure bound once the explicit high-source radius fits. -/
theorem eventually_measure_positiveFineStrictReferenceCovarianceBadEvent_le_tenLogTail_of_radiusCap
    (target : RealTrigPolynomial) (Dnet : ℕ)
    {R D : ℝ} (hR : 2 ≤ R) (hD : 0 ≤ D)
    (hcap : ∀ᶠ n : ℕ in atTop,
      let r := logarithmicHiddenRank R n
      let q := logarithmicTailTolerance n (D + 5)
      let W := fullEntryGaussianOuterThreshold n r q
      let M := generalDeltaStrictTailDegree n r (q / 4) 1 (1 / (n : ℝ) ^ 20)
      initializationStrictHighFiniteRankGaussianSourceRadius r M W (q / 4) ≤
        (n : ℝ) ^ ((1 : ℝ) / 40)) :
    ∀ᶠ n : ℕ in atTop,
      let r := logarithmicHiddenRank R n
      (initializationProbabilitySpace n r :
        Measure (InitializationCoordinate n r → ℝ))
        (positiveFineStrictReferenceCovarianceBadEvent target R D n) ≤
          ENNReal.ofReal (10 * logarithmicTailTolerance n D) := by
  have hfailure :=
    eventually_measure_positiveFineShrinkingEnvironmentShell_failure_le_tenLogTail_of_radiusCap
      target Dnet hR hD hcap
  have hcov := eventually_fineShrinkingEnvironmentShell_covariance_le_inverseLogSq
    target Dnet hR hD
  filter_upwards [hfailure, hcov] with n hfailure hcov
  dsimp only at hfailure hcov ⊢
  let r := logarithmicHiddenRank R n
  let q := logarithmicTailTolerance n (D + 5)
  let M := generalDeltaStrictTailDegree n r (q / 4) 1 (1 / (n : ℝ) ^ 20)
  let tau := renewalScalePositiveStrictCutoff n r M
  let expansion := (Real.log (n : ℝ)) ^ (manuscriptLambdaExponent (D + 4) 1 1)
  have hsubset : positiveFineStrictReferenceCovarianceBadEvent target R D n ⊆
      {z | initializationActualStrictEnvironmentHigh M tau z ∉
        strictLocalizedCovarianceFineShrinkingEnvironmentShell target Dnet R D n} := by
    intro z hz hzin
    dsimp only [positiveFineStrictReferenceCovarianceBadEvent, r, q, M, tau,
      expansion] at hz
    exact hz (hcov _ _ hzin)
  exact (measure_mono hsubset).trans hfailure

#print axioms eventually_positiveFineScheduledGoodEvent_mem_shrinkingEnvironmentShell_of_radiusCap
#print axioms eventually_measure_positiveFineShrinkingEnvironmentShell_failure_le_tenLogTail_of_radiusCap
#print axioms eventually_measure_positiveFineStrictReferenceCovarianceBadEvent_le_tenLogTail_of_radiusCap

end

end MMNNTrain
