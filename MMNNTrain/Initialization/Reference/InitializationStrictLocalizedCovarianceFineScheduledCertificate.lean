import MMNNTrain.Initialization.Reference.InitializationStrictLocalizedCovarianceFineScheduledLedger
import MMNNTrain.Initialization.Fields.Score.InitializationInitialHiddenDiskStrictLocalizedCovariance

/-!
# Fine-scheduled actual strict-reference covariance certificate

The fine analytic net and the disk-controlled chord margin meet every scalar
premise of the existing localized Schur certificate on the same sample event.
-/

namespace MMNNTrain

open Filter Topology MeasureTheory

noncomputable section

/-- Every sample in the fine disk-localized event has the actual post-kick
strict-reference finite-source covariance bounded by `1/64`. -/
theorem eventually_strictLocalizedCovarianceFineScheduledGoodEvent_covariance_le_one_div_64
    (target : RealTrigPolynomial) (Dnet : ℕ)
    {R D : ℝ} (hR : 2 ≤ R) (hD : 0 ≤ D) :
    ∀ᶠ n : ℕ in atTop,
      let r := logarithmicHiddenRank R n
      let q := logarithmicTailTolerance n (D + 5)
      let expansion := (Real.log (n : ℝ)) ^
        (manuscriptLambdaExponent (D + 4) 1 1)
      let M := generalDeltaStrictTailDegree n r q 1 (1 / (n : ℝ) ^ 20)
      ∀ z : InitializationCoordinate n r → ℝ,
        z ∈ strictLocalizedCovarianceFineScheduledGoodEvent target Dnet R D n →
        ‖finiteSourceFeatureCovariance
          (initializationPostFirstKickStrictReferenceCandidateFeatureMap target
            (etaKick n r expansion)
            (initializationActualStrictEnvironmentHigh (n := n) (r := r) M 0 z).1
            (initializationActualStrictEnvironmentHigh (n := n) (r := r) M 0 z).2)‖ ≤
          1 / 64 := by
  have hexp := eventually_manuscriptDiskKickExpansion_le_width D
  have herror := eventually_postKickProjectedAmplitudeFineNetOperatorError_le_one_div_128
    target Dnet (R := R) (by linarith : 0 ≤ D + 5)
      (fun n ↦ (Real.log (n : ℝ)) ^ (manuscriptLambdaExponent (D + 4) 1 1)) hexp
  have hmargin := eventually_initialHiddenDisk_strictProjectedChordMarginPremises_sharedGaussian
    target (by linarith : 0 < R) (D + 5) (D + 5) (D + 4) 1 1
      (by linarith) (by linarith) (by norm_num) (by norm_num)
  have hrankPos :=
    (tendsto_logarithmicHiddenRank_atTop (by linarith : 0 < R)).eventually
      (eventually_gt_atTop 0)
  filter_upwards [eventually_ge_atTop 5, hrankPos, herror, hmargin]
    with n hn hrankPos herror hmargin
  dsimp only at herror hmargin ⊢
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
  have hn0 : n ≠ 0 := by omega
  have hr0 : r ≠ 0 := by dsimp only [r]; omega
  have hN : 0 < n ^ 25 - 1 := by
    have hp : 1 < n ^ 25 := Nat.one_lt_pow (by omega) (by omega)
    omega
  have hB : 0 ≤ B := Real.sqrt_nonneg _
  have hW : 0 ≤ W := Real.sqrt_nonneg _
  have hAproj : Real.sqrt (n : ℝ) * B < Aproj := by dsimp [Aproj]; linarith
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
  have hlower : 0 < postKickPopulationGaussianCanonicalLowerChordThreshold r := by
    unfold postKickPopulationGaussianCanonicalLowerChordThreshold
    have hrReal : 0 < (r : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hr0
    positivity
  have hhigh : 0 ≤ highRadius := by dsimp [highRadius]; positivity
  have hcomp : 0 ≤ complementRadius := by dsimp [complementRadius]; positivity
  have hnode : 0 ≤ nodeBound := by
    dsimp [nodeBound, complexDiskLatticeNodeThreshold]
    exact Real.sqrt_nonneg _
  have hbias : 0 ≤ biasBound := by
    dsimp [biasBound, initializationComplexDiskLatticeFullHiddenBiasThreshold]
    exact Real.sqrt_nonneg _
  have hu : 0 ≤ u := (logarithmicTailTolerance_pos (by omega) (D + 4)).le
  change z ∈ initializationFullHiddenDiskStrictLocalizedGoodEvent
    (d := d) (L := L) (N := n ^ 25 - 1)
    (M := generalDeltaStrictTailDegree n r q 1 (1 / (n : ℝ) ^ 20))
    (Ndisk := n) target B B Aproj W B step epsilon expansion 0
      highRadius complementRadius u 2 nodeBound energyBound biasBound at hz
  exact initializationActualStrictReferenceCandidateCovariance_le_one_div_64_of_diskLocalizedGoodEvent
    target B B Aproj W B step epsilon expansion 0 highRadius complementRadius u
      (postKickPopulationGaussianCanonicalLowerChordThreshold r) 2
      nodeBound energyBound biasBound hn0 hr0 hN hB hAproj hAproj0 hB hW hB
      hstep hepsilon hreach hlower (le_refl _)
      herror hhigh hcomp (by norm_num) (by omega) (by norm_num) hnode hbias
      hu hmargin.1 hmargin.2 hz

/-- Failure of the actual post-kick strict-reference covariance threshold
under the shared Gaussian and strict source-tail schedule. -/
def strictLocalizedCovarianceFineScheduledBadEvent
    (target : RealTrigPolynomial) (R D : ℝ) (n : ℕ) :
    Set (InitializationCoordinate n (logarithmicHiddenRank R n) → ℝ) :=
  let r := logarithmicHiddenRank R n
  let q := logarithmicTailTolerance n (D + 5)
  let expansion := (Real.log (n : ℝ)) ^ (manuscriptLambdaExponent (D + 4) 1 1)
  let M := generalDeltaStrictTailDegree n r q 1 (1 / (n : ℝ) ^ 20)
  {z | ¬ ‖finiteSourceFeatureCovariance
    (initializationPostFirstKickStrictReferenceCandidateFeatureMap target
      (etaKick n r expansion)
      (initializationActualStrictEnvironmentHigh (n := n) (r := r) M 0 z).1
      (initializationActualStrictEnvironmentHigh (n := n) (r := r) M 0 z).2)‖ ≤
    1 / 64}

/-- The actual strict-reference covariance failure inherits the entire
unconditional fine-net, disk, source, and exact-score ledger. -/
theorem eventually_measure_strictLocalizedCovarianceFineScheduledBadEvent_le
    (target : RealTrigPolynomial) (Dnet : ℕ)
    {R D : ℝ} (hR : 2 ≤ R) (hD : 0 ≤ D) :
    ∀ᶠ n : ℕ in atTop,
      let r := logarithmicHiddenRank R n
      let q := logarithmicTailTolerance n (D + 5)
      let netCharge := Real.exp (-((n : ℝ) ^ ((1 : ℝ) / 5) / 4))
      (initializationProbabilitySpace n r :
        Measure (InitializationCoordinate n r → ℝ))
        (strictLocalizedCovarianceFineScheduledBadEvent target R D n) ≤
      ENNReal.ofReal q + ENNReal.ofReal netCharge +
        ENNReal.ofReal (9 * logarithmicTailTolerance n D) +
        ((ENNReal.ofReal q + ENNReal.ofReal (1 / (n : ℝ) ^ 2)) +
          (ENNReal.ofReal (2 * q) +
            ENNReal.ofReal ((1 / 3 : ℝ) / (n : ℝ) ^ 20))) +
        (ENNReal.ofReal (2 * q) +
          ENNReal.ofReal ((1 / 3 : ℝ) / (n : ℝ) ^ 20)) +
        ENNReal.ofReal q := by
  have hprob := eventually_measure_strictLocalizedCovarianceFineScheduledGoodEvent_compl_le
    target Dnet hR hD
  have hcert := eventually_strictLocalizedCovarianceFineScheduledGoodEvent_covariance_le_one_div_64
    target Dnet hR hD
  filter_upwards [hprob, hcert] with n hprob hcert
  dsimp only at hprob hcert ⊢
  have hbad : strictLocalizedCovarianceFineScheduledBadEvent target R D n ⊆
      (strictLocalizedCovarianceFineScheduledGoodEvent target Dnet R D n)ᶜ := by
    intro z hz hzgood
    exact hz (hcert z hzgood)
  exact (measure_mono hbad).trans hprob

#print axioms eventually_strictLocalizedCovarianceFineScheduledGoodEvent_covariance_le_one_div_64
#print axioms eventually_measure_strictLocalizedCovarianceFineScheduledBadEvent_le

end

end MMNNTrain
