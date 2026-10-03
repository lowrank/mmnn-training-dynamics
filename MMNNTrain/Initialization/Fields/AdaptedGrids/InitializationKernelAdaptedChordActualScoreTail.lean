import MMNNTrain.Initialization.Fields.AdaptedGrids.InitializationKernelAdaptedChordExactEnergyUnconditionalTail
import MMNNTrain.Initialization.Fields.Score.InitializationEnvironmentDependentActualCommonSectionVolumeAtlasSmallBall
import MMNNTrain.Initialization.Fields.Score.InitializationCompactifiedChordConditionalAmplitudeResidualUpperTail
import MMNNTrain.Initialization.EntryKick.Fields.InitializationPostKickMixedAnalyticCurveNetSchedule
import MMNNTrain.Initialization.Reference.InitializationReferenceCosineKernelAdaptedGeneralWidthScoreEnvironmentFiniteNetTail
import MMNNTrain.Initialization.ProbabilityBounds.InitializationSmallBallBudgetCalibration
import MMNNTrain.Initialization.Fields.AdaptedGrids.InitializationKernelAdaptedChordGridRankBoundedDegree
import MMNNTrain.Initialization.Fields.AdaptedGrids.InitializationKernelAdaptedChordGridCosineRate
import MMNNTrain.Initialization.EntryEvent.InitializationFullEntryResidualLogarithmicRadiusBound

/-!
# Uniform coefficient-energy tail to actual compactified score

The unconditional continuum coefficient-energy estimate controls every
compactified endpoint with one Taylor degree. The existing normal-volume
atlas converts its lower tail, together with a scalar upper tail, into a
small-ball estimate for the literal first-kick score.
-/

namespace MMNNTrain

open Filter MeasureTheory Set
open scoped ENNReal Real

noncomputable section

/-- The continuum energy floor admits an explicit positive atlas scale as soon
as the rank, the floor parameter, and the upper-energy ceiling are positive.
The remaining small-ball calibration concerns its quantitative size. -/
theorem compactifiedChordActualScore_atlasSigma_calibration
    {r : ℕ} (hr : 0 < r) {u energyCeiling : ℝ}
    (hu : 0 < u) (henergyCeiling : 0 < energyCeiling) :
    let sigma := kernelAdaptedCommonEnergyCanonicalSigma r 1 (u ^ 2 / 6) energyCeiling
    0 < sigma ∧
      sigma ^ 2 ≤
        ((outerWeightVariance r : ℝ) * (u ^ 2 / 6)) ^ 5 * (1 / 32 : ℝ) /
          (5 * (outerWeightVariance r : ℝ) * energyCeiling) ^ 4 ∧
      0 < 5 * (outerWeightVariance r : ℝ) * energyCeiling := by
  have hfloor : 0 < u ^ 2 / 6 := by positivity
  have hcalibration := kernelAdaptedCommonEnergyCanonicalSigma_calibration
    hr (by norm_num : (0 : ℝ) < 1) hfloor henergyCeiling
  exact ⟨hcalibration.1, hcalibration.2.2,
    kernelAdaptedCommonEnergy_traceScale_pos hr henergyCeiling⟩

/-- A rational atlas scale using only the common-energy cap. Its explicit
polynomial form avoids the unnecessary determinant minimum in later rate
comparisons. -/
def compactifiedChordActualScorePolynomialSigma
    (r : ℕ) (u energyCeiling : ℝ) : ℝ :=
  u ^ 5 / (1000000 * (r : ℝ) * energyCeiling ^ 2)

theorem compactifiedChordActualScorePolynomialSigma_calibration
    {r : ℕ} (hr : 1 ≤ r) {u energyCeiling : ℝ}
    (hu : 0 < u) (henergyCeiling : 0 < energyCeiling) :
    let sigma := compactifiedChordActualScorePolynomialSigma r u energyCeiling
    0 < sigma ∧ sigma ^ 2 ≤
      ((outerWeightVariance r : ℝ) * (u ^ 2 / 6)) ^ 5 * (1 / 32 : ℝ) /
        (5 * (outerWeightVariance r : ℝ) * energyCeiling) ^ 4 ∧
      0 < 5 * (outerWeightVariance r : ℝ) * energyCeiling := by
  have hrReal : 1 ≤ (r : ℝ) := by exact_mod_cast hr
  have hrPos : 0 < (r : ℝ) := by linarith
  have henergyPow : 0 < energyCeiling ^ 4 := pow_pos henergyCeiling _
  have hvariance : 0 < (outerWeightVariance r : ℝ) := by
    rw [outerWeightVariance_coe]
    positivity
  have hcap :
      ((outerWeightVariance r : ℝ) * (u ^ 2 / 6)) ^ 5 * (1 / 32 : ℝ) /
          (5 * (outerWeightVariance r : ℝ) * energyCeiling) ^ 4 =
        u ^ 10 / (466560000 * (r : ℝ) * energyCeiling ^ 4) := by
    rw [outerWeightVariance_coe]
    (field_simp; ring)
  have hsigmaSq : compactifiedChordActualScorePolynomialSigma r u energyCeiling ^ 2 =
      u ^ 10 / (1000000000000 * (r : ℝ) ^ 2 * energyCeiling ^ 4) := by
    unfold compactifiedChordActualScorePolynomialSigma
    ring
  have hrSq : (r : ℝ) ≤ (r : ℝ) ^ 2 := by nlinarith
  have hden : 466560000 * (r : ℝ) * energyCeiling ^ 4 ≤
      1000000000000 * (r : ℝ) ^ 2 * energyCeiling ^ 4 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hrSq) henergyPow.le]
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · unfold compactifiedChordActualScorePolynomialSigma
    positivity
  · rw [hsigmaSq, hcap]
    apply (div_le_div_iff₀ (by positivity) (by positivity)).2
    exact mul_le_mul_of_nonneg_left hden (pow_nonneg hu.le 10)
  · positivity

/-- The shared small-ball quantile at the polynomial atlas scale is an
explicit rational product; this is the scalar target for Taylor-error fit. -/
theorem compactifiedChordActualScorePolynomialSigma_sharedQuantile_eq
    (r : ℕ) (u energyCeiling q : ℝ) :
    initializationResidualFloorSharedQuantile
        (compactifiedChordActualScorePolynomialSigma r u energyCeiling) q =
      q * Real.sqrt (2 * Real.pi) * u ^ 5 /
        (32000000 * (r : ℝ) * energyCeiling ^ 2) := by
  unfold initializationResidualFloorSharedQuantile
    compactifiedChordActualScorePolynomialSigma
  ring

/-- A single scalar rank-rate inequality pays half of the explicit atlas
quantile after the polynomial width and energy bounds are inserted. -/
theorem compactifiedChordActualScore_polynomialSigma_taylorFit_of_rate
    {n r : ℕ} {u energyCeiling q qNext C err : ℝ}
    (hn : 1 ≤ n) (hr : 1 ≤ r) (hrUpper : (r : ℝ) ≤ 2 * (n : ℝ))
    (henergyCeiling : 0 < energyCeiling)
    (henergyBound : energyCeiling ≤ (n : ℝ) ^ 5)
    (hC : 0 < C) (hq : 0 < q) (hqNext : 0 < qNext)
    (huLower : qNext / (8 * C) ≤ u)
    (herrNonneg : 0 ≤ err)
    (herrBound : err ≤ 16 * (n : ℝ) ^ 9 * Real.exp (-((r : ℝ) / 16)))
    (hrate : (6144000000 * (8 * C) ^ 5) *
      ((n : ℝ) ^ 20 * Real.exp (-((r : ℝ) / 16))) ≤ q * qNext ^ 5) :
    Real.sqrt (5 : ℝ) * err ≤
      initializationResidualFloorSharedQuantile
        (compactifiedChordActualScorePolynomialSigma r u energyCeiling) q / 2 := by
  have hnReal : 1 ≤ (n : ℝ) := by exact_mod_cast hn
  have hrPos : 0 < (r : ℝ) := by exact_mod_cast hr
  have hsqrtFive : Real.sqrt (5 : ℝ) ≤ 3 := by
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)]
  have hsqrtPi : (1 : ℝ) ≤ Real.sqrt (2 * Real.pi) := by
    have hbase : (1 : ℝ) ≤ 2 * Real.pi := by
      have hpi := Real.pi_gt_three
      linarith
    simpa using Real.sqrt_le_sqrt hbase
  have hqU : qNext ≤ (8 * C) * u := by
    have h := (div_le_iff₀ (by positivity : 0 < 8 * C)).1 huLower
    nlinarith
  have huNonneg : 0 ≤ u :=
    (by positivity : 0 ≤ qNext / (8 * C)).trans huLower
  have hqUPow : qNext ^ 5 ≤ (8 * C) ^ 5 * u ^ 5 := by
    calc
      qNext ^ 5 ≤ ((8 * C) * u) ^ 5 := by gcongr
      _ = (8 * C) ^ 5 * u ^ 5 := by ring
  have hleft :
      (64000000 * Real.sqrt (5 : ℝ) * err * (r : ℝ) * energyCeiling ^ 2) *
          (8 * C) ^ 5 ≤
        (6144000000 * (8 * C) ^ 5) *
          ((n : ℝ) ^ 20 * Real.exp (-((r : ℝ) / 16))) := by
    calc
      (64000000 * Real.sqrt (5 : ℝ) * err * (r : ℝ) * energyCeiling ^ 2) *
          (8 * C) ^ 5 ≤
        (64000000 * 3 * (16 * (n : ℝ) ^ 9 *
          Real.exp (-((r : ℝ) / 16))) * (2 * (n : ℝ)) *
          ((n : ℝ) ^ 5) ^ 2) * (8 * C) ^ 5 := by gcongr
      _ = (6144000000 * (8 * C) ^ 5) *
          ((n : ℝ) ^ 20 * Real.exp (-((r : ℝ) / 16))) := by ring
  have hright :
      (6144000000 * (8 * C) ^ 5) *
          ((n : ℝ) ^ 20 * Real.exp (-((r : ℝ) / 16))) ≤
        (q * Real.sqrt (2 * Real.pi) * u ^ 5) * (8 * C) ^ 5 := by
    calc
      (6144000000 * (8 * C) ^ 5) *
          ((n : ℝ) ^ 20 * Real.exp (-((r : ℝ) / 16))) ≤ q * qNext ^ 5 := hrate
      _ ≤ q * ((8 * C) ^ 5 * u ^ 5) :=
        mul_le_mul_of_nonneg_left hqUPow hq.le
      _ = (q * u ^ 5) * (8 * C) ^ 5 := by ring
      _ ≤ (q * Real.sqrt (2 * Real.pi) * u ^ 5) * (8 * C) ^ 5 := by
        have hqSqrt : q ≤ q * Real.sqrt (2 * Real.pi) := by
          nlinarith [mul_nonneg (sub_nonneg.mpr hsqrtPi) hq.le]
        have hmul := mul_le_mul_of_nonneg_right hqSqrt (pow_nonneg huNonneg 5)
        exact mul_le_mul_of_nonneg_right hmul (pow_nonneg (by positivity) 5)
  have hcancel :
      64000000 * Real.sqrt (5 : ℝ) * err * (r : ℝ) * energyCeiling ^ 2 ≤
        q * Real.sqrt (2 * Real.pi) * u ^ 5 := by
    apply le_of_mul_le_mul_right _ (by positivity : 0 < (8 * C) ^ 5)
    exact hleft.trans hright
  rw [compactifiedChordActualScorePolynomialSigma_sharedQuantile_eq]
  apply (le_div_iff₀ (by norm_num : (0 : ℝ) < 2)).2
  apply (le_div_iff₀ (by positivity :
    0 < 32000000 * (r : ℝ) * energyCeiling ^ 2)).2
  nlinarith [hcancel]

/-- Dividing both the error and the atlas probability parameter by width
reuses the preceding scalar fit with one extra polynomial power. -/
theorem compactifiedChordActualScore_polynomialSigma_taylorFit_of_rate_extraWidth
    {n r : ℕ} {u energyCeiling q qNext C err : ℝ}
    (hn : 1 ≤ n) (hr : 1 ≤ r) (hrUpper : (r : ℝ) ≤ 2 * (n : ℝ))
    (henergyCeiling : 0 < energyCeiling)
    (henergyBound : energyCeiling ≤ (n : ℝ) ^ 5)
    (hC : 0 < C) (hq : 0 < q) (hqNext : 0 < qNext)
    (huLower : qNext / (8 * C) ≤ u)
    (herrNonneg : 0 ≤ err)
    (herrBound : err ≤ 16 * (n : ℝ) ^ 10 * Real.exp (-((r : ℝ) / 16)))
    (hrate : (6144000000 * (8 * C) ^ 5) *
      ((n : ℝ) ^ 21 * Real.exp (-((r : ℝ) / 16))) ≤ q * qNext ^ 5) :
    Real.sqrt (5 : ℝ) * err ≤
      initializationResidualFloorSharedQuantile
        (compactifiedChordActualScorePolynomialSigma r u energyCeiling) q / 2 := by
  have hnReal : 0 < (n : ℝ) := by exact_mod_cast hn
  have herrDiv : err / (n : ℝ) ≤
      16 * (n : ℝ) ^ 9 * Real.exp (-((r : ℝ) / 16)) := by
    apply (div_le_iff₀ hnReal).2
    calc
      err ≤ 16 * (n : ℝ) ^ 10 * Real.exp (-((r : ℝ) / 16)) := herrBound
      _ = (16 * (n : ℝ) ^ 9 * Real.exp (-((r : ℝ) / 16))) * (n : ℝ) := by ring
  have hrateDiv : (6144000000 * (8 * C) ^ 5) *
      ((n : ℝ) ^ 20 * Real.exp (-((r : ℝ) / 16))) ≤
      (q / (n : ℝ)) * qNext ^ 5 := by
    calc
      (6144000000 * (8 * C) ^ 5) *
          ((n : ℝ) ^ 20 * Real.exp (-((r : ℝ) / 16))) ≤
          (q * qNext ^ 5) / (n : ℝ) := by
        apply (le_div_iff₀ hnReal).2
        calc
          (6144000000 * (8 * C) ^ 5) *
              ((n : ℝ) ^ 20 * Real.exp (-((r : ℝ) / 16))) * (n : ℝ) =
            (6144000000 * (8 * C) ^ 5) *
              ((n : ℝ) ^ 21 * Real.exp (-((r : ℝ) / 16))) := by ring
          _ ≤ q * qNext ^ 5 := hrate
      _ = (q / (n : ℝ)) * qNext ^ 5 := by ring
  have hfit := compactifiedChordActualScore_polynomialSigma_taylorFit_of_rate
    hn hr hrUpper henergyCeiling henergyBound hC
      (show 0 < q / (n : ℝ) by positivity) hqNext huLower
      (div_nonneg herrNonneg hnReal.le) herrDiv hrateDiv
  have hquant : initializationResidualFloorSharedQuantile
      (compactifiedChordActualScorePolynomialSigma r u energyCeiling) (q / (n : ℝ)) =
      initializationResidualFloorSharedQuantile
        (compactifiedChordActualScorePolynomialSigma r u energyCeiling) q /
          (n : ℝ) := by
    unfold initializationResidualFloorSharedQuantile
    ring
  rw [hquant] at hfit
  have hmul := mul_le_mul_of_nonneg_right hfit hnReal.le
  have hleft : (Real.sqrt (5 : ℝ) * (err / (n : ℝ))) * (n : ℝ) =
      Real.sqrt (5 : ℝ) * err := by
    field_simp [hnReal.ne']
  have hright : ((initializationResidualFloorSharedQuantile
        (compactifiedChordActualScorePolynomialSigma r u energyCeiling) q /
          (n : ℝ)) / 2) * (n : ℝ) =
      initializationResidualFloorSharedQuantile
        (compactifiedChordActualScorePolynomialSigma r u energyCeiling) q / 2 := by
    field_simp [hnReal.ne']
  simpa only [hleft, hright] using hmul

/-- The scheduled energy-floor parameter is bounded below by one explicit
inverse-logarithmic power; the only constant is the fixed target offset. -/
theorem eventually_compactifiedChordActualScore_energyFloorParameter_lower
    {R D : ℝ} (hD : 0 ≤ D) (target : RealTrigPolynomial) :
    ∀ᶠ n : ℕ in atTop,
      let r := logarithmicHiddenRank R n
      let B := fullEntryGaussianTrainableThreshold n r
        (logarithmicTailTolerance n (D + 5))
      let L := B + target.coefficientSum +
        frozenResidualNormLogarithmicRadius n (D + 3)
      let u := logarithmicTailTolerance n (D + 2) / (8 * (1 + L))
      logarithmicTailTolerance n (D + 3) /
          (8 * (7 + target.coefficientSum + D)) ≤ u := by
  have hLbound := eventually_fullEntryResidualRadius_le_log (R := R) target
    (show 0 ≤ D + 5 by linarith) (show 0 ≤ D + 3 by linarith)
  have hlog : Tendsto (fun n : ℕ ↦ Real.log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [hLbound, hlog.eventually (eventually_ge_atTop 1),
    eventually_gt_atTop 1] with n hLbound hlog hn
  let r := logarithmicHiddenRank R n
  let B := fullEntryGaussianTrainableThreshold n r
    (logarithmicTailTolerance n (D + 5))
  let L := B + target.coefficientSum + frozenResidualNormLogarithmicRadius n (D + 3)
  let C : ℝ := 7 + target.coefficientSum + D
  have hC : 0 < C := by
    dsimp only [C]
    have htarget := target.coefficientSum_nonneg
    linarith
  have hlogPos : 0 < Real.log (n : ℝ) := by linarith
  have hL : 0 ≤ L := by
    have hB : 0 ≤ B := Real.sqrt_nonneg _
    have hres := frozenResidualNormLogarithmicRadius_nonneg n (D + 3)
    have htarget := target.coefficientSum_nonneg
    dsimp only [L]
    linarith
  have hLbound' : L ≤ (C - 1) * Real.log (n : ℝ) := by
    dsimp only [L, B, r, C]
    (convert hLbound using 1; ring)
  have hden : 1 + L ≤ C * Real.log (n : ℝ) := by
    nlinarith
  have hqNext : 0 < logarithmicTailTolerance n (D + 3) :=
    logarithmicTailTolerance_pos hn (D + 3)
  have hqIdentity : logarithmicTailTolerance n (D + 2) =
      logarithmicTailTolerance n (D + 3) * Real.log (n : ℝ) := by
    unfold logarithmicTailTolerance
    rw [show -(D + 2) = -(D + 3) + 1 by ring,
      Real.rpow_add hlogPos, Real.rpow_one]
  dsimp only
  change logarithmicTailTolerance n (D + 3) / (8 * C) ≤
    logarithmicTailTolerance n (D + 2) / (8 * (1 + L))
  rw [hqIdentity]
  apply (div_le_div_iff₀ (by positivity) (by positivity)).2
  calc
    logarithmicTailTolerance n (D + 3) * (8 * (1 + L)) ≤
        logarithmicTailTolerance n (D + 3) *
          (8 * C * Real.log (n : ℝ)) := by
            nlinarith [mul_nonneg (sub_nonneg.mpr hden) hqNext.le]
    _ = (logarithmicTailTolerance n (D + 3) * Real.log (n : ℝ)) *
          (8 * C) := by ring

/-- Products of inverse-log tolerances combine their exponents, including
the fifth power arising from the atlas dimension. -/
theorem logarithmicTailTolerance_mul_pow
    {n : ℕ} (hn : 1 < n) (a b : ℝ) (k : ℕ) :
    logarithmicTailTolerance n a * logarithmicTailTolerance n b ^ k =
      logarithmicTailTolerance n (a + (k : ℝ) * b) := by
  have hlogPos : 0 < Real.log (n : ℝ) :=
    Real.log_pos (by exact_mod_cast hn)
  unfold logarithmicTailTolerance
  rw [← Real.rpow_natCast, ← Real.rpow_mul hlogPos.le,
    ← Real.rpow_add hlogPos]
  congr 1
  ring

/-- Once the logarithm of width is at least one, inverse-log tolerance
decreases with its exponent. -/
theorem logarithmicTailTolerance_antitone_of_log_ge_one
    {n : ℕ} {a b : ℝ} (hlog : 1 ≤ Real.log (n : ℝ)) (hab : a ≤ b) :
    logarithmicTailTolerance n b ≤ logarithmicTailTolerance n a := by
  unfold logarithmicTailTolerance
  exact Real.rpow_le_rpow_of_exponent_le hlog (by linarith)

/-- Choosing width-sized amplitude and residual caps makes the exact
common-energy upper ceiling polynomial in the width. -/
theorem eventually_compactifiedChordActualScore_widthEnergyCeiling_le_pow_five
    {R D : ℝ} (hD : 0 ≤ D) (target : RealTrigPolynomial) :
    ∀ᶠ n : ℕ in atTop,
      let r := logarithmicHiddenRank R n
      let B := fullEntryGaussianTrainableThreshold n r
        (logarithmicTailTolerance n (D + 5))
      let energyCeiling :=
        (n : ℝ) ^ 2 * (B + target.coefficientSum + (n : ℝ)) ^ 2
      0 < energyCeiling ∧ energyCeiling ≤ (n : ℝ) ^ 5 := by
  have hBtwo := eventually_fullEntryGaussianTrainableThreshold_logarithmicRank_le_two
    (R := R) (show 0 ≤ D + 5 by linarith)
  have htarget : ∀ᶠ n : ℕ in atTop, target.coefficientSum ≤ (n : ℝ) :=
    tendsto_natCast_atTop_atTop.eventually
      (eventually_ge_atTop target.coefficientSum)
  filter_upwards [eventually_ge_atTop 9, hBtwo, htarget] with n hn hBtwo htarget
  let B := fullEntryGaussianTrainableThreshold n (logarithmicHiddenRank R n)
    (logarithmicTailTolerance n (D + 5))
  have hnReal : 9 ≤ (n : ℝ) := by exact_mod_cast hn
  have hB : 0 ≤ B := Real.sqrt_nonneg _
  have hsum : 0 < B + target.coefficientSum + (n : ℝ) := by
    have hcoeff := target.coefficientSum_nonneg
    linarith
  have hsumBound : B + target.coefficientSum + (n : ℝ) ≤ 3 * (n : ℝ) := by
    dsimp only [B] at hBtwo ⊢
    linarith
  dsimp only
  constructor
  · positivity
  · calc
      (n : ℝ) ^ 2 * (B + target.coefficientSum + (n : ℝ)) ^ 2 ≤
          (n : ℝ) ^ 2 * (3 * (n : ℝ)) ^ 2 := by gcongr
      _ = 9 * (n : ℝ) ^ 4 := by ring
      _ ≤ (n : ℝ) ^ 5 := by
        have hnPow : 0 ≤ (n : ℝ) ^ 4 := pow_nonneg (by linarith) _
        nlinarith [mul_nonneg (sub_nonneg.mpr hnReal) hnPow]

/-- The explicit polynomial atlas scale is admissible at the manuscript's
logarithmic-rank energy floor for every positive upper-energy ceiling. -/
theorem eventually_compactifiedChordActualScore_polynomialSigma_admissible
    {R D : ℝ} (hR : 2 ≤ R) (target : RealTrigPolynomial) :
    ∀ᶠ n : ℕ in atTop,
      let r := logarithmicHiddenRank R n
      let B := fullEntryGaussianTrainableThreshold n r
        (logarithmicTailTolerance n (D + 5))
      let L := B + target.coefficientSum +
        frozenResidualNormLogarithmicRadius n (D + 3)
      let u := logarithmicTailTolerance n (D + 2) / (8 * (1 + L))
      ∀ energyCeiling : ℝ, 0 < energyCeiling →
        let sigma := compactifiedChordActualScorePolynomialSigma r u energyCeiling
        0 < sigma ∧
          sigma ^ 2 ≤
            ((outerWeightVariance r : ℝ) * (u ^ 2 / 6)) ^ 5 * (1 / 32 : ℝ) /
              (5 * (outerWeightVariance r : ℝ) * energyCeiling) ^ 4 ∧
          0 < 5 * (outerWeightVariance r : ℝ) * energyCeiling := by
  have hRpos : 0 < R := by linarith
  have hrank : ∀ᶠ n : ℕ in atTop, 1 ≤ logarithmicHiddenRank R n :=
    (tendsto_logarithmicHiddenRank_atTop hRpos).eventually (eventually_ge_atTop 1)
  filter_upwards [eventually_gt_atTop 1, hrank] with n hn hr
  dsimp only
  intro energyCeiling henergyCeiling
  have hB : 0 ≤ fullEntryGaussianTrainableThreshold n
      (logarithmicHiddenRank R n) (logarithmicTailTolerance n (D + 5)) :=
    Real.sqrt_nonneg _
  have hL : 0 ≤ fullEntryGaussianTrainableThreshold n
      (logarithmicHiddenRank R n) (logarithmicTailTolerance n (D + 5)) +
      target.coefficientSum + frozenResidualNormLogarithmicRadius n (D + 3) :=
    add_nonneg (add_nonneg hB target.coefficientSum_nonneg)
      (frozenResidualNormLogarithmicRadius_nonneg n (D + 3))
  have hu : 0 < logarithmicTailTolerance n (D + 2) /
      (8 * (1 + (fullEntryGaussianTrainableThreshold n
        (logarithmicHiddenRank R n) (logarithmicTailTolerance n (D + 5)) +
        target.coefficientSum + frozenResidualNormLogarithmicRadius n (D + 3)))) :=
    div_pos (logarithmicTailTolerance_pos hn (D + 2)) (by positivity)
  exact compactifiedChordActualScorePolynomialSigma_calibration hr hu henergyCeiling

/-- At the logarithmic-rank energy schedule, one positive atlas scale works
for every positive upper-energy ceiling; no separate sigma witness is needed. -/
theorem eventually_compactifiedChordActualScore_atlasSigma_admissible
    {R D : ℝ} (hR : 2 ≤ R) (target : RealTrigPolynomial) :
    ∀ᶠ n : ℕ in atTop,
      let r := logarithmicHiddenRank R n
      let B := fullEntryGaussianTrainableThreshold n r
        (logarithmicTailTolerance n (D + 5))
      let L := B + target.coefficientSum +
        frozenResidualNormLogarithmicRadius n (D + 3)
      let u := logarithmicTailTolerance n (D + 2) / (8 * (1 + L))
      ∀ energyCeiling : ℝ, 0 < energyCeiling →
        let sigma := kernelAdaptedCommonEnergyCanonicalSigma r 1 (u ^ 2 / 6)
          energyCeiling
        0 < sigma ∧
          sigma ^ 2 ≤
            ((outerWeightVariance r : ℝ) * (u ^ 2 / 6)) ^ 5 * (1 / 32 : ℝ) /
              (5 * (outerWeightVariance r : ℝ) * energyCeiling) ^ 4 ∧
          0 < 5 * (outerWeightVariance r : ℝ) * energyCeiling := by
  have hRpos : 0 < R := by linarith
  have hrank : ∀ᶠ n : ℕ in atTop, 1 ≤ logarithmicHiddenRank R n :=
    (tendsto_logarithmicHiddenRank_atTop hRpos).eventually (eventually_ge_atTop 1)
  filter_upwards [eventually_gt_atTop 1, hrank] with n hn hr
  dsimp only
  intro energyCeiling henergyCeiling
  have hB : 0 ≤ fullEntryGaussianTrainableThreshold n
      (logarithmicHiddenRank R n) (logarithmicTailTolerance n (D + 5)) :=
    Real.sqrt_nonneg _
  have hL : 0 ≤ fullEntryGaussianTrainableThreshold n
      (logarithmicHiddenRank R n) (logarithmicTailTolerance n (D + 5)) +
      target.coefficientSum + frozenResidualNormLogarithmicRadius n (D + 3) :=
    add_nonneg (add_nonneg hB target.coefficientSum_nonneg)
      (frozenResidualNormLogarithmicRadius_nonneg n (D + 3))
  have hu : 0 < logarithmicTailTolerance n (D + 2) /
      (8 * (1 + (fullEntryGaussianTrainableThreshold n
        (logarithmicHiddenRank R n) (logarithmicTailTolerance n (D + 5)) +
        target.coefficientSum + frozenResidualNormLogarithmicRadius n (D + 3)))) :=
    div_pos (logarithmicTailTolerance_pos hn (D + 2)) (by positivity)
  exact compactifiedChordActualScore_atlasSigma_calibration
    (Nat.lt_of_lt_of_le Nat.zero_lt_one hr) hu henergyCeiling

/-- The existing shared-quantile budget pays the atlas fifth-power charge
once the actual score radius, including its Taylor error, fits that quantile. -/
theorem compactifiedChordActualScore_atlasCharge_toReal_le_q_div_eight
    {sigma q radius : ℝ} (hsigma : 0 < sigma) (hq : 0 < q) (hqOne : q ≤ 1)
    (hfit : Real.sqrt (5 : ℝ) * radius ≤
      initializationResidualFloorSharedQuantile sigma q) :
    ((ENNReal.ofReal ((√(2 * Real.pi) * sigma)⁻¹) *
      ENNReal.ofReal (2 * (Real.sqrt (5 : ℝ) * radius))) ^ 5).toReal ≤ q / 8 := by
  have hsmall :
      (ENNReal.ofReal ((√(2 * Real.pi) * sigma)⁻¹) *
        ENNReal.ofReal (2 * (Real.sqrt (5 : ℝ) * radius))) ^ 5 ≤
      (ENNReal.ofReal ((√(2 * Real.pi) * sigma)⁻¹) *
        ENNReal.ofReal (2 * initializationResidualFloorSharedQuantile sigma q)) ^ 5 := by
    gcongr
  have hfinite :
      (ENNReal.ofReal ((√(2 * Real.pi) * sigma)⁻¹) *
        ENNReal.ofReal (2 * initializationResidualFloorSharedQuantile sigma q)) ^ 5 ≠ ∞ :=
    ENNReal.pow_ne_top
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)
  exact (ENNReal.toReal_mono hfinite hsmall).trans
    (initializationSmallBallFailureBudget_le_q_div_eight hsigma hq hqOne)

/-- The atlas charge is finite, so its real budget is also an extended-real
budget suitable for direct probability addition. -/
theorem compactifiedChordActualScore_atlasCharge_le_q_div_eight
    {sigma q radius : ℝ} (hsigma : 0 < sigma) (hq : 0 < q) (hqOne : q ≤ 1)
    (hfit : Real.sqrt (5 : ℝ) * radius ≤
      initializationResidualFloorSharedQuantile sigma q) :
    (ENNReal.ofReal ((√(2 * Real.pi) * sigma)⁻¹) *
      ENNReal.ofReal (2 * (Real.sqrt (5 : ℝ) * radius))) ^ 5 ≤
        ENNReal.ofReal (q / 8) := by
  have hfinite :
      (ENNReal.ofReal ((√(2 * Real.pi) * sigma)⁻¹) *
        ENNReal.ofReal (2 * (Real.sqrt (5 : ℝ) * radius))) ^ 5 ≠ ∞ :=
    ENNReal.pow_ne_top
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)
  rw [← ENNReal.ofReal_toReal hfinite]
  exact ENNReal.ofReal_le_ofReal
    (compactifiedChordActualScore_atlasCharge_toReal_le_q_div_eight
      hsigma hq hqOne hfit)

/-- Quarter-rank Taylor degree bounds the literal score-comparison phase
tail by an explicit exponential in hidden rank. -/
theorem initializationFullEntryHiddenTaylorPhaseTail_le_rankExp
    {n r M : ℕ} (W H : ℝ) (hr : 8 ≤ r) (hM : r / 4 ≤ M)
    (hW : 0 ≤ W) (hH : 0 ≤ H) :
    initializationFullEntryHiddenTaylorPhaseTail n r W H M ≤
      (r : ℝ) * W * (((n : ℝ) + 1) * H) * Real.exp (-((r : ℝ) / 16)) := by
  have hpow := halfPow_of_quarterRank_le_exp_rank hr hM
  unfold initializationFullEntryHiddenTaylorPhaseTail
  rw [pow_succ]
  calc
    (r : ℝ) * W *
        (2 * (((n : ℝ) + 1) * H) * ((1 / 2 : ℝ) ^ M * (1 / 2 : ℝ))) =
        (r : ℝ) * W * (((n : ℝ) + 1) * H) * (1 / 2 : ℝ) ^ M := by ring
    _ ≤ (r : ℝ) * W * (((n : ℝ) + 1) * H) *
        Real.exp (-((r : ℝ) / 16)) := by gcongr

/-- Rescaling the factorial phase tail is equivalent to rescaling its
center-width parameter in the original score envelope. -/
theorem initializationFullEntryScaledFactorialScoreEnvelope_eq_rescaledCenter
    (n r M : ℕ) (A L W H R V : ℝ) :
    initializationFullEntryScaledFactorialCauchyHiddenTaylorScoreComparisonEnvelope
      n r M A L W H R V =
    initializationFullEntryHiddenTaylorScoreComparisonEnvelope n r M A W (L * H) R V := by
  unfold initializationFullEntryScaledFactorialCauchyHiddenTaylorScoreComparisonEnvelope
    initializationFullEntryScaledFactorialCauchyHiddenTaylorPhaseTail
    initializationFullEntryHiddenTaylorScoreComparisonEnvelope
    initializationFullEntryHiddenTaylorPhaseTail initializationScoreComparisonErrorOfTail
  ring

#print axioms initializationFullEntryScaledFactorialScoreEnvelope_eq_rescaledCenter

/-- Nonnegative entry caps and calibrated amplitude give a nonnegative
deterministic score-comparison error. -/
theorem initializationFullEntryScaledFactorialScoreEnvelope_nonneg
    (n r M : ℕ) {A L W H R V : ℝ}
    (hA : 0 ≤ A) (hL : 0 ≤ L) (hW : 0 ≤ W) (hH : 0 ≤ H)
    (hR : 0 ≤ R) (hV : 0 ≤ V) :
    0 ≤ initializationFullEntryScaledFactorialCauchyHiddenTaylorScoreComparisonEnvelope
      n r M A L W H R V := by
  unfold initializationFullEntryScaledFactorialCauchyHiddenTaylorScoreComparisonEnvelope
    initializationFullEntryScaledFactorialCauchyHiddenTaylorPhaseTail
    initializationFullEntryHiddenTaylorPhaseTail initializationScoreComparisonErrorOfTail
  positivity

/-- Polynomial-width Gaussian caps make the quarter-rank phase tail
exponentially small, with a fixed fourth-degree prefactor. -/
theorem initializationFullEntryHiddenTaylorPhaseTail_le_polyRankExp
    {n r M : ℕ} {W H : ℝ} (hn : 1 ≤ n) (hr : 8 ≤ r)
    (hrUpper : r ≤ 2 * n) (hM : r / 4 ≤ M)
    (hW : 0 ≤ W) (hH : 0 ≤ H)
    (hWbound : W ≤ (n : ℝ)) (hHbound : H ≤ (n : ℝ)) :
    initializationFullEntryHiddenTaylorPhaseTail n r W H M ≤
      4 * (n : ℝ) ^ 4 * Real.exp (-((r : ℝ) / 16)) := by
  have hrReal : (r : ℝ) ≤ 2 * (n : ℝ) := by exact_mod_cast hrUpper
  have hnReal : 1 ≤ (n : ℝ) := by exact_mod_cast hn
  calc
    initializationFullEntryHiddenTaylorPhaseTail n r W H M ≤
        (r : ℝ) * W * (((n : ℝ) + 1) * H) *
          Real.exp (-((r : ℝ) / 16)) :=
      initializationFullEntryHiddenTaylorPhaseTail_le_rankExp W H hr hM hW hH
    _ ≤ ((2 * (n : ℝ)) * (n : ℝ) *
          ((2 * (n : ℝ)) * (n : ℝ))) *
          Real.exp (-((r : ℝ) / 16)) := by (gcongr; linarith)
    _ = 4 * (n : ℝ) ^ 4 * Real.exp (-((r : ℝ) / 16)) := by ring

/-- Once the phase tail is at most one, the full score-comparison envelope is
linear in that tail, with an explicit polynomial prefactor. -/
theorem initializationFullEntryHiddenTaylorScoreComparisonEnvelope_le_phaseTail
    {n r M : ℕ} {A W H R : ℝ} (hA : 0 ≤ A) (hW : 0 ≤ W) (hH : 0 ≤ H)
    (hphaseOne : initializationFullEntryHiddenTaylorPhaseTail n r W H M ≤ 1) :
    initializationFullEntryHiddenTaylorScoreComparisonEnvelope n r M A W H R 1 ≤
      initializationFullEntryHiddenTaylorPhaseTail n r W H M *
        (3 * (((n : ℝ) * A) ^ 2 * W) + R * ((n : ℝ) * A) * W) := by
  let X : ℝ := (n : ℝ) * A
  let ε : ℝ := initializationFullEntryHiddenTaylorPhaseTail n r W H M
  have hX : 0 ≤ X := mul_nonneg (Nat.cast_nonneg n) hA
  have hε : 0 ≤ ε := by
    dsimp only [ε, initializationFullEntryHiddenTaylorPhaseTail]
    positivity
  have hgap : 0 ≤ X ^ 2 * W * ε * (1 - ε) := by
    apply mul_nonneg
    · positivity
    · dsimp only [ε] at hphaseOne ⊢
      linarith
  simp only [initializationFullEntryHiddenTaylorScoreComparisonEnvelope, one_mul]
  change X * ε * (X * W + X * W * ε) +
      (R + X) * (X * W * ε) ≤ ε * (3 * (X ^ 2 * W) + R * X * W)
  calc
    X * ε * (X * W + X * W * ε) + (R + X) * (X * W * ε) ≤
        X * ε * (X * W + X * W * ε) + (R + X) * (X * W * ε) +
          X ^ 2 * W * ε * (1 - ε) := le_add_of_nonneg_right hgap
    _ = ε * (3 * (X ^ 2 * W) + R * X * W) := by ring

/-- The full score Taylor error inherits quarter-rank exponential decay,
up to an explicit scalar prefactor. -/
theorem initializationFullEntryHiddenTaylorScoreComparisonEnvelope_le_rankExp
    {n r M : ℕ} {A W H R : ℝ} (hr : 8 ≤ r) (hM : r / 4 ≤ M)
    (hA : 0 ≤ A) (hW : 0 ≤ W) (hH : 0 ≤ H) (hR : 0 ≤ R)
    (hphaseOne : initializationFullEntryHiddenTaylorPhaseTail n r W H M ≤ 1) :
    initializationFullEntryHiddenTaylorScoreComparisonEnvelope n r M A W H R 1 ≤
      ((r : ℝ) * W * (((n : ℝ) + 1) * H) *
        (3 * (((n : ℝ) * A) ^ 2 * W) + R * ((n : ℝ) * A) * W)) *
          Real.exp (-((r : ℝ) / 16)) := by
  have hpoly : 0 ≤ 3 * (((n : ℝ) * A) ^ 2 * W) + R * ((n : ℝ) * A) * W := by
    positivity
  calc
    initializationFullEntryHiddenTaylorScoreComparisonEnvelope n r M A W H R 1 ≤
        initializationFullEntryHiddenTaylorPhaseTail n r W H M *
          (3 * (((n : ℝ) * A) ^ 2 * W) + R * ((n : ℝ) * A) * W) :=
      initializationFullEntryHiddenTaylorScoreComparisonEnvelope_le_phaseTail
        hA hW hH hphaseOne
    _ ≤ ((r : ℝ) * W * (((n : ℝ) + 1) * H) *
          Real.exp (-((r : ℝ) / 16))) *
          (3 * (((n : ℝ) * A) ^ 2 * W) + R * ((n : ℝ) * A) * W) :=
      mul_le_mul_of_nonneg_right
        (initializationFullEntryHiddenTaylorPhaseTail_le_rankExp
          W H hr hM hW hH) hpoly
    _ = _ := by ring

/-- A coarse polynomial cap for the quarter-rank literal-score Taylor error.
It is sized for eventual inverse-log estimates, not constant optimization. -/
theorem initializationFullEntryHiddenTaylorScoreComparisonEnvelope_le_polyRankExp
    {n r M : ℕ} {A W H R : ℝ} (hn : 1 ≤ n) (hr : 8 ≤ r)
    (hrUpper : r ≤ 2 * n) (hM : r / 4 ≤ M)
    (hA : 0 ≤ A) (hW : 0 ≤ W) (hH : 0 ≤ H) (hR : 0 ≤ R)
    (hAbound : A ≤ (n : ℝ)) (hWbound : W ≤ (n : ℝ))
    (hHbound : H ≤ (n : ℝ)) (hRbound : R ≤ (n : ℝ))
    (hphaseOne : initializationFullEntryHiddenTaylorPhaseTail n r W H M ≤ 1) :
    initializationFullEntryHiddenTaylorScoreComparisonEnvelope n r M A W H R 1 ≤
      16 * (n : ℝ) ^ 9 * Real.exp (-((r : ℝ) / 16)) := by
  have hnReal : 1 ≤ (n : ℝ) := by exact_mod_cast hn
  have hrReal : (r : ℝ) ≤ 2 * (n : ℝ) := by exact_mod_cast hrUpper
  have hnPlus : (n : ℝ) + 1 ≤ 2 * (n : ℝ) := by linarith
  have hX : (n : ℝ) * A ≤ (n : ℝ) ^ 2 := by
    nlinarith [mul_nonneg (Nat.cast_nonneg n) (sub_nonneg.mpr hAbound)]
  have hXnonneg : 0 ≤ (n : ℝ) * A := by positivity
  have hphaseFactor :
      (r : ℝ) * W * (((n : ℝ) + 1) * H) ≤ 4 * (n : ℝ) ^ 4 := by
    calc
      (r : ℝ) * W * (((n : ℝ) + 1) * H) ≤
          (2 * (n : ℝ)) * (n : ℝ) *
            ((2 * (n : ℝ)) * (n : ℝ)) := by gcongr
      _ = 4 * (n : ℝ) ^ 4 := by ring
  have hpoly :
      3 * (((n : ℝ) * A) ^ 2 * W) + R * ((n : ℝ) * A) * W ≤
        4 * (n : ℝ) ^ 5 := by
    have htermOne : 3 * (((n : ℝ) * A) ^ 2 * W) ≤
        3 * (n : ℝ) ^ 5 := by
      calc
        3 * (((n : ℝ) * A) ^ 2 * W) ≤
            3 * (((n : ℝ) ^ 2) ^ 2 * (n : ℝ)) := by gcongr
        _ = 3 * (n : ℝ) ^ 5 := by ring
    have htermTwo : R * ((n : ℝ) * A) * W ≤ (n : ℝ) ^ 4 := by
      calc
        R * ((n : ℝ) * A) * W ≤
            (n : ℝ) * ((n : ℝ) ^ 2) * (n : ℝ) := by gcongr
        _ = (n : ℝ) ^ 4 := by ring
    have hnPow : (n : ℝ) ^ 4 ≤ (n : ℝ) ^ 5 := by
      nlinarith [pow_nonneg (show 0 ≤ (n : ℝ) from Nat.cast_nonneg n) 4,
        mul_nonneg (pow_nonneg (show 0 ≤ (n : ℝ) from Nat.cast_nonneg n) 4)
          (sub_nonneg.mpr hnReal)]
    linarith
  have hbase := initializationFullEntryHiddenTaylorScoreComparisonEnvelope_le_rankExp
    hr hM hA hW hH hR hphaseOne
  calc
    initializationFullEntryHiddenTaylorScoreComparisonEnvelope n r M A W H R 1 ≤
        ((r : ℝ) * W * (((n : ℝ) + 1) * H) *
          (3 * (((n : ℝ) * A) ^ 2 * W) + R * ((n : ℝ) * A) * W)) *
            Real.exp (-((r : ℝ) / 16)) := hbase
    _ ≤ (4 * (n : ℝ) ^ 4 * (4 * (n : ℝ) ^ 5)) *
          Real.exp (-((r : ℝ) / 16)) := by gcongr
    _ = 16 * (n : ℝ) ^ 9 * Real.exp (-((r : ℝ) / 16)) := by ring

/-- A calibrated factorial amplitude bounded by width costs one extra
power of width in the quarter-rank score-envelope estimate. -/
theorem initializationFullEntryScaledFactorialScoreEnvelope_le_polyRankExp
    {n r M : ℕ} {A L W H R : ℝ} (hn : 1 ≤ n) (hr : 8 ≤ r)
    (hrUpper : r ≤ 2 * n) (hM : r / 4 ≤ M)
    (hA : 0 ≤ A) (hL : 0 ≤ L) (hW : 0 ≤ W) (hH : 0 ≤ H) (hR : 0 ≤ R)
    (hAbound : A ≤ (n : ℝ)) (hLbound : L ≤ (n : ℝ))
    (hWbound : W ≤ (n : ℝ)) (hHbound : H ≤ (n : ℝ))
    (hRbound : R ≤ (n : ℝ))
    (hphaseOne : initializationFullEntryScaledFactorialCauchyHiddenTaylorPhaseTail
      n r L W H M ≤ 1) :
    initializationFullEntryScaledFactorialCauchyHiddenTaylorScoreComparisonEnvelope
      n r M A L W H R 1 ≤
        16 * (n : ℝ) ^ 10 * Real.exp (-((r : ℝ) / 16)) := by
  have hnReal : 1 ≤ (n : ℝ) := by exact_mod_cast hn
  have hX : (n : ℝ) * A ≤ (n : ℝ) ^ 2 := by
    nlinarith [mul_nonneg (Nat.cast_nonneg n) (sub_nonneg.mpr hAbound)]
  have hphaseBase := initializationFullEntryHiddenTaylorPhaseTail_le_polyRankExp
    hn hr hrUpper hM hW hH hWbound hHbound
  have hphaseEq : initializationFullEntryHiddenTaylorPhaseTail n r W (L * H) M =
      initializationFullEntryScaledFactorialCauchyHiddenTaylorPhaseTail n r L W H M := by
    unfold initializationFullEntryScaledFactorialCauchyHiddenTaylorPhaseTail
      initializationFullEntryHiddenTaylorPhaseTail
    ring
  have hphase : initializationFullEntryHiddenTaylorPhaseTail n r W (L * H) M ≤
      4 * (n : ℝ) ^ 5 * Real.exp (-((r : ℝ) / 16)) := by
    have hbaseNonneg : 0 ≤ initializationFullEntryHiddenTaylorPhaseTail n r W H M := by
      unfold initializationFullEntryHiddenTaylorPhaseTail
      positivity
    have heq : initializationFullEntryHiddenTaylorPhaseTail n r W (L * H) M =
        L * initializationFullEntryHiddenTaylorPhaseTail n r W H M := by
      unfold initializationFullEntryHiddenTaylorPhaseTail
      ring
    rw [heq]
    calc
      L * initializationFullEntryHiddenTaylorPhaseTail n r W H M ≤
          (n : ℝ) * initializationFullEntryHiddenTaylorPhaseTail n r W H M :=
        mul_le_mul_of_nonneg_right hLbound hbaseNonneg
      _ ≤ (n : ℝ) * (4 * (n : ℝ) ^ 4 * Real.exp (-((r : ℝ) / 16))) :=
        mul_le_mul_of_nonneg_left hphaseBase (Nat.cast_nonneg n)
      _ = 4 * (n : ℝ) ^ 5 * Real.exp (-((r : ℝ) / 16)) := by ring
  have hphaseOne' : initializationFullEntryHiddenTaylorPhaseTail n r W (L * H) M ≤
      1 := hphaseEq.le.trans hphaseOne
  have hpoly :
      3 * (((n : ℝ) * A) ^ 2 * W) + R * ((n : ℝ) * A) * W ≤
        4 * (n : ℝ) ^ 5 := by
    have htermOne : 3 * (((n : ℝ) * A) ^ 2 * W) ≤
        3 * (n : ℝ) ^ 5 := by
      calc
        3 * (((n : ℝ) * A) ^ 2 * W) ≤
            3 * (((n : ℝ) ^ 2) ^ 2 * (n : ℝ)) := by gcongr
        _ = 3 * (n : ℝ) ^ 5 := by ring
    have htermTwo : R * ((n : ℝ) * A) * W ≤ (n : ℝ) ^ 4 := by
      calc
        R * ((n : ℝ) * A) * W ≤
            (n : ℝ) * ((n : ℝ) ^ 2) * (n : ℝ) := by gcongr
        _ = (n : ℝ) ^ 4 := by ring
    have hnPow : (n : ℝ) ^ 4 ≤ (n : ℝ) ^ 5 := by
      nlinarith [pow_nonneg (show 0 ≤ (n : ℝ) from Nat.cast_nonneg n) 4,
        mul_nonneg (pow_nonneg (show 0 ≤ (n : ℝ) from Nat.cast_nonneg n) 4)
          (sub_nonneg.mpr hnReal)]
    linarith
  rw [initializationFullEntryScaledFactorialScoreEnvelope_eq_rescaledCenter]
  calc
    initializationFullEntryHiddenTaylorScoreComparisonEnvelope n r M A W (L * H) R 1 ≤
        initializationFullEntryHiddenTaylorPhaseTail n r W (L * H) M *
          (3 * (((n : ℝ) * A) ^ 2 * W) + R * ((n : ℝ) * A) * W) :=
      initializationFullEntryHiddenTaylorScoreComparisonEnvelope_le_phaseTail
        hA hW (mul_nonneg hL hH) hphaseOne'
    _ ≤ (4 * (n : ℝ) ^ 5 * Real.exp (-((r : ℝ) / 16))) *
          (4 * (n : ℝ) ^ 5) := by gcongr
    _ = 16 * (n : ℝ) ^ 10 * Real.exp (-((r : ℝ) / 16)) := by ring

#print axioms initializationFullEntryScaledFactorialScoreEnvelope_le_polyRankExp

/-- The shared Gaussian entry quantiles satisfy the polynomial-cap hypotheses
for the selected quarter-rank Taylor error bound. -/
theorem eventually_fullEntryHiddenTaylorScoreComparisonEnvelope_quarterRank_le_polyRankExp
    {R D : ℝ} (hR : 2 ≤ R) (hD : 0 ≤ D) (target : RealTrigPolynomial) :
    ∀ᶠ n : ℕ in atTop,
      let r := logarithmicHiddenRank R n
      let q := logarithmicTailTolerance n (D + 5)
      let B := fullEntryGaussianTrainableThreshold n r q
      let W := fullEntryGaussianOuterThreshold n r q
      initializationFullEntryHiddenTaylorScoreComparisonEnvelope
        n r (r / 4) B W B (B + target.coefficientSum) 1 ≤
          16 * (n : ℝ) ^ 9 * Real.exp (-((r : ℝ) / 16)) := by
  have hRpos : 0 < R := by linarith
  have hrank : ∀ᶠ n : ℕ in atTop, 8 ≤ logarithmicHiddenRank R n :=
    (tendsto_logarithmicHiddenRank_atTop hRpos).eventually (eventually_ge_atTop 8)
  have hrankUpper := eventually_logarithmicHiddenRank_cast_le_two_mul (R := R)
  have hquant := eventually_sharedGaussianQuantiles_le_width
    (R := R) (show 0 ≤ D + 5 by linarith)
  have hBtwo := eventually_fullEntryGaussianTrainableThreshold_logarithmicRank_le_two
    (R := R) (show 0 ≤ D + 5 by linarith)
  have htarget : ∀ᶠ n : ℕ in atTop,
      target.coefficientSum + 2 ≤ (n : ℝ) :=
    tendsto_natCast_atTop_atTop.eventually
      (eventually_ge_atTop (target.coefficientSum + 2))
  have hphaseDecay :=
    eventually_natCast_pow_mul_exp_neg_logarithmicHiddenRank_lt_logarithmicTailTolerance
      hR 4 (1 / 16) 0 4 (by norm_num) (by norm_num) (by norm_num)
  filter_upwards [eventually_ge_atTop 1, hrank, hrankUpper, hquant, hBtwo,
    htarget, hphaseDecay] with n hn hr hrUpper hquant hBtwo htarget hphaseDecay
  dsimp only
  let r := logarithmicHiddenRank R n
  let q := logarithmicTailTolerance n (D + 5)
  let B := fullEntryGaussianTrainableThreshold n r q
  let W := fullEntryGaussianOuterThreshold n r q
  have hrUpperNat : r ≤ 2 * n := by exact_mod_cast hrUpper
  have hB : 0 ≤ B := Real.sqrt_nonneg _
  have hW : 0 ≤ W := Real.sqrt_nonneg _
  have hBbound : B ≤ (n : ℝ) := hquant.1
  have hWbound : W ≤ (n : ℝ) := hquant.2
  have htargetBound : B + target.coefficientSum ≤ (n : ℝ) := by
    dsimp only [B, q, r] at hBtwo ⊢
    linarith
  have hRnonneg : 0 ≤ B + target.coefficientSum :=
    add_nonneg hB target.coefficientSum_nonneg
  have hExpEq : -(1 / 16 * (r : ℝ)) = -((r : ℝ) / 16) := by ring
  rw [hExpEq] at hphaseDecay
  have htolZero : logarithmicTailTolerance n 0 = 1 := by
    simp [logarithmicTailTolerance]
  rw [htolZero] at hphaseDecay
  have hphaseSmall : 4 * (n : ℝ) ^ 4 * Real.exp (-((r : ℝ) / 16)) < 1 := by
    (convert hphaseDecay using 1; ring)
  have hphaseOne : initializationFullEntryHiddenTaylorPhaseTail n r W B (r / 4) ≤
      1 :=
    (initializationFullEntryHiddenTaylorPhaseTail_le_polyRankExp hn hr
      hrUpperNat (le_refl _) hW hB hWbound hBbound).trans hphaseSmall.le
  exact initializationFullEntryHiddenTaylorScoreComparisonEnvelope_le_polyRankExp
    hn hr hrUpperNat (le_refl _) hB hW hB hRnonneg
      hBbound hWbound hBbound htargetBound hphaseOne

/-- The calibrated factorial amplitude stays within the width cap, so the
scaled quarter-rank Taylor error retains exponential rank decay. -/
theorem eventually_fullEntryScaledFactorialScoreEnvelope_quarterRank_le_polyRankExp
    {R D : ℝ} (hR : 2 ≤ R) (hD : 0 ≤ D) (target : RealTrigPolynomial) :
    ∀ᶠ n : ℕ in atTop,
      let r := logarithmicHiddenRank R n
      let q := logarithmicTailTolerance n (D + 5)
      let B := fullEntryGaussianTrainableThreshold n r q
      let W := fullEntryGaussianOuterThreshold n r q
      let L := factorialCauchyAllOrderCalibrationAmplitude r (q / 8)
      initializationFullEntryScaledFactorialCauchyHiddenTaylorScoreComparisonEnvelope
        n r (r / 4) B L W B (B + target.coefficientSum) 1 ≤
          16 * (n : ℝ) ^ 10 * Real.exp (-((r : ℝ) / 16)) := by
  have hRpos : 0 < R := by linarith
  have hrank : ∀ᶠ n : ℕ in atTop, 8 ≤ logarithmicHiddenRank R n :=
    (tendsto_logarithmicHiddenRank_atTop hRpos).eventually (eventually_ge_atTop 8)
  have hrankUpper := eventually_logarithmicHiddenRank_cast_le_two_mul (R := R)
  have hquant := eventually_sharedGaussianQuantiles_le_width
    (R := R) (show 0 ≤ D + 5 by linarith)
  have hBtwo := eventually_fullEntryGaussianTrainableThreshold_logarithmicRank_le_two
    (R := R) (show 0 ≤ D + 5 by linarith)
  have hLwidth := eventually_factorialCauchyAllOrderCalibrationAmplitude_le_width
    hR (show 0 ≤ D + 4 by linarith)
  have htarget : ∀ᶠ n : ℕ in atTop,
      target.coefficientSum + 2 ≤ (n : ℝ) :=
    tendsto_natCast_atTop_atTop.eventually
      (eventually_ge_atTop (target.coefficientSum + 2))
  have hphaseDecay :=
    eventually_natCast_pow_mul_exp_neg_logarithmicHiddenRank_lt_logarithmicTailTolerance
      hR 4 (1 / 16) 0 5 (by norm_num) (by norm_num) (by norm_num)
  filter_upwards [eventually_ge_atTop 1, hrank, hrankUpper, hquant, hBtwo,
    hLwidth, htarget, hphaseDecay] with n hn hr hrUpper hquant hBtwo hLwidth htarget
      hphaseDecay
  dsimp only
  let r := logarithmicHiddenRank R n
  let q := logarithmicTailTolerance n (D + 5)
  let B := fullEntryGaussianTrainableThreshold n r q
  let W := fullEntryGaussianOuterThreshold n r q
  let L := factorialCauchyAllOrderCalibrationAmplitude r (q / 8)
  have hLwidth' : L ≤ (n : ℝ) := by
    have hDadd : D + 4 + 1 = D + 5 := by ring
    simpa only [L, r, q, hDadd] using hLwidth
  have hrUpperNat : r ≤ 2 * n := by exact_mod_cast hrUpper
  have hB : 0 ≤ B := Real.sqrt_nonneg _
  have hW : 0 ≤ W := Real.sqrt_nonneg _
  have hL : 0 ≤ L := by dsimp only [L, factorialCauchyAllOrderCalibrationAmplitude]; positivity
  have hBbound : B ≤ (n : ℝ) := hquant.1
  have hWbound : W ≤ (n : ℝ) := hquant.2
  have htargetBound : B + target.coefficientSum ≤ (n : ℝ) := by
    dsimp only [B, q, r] at hBtwo ⊢
    linarith
  have hRnonneg : 0 ≤ B + target.coefficientSum :=
    add_nonneg hB target.coefficientSum_nonneg
  have hExpEq : -(1 / 16 * (r : ℝ)) = -((r : ℝ) / 16) := by ring
  rw [hExpEq] at hphaseDecay
  have htolZero : logarithmicTailTolerance n 0 = 1 := by
    simp [logarithmicTailTolerance]
  rw [htolZero] at hphaseDecay
  have hphaseSmall : 4 * (n : ℝ) ^ 5 * Real.exp (-((r : ℝ) / 16)) < 1 := by
    (convert hphaseDecay using 1; ring)
  have hphaseBase : initializationFullEntryHiddenTaylorPhaseTail n r W B (r / 4) ≤
      4 * (n : ℝ) ^ 4 * Real.exp (-((r : ℝ) / 16)) :=
    initializationFullEntryHiddenTaylorPhaseTail_le_polyRankExp hn hr
      hrUpperNat (le_refl _) hW hB hWbound hBbound
  have hphaseOne : initializationFullEntryScaledFactorialCauchyHiddenTaylorPhaseTail
      n r L W B (r / 4) ≤ 1 := by
    unfold initializationFullEntryScaledFactorialCauchyHiddenTaylorPhaseTail
    calc
      L * initializationFullEntryHiddenTaylorPhaseTail n r W B (r / 4) ≤
          (n : ℝ) * initializationFullEntryHiddenTaylorPhaseTail n r W B (r / 4) := by
        apply mul_le_mul_of_nonneg_right hLwidth'
        unfold initializationFullEntryHiddenTaylorPhaseTail
        positivity
      _ ≤ (n : ℝ) *
          (4 * (n : ℝ) ^ 4 * Real.exp (-((r : ℝ) / 16))) :=
        mul_le_mul_of_nonneg_left hphaseBase (Nat.cast_nonneg n)
      _ = 4 * (n : ℝ) ^ 5 * Real.exp (-((r : ℝ) / 16)) := by ring
      _ ≤ 1 := hphaseSmall.le
  exact initializationFullEntryScaledFactorialScoreEnvelope_le_polyRankExp
    hn hr hrUpperNat (le_refl _) hB hL hW hB hRnonneg
      hBbound hLwidth' hWbound hBbound htargetBound hphaseOne

#print axioms eventually_fullEntryScaledFactorialScoreEnvelope_quarterRank_le_polyRankExp

/-- With the shared Gaussian entry quantiles and the selected quarter-rank
degree, the literal-score Taylor error beats every fixed inverse-log budget. -/
theorem eventually_fullEntryHiddenTaylorScoreComparisonEnvelope_quarterRank_lt_tolerance
    {R D K : ℝ} (hR : 2 ≤ R) (hD : 0 ≤ D) (hK : 0 ≤ K)
    (target : RealTrigPolynomial) :
    ∀ᶠ n : ℕ in atTop,
      let r := logarithmicHiddenRank R n
      let q := logarithmicTailTolerance n (D + 5)
      let B := fullEntryGaussianTrainableThreshold n r q
      let W := fullEntryGaussianOuterThreshold n r q
      initializationFullEntryHiddenTaylorScoreComparisonEnvelope
        n r (r / 4) B W B (B + target.coefficientSum) 1 <
          logarithmicTailTolerance n K := by
  have hpoly :=
    eventually_fullEntryHiddenTaylorScoreComparisonEnvelope_quarterRank_le_polyRankExp
      hR hD target
  have hscoreDecay :=
    eventually_natCast_pow_mul_exp_neg_logarithmicHiddenRank_lt_logarithmicTailTolerance
      hR 16 (1 / 16) K 9 (by norm_num) (by norm_num) hK
  filter_upwards [hpoly, hscoreDecay] with n hpoly hscoreDecay
  dsimp only
  let r := logarithmicHiddenRank R n
  let q := logarithmicTailTolerance n (D + 5)
  let B := fullEntryGaussianTrainableThreshold n r q
  let W := fullEntryGaussianOuterThreshold n r q
  have hExpEq : -(1 / 16 * (r : ℝ)) = -((r : ℝ) / 16) := by ring
  rw [hExpEq] at hscoreDecay
  calc
    initializationFullEntryHiddenTaylorScoreComparisonEnvelope
        n r (r / 4) B W B (B + target.coefficientSum) 1 ≤
          16 * (n : ℝ) ^ 9 * Real.exp (-((r : ℝ) / 16)) := hpoly
    _ < logarithmicTailTolerance n K := by
      (convert hscoreDecay using 1; ring)

/-- At the actual shared thresholds, the quarter-rank Taylor error fits
within half of the rational common-energy atlas quantile. -/
theorem eventually_compactifiedChordActualScore_quarterRank_taylorFits_polynomialSigma
    {R D K : ℝ} (hR : 2 ≤ R) (hD : 0 ≤ D) (hK : 0 ≤ K)
    (target : RealTrigPolynomial) :
    ∀ᶠ n : ℕ in atTop,
      let r := logarithmicHiddenRank R n
      let qEntry := logarithmicTailTolerance n (D + 5)
      let B := fullEntryGaussianTrainableThreshold n r qEntry
      let W := fullEntryGaussianOuterThreshold n r qEntry
      let L := B + target.coefficientSum +
        frozenResidualNormLogarithmicRadius n (D + 3)
      let u := logarithmicTailTolerance n (D + 2) / (8 * (1 + L))
      let energyCeiling := (n : ℝ) ^ 2 * (B + target.coefficientSum + (n : ℝ)) ^ 2
      let qAtlas := logarithmicTailTolerance n K
      Real.sqrt (5 : ℝ) *
          initializationFullEntryHiddenTaylorScoreComparisonEnvelope
            n r (r / 4) B W B (B + target.coefficientSum) 1 ≤
        initializationResidualFloorSharedQuantile
          (compactifiedChordActualScorePolynomialSigma r u energyCeiling) qAtlas / 2 := by
  let C : ℝ := 7 + target.coefficientSum + D
  have hC : 0 < C := by
    dsimp only [C]
    have hcoeff := target.coefficientSum_nonneg
    linarith
  have hQ : 0 ≤ K + 5 * (D + 3) := by linarith
  have hpoly :=
    eventually_fullEntryHiddenTaylorScoreComparisonEnvelope_quarterRank_le_polyRankExp
      hR hD target
  have henergy := eventually_compactifiedChordActualScore_widthEnergyCeiling_le_pow_five
    (R := R) hD target
  have huLower := eventually_compactifiedChordActualScore_energyFloorParameter_lower
    (R := R) hD target
  have hRpos : 0 < R := by linarith
  have hrank : ∀ᶠ n : ℕ in atTop, 1 ≤ logarithmicHiddenRank R n :=
    (tendsto_logarithmicHiddenRank_atTop hRpos).eventually (eventually_ge_atTop 1)
  have hrankUpper := eventually_logarithmicHiddenRank_cast_le_two_mul (R := R)
  have hrate :=
    eventually_natCast_pow_mul_exp_neg_logarithmicHiddenRank_lt_logarithmicTailTolerance
      hR (6144000000 * (8 * C) ^ 5) (1 / 16) (K + 5 * (D + 3)) 20
        (by positivity) (by norm_num) hQ
  filter_upwards [eventually_gt_atTop 1, hpoly, henergy, huLower, hrank,
    hrankUpper, hrate] with n hn hpoly henergy huLower hr hrUpper hrate
  dsimp only
  let r := logarithmicHiddenRank R n
  let qEntry := logarithmicTailTolerance n (D + 5)
  let B := fullEntryGaussianTrainableThreshold n r qEntry
  let W := fullEntryGaussianOuterThreshold n r qEntry
  let L := B + target.coefficientSum + frozenResidualNormLogarithmicRadius n (D + 3)
  let u := logarithmicTailTolerance n (D + 2) / (8 * (1 + L))
  let energyCeiling := (n : ℝ) ^ 2 * (B + target.coefficientSum + (n : ℝ)) ^ 2
  let qAtlas := logarithmicTailTolerance n K
  let qNext := logarithmicTailTolerance n (D + 3)
  let err := initializationFullEntryHiddenTaylorScoreComparisonEnvelope
    n r (r / 4) B W B (B + target.coefficientSum) 1
  have hB : 0 ≤ B := Real.sqrt_nonneg _
  have hW : 0 ≤ W := Real.sqrt_nonneg _
  have herrNonneg : 0 ≤ err := by
    have hcoeff := target.coefficientSum_nonneg
    dsimp only [err, initializationFullEntryHiddenTaylorScoreComparisonEnvelope,
      initializationFullEntryHiddenTaylorPhaseTail]
    positivity
  have hrate' : (6144000000 * (8 * C) ^ 5) *
      ((n : ℝ) ^ 20 * Real.exp (-((r : ℝ) / 16))) ≤ qAtlas * qNext ^ 5 := by
    have hExpEq : -(1 / 16 * (r : ℝ)) = -((r : ℝ) / 16) := by ring
    rw [hExpEq] at hrate
    have hproduct := logarithmicTailTolerance_mul_pow hn K (D + 3) 5
    calc
      (6144000000 * (8 * C) ^ 5) *
          ((n : ℝ) ^ 20 * Real.exp (-((r : ℝ) / 16))) ≤
        logarithmicTailTolerance n (K + 5 * (D + 3)) := by
          simpa only [C, r, mul_assoc] using hrate.le
      _ = qAtlas * qNext ^ 5 := by
        simpa only [qAtlas, qNext, Nat.cast_ofNat] using hproduct.symm
  exact compactifiedChordActualScore_polynomialSigma_taylorFit_of_rate
    (n := n) (r := r) (u := u) (energyCeiling := energyCeiling)
    (q := qAtlas) (qNext := qNext) (C := C) (err := err)
    (by omega) hr hrUpper henergy.1 henergy.2 hC
    (logarithmicTailTolerance_pos hn K)
    (logarithmicTailTolerance_pos hn (D + 3)) huLower
    herrNonneg hpoly hrate'

/-- The calibrated factorial Taylor error also fits half of the same atlas
quantile, with one additional polynomial width power in the decay rate. -/
theorem
    eventually_compactifiedChordActualScore_quarterRank_scaledFactorial_taylorFits_polynomialSigma
    {R D K : ℝ} (hR : 2 ≤ R) (hD : 0 ≤ D) (hK : 0 ≤ K)
    (target : RealTrigPolynomial) :
    ∀ᶠ n : ℕ in atTop,
      let r := logarithmicHiddenRank R n
      let qEntry := logarithmicTailTolerance n (D + 5)
      let factorialScale := factorialCauchyAllOrderCalibrationAmplitude r (qEntry / 8)
      let B := fullEntryGaussianTrainableThreshold n r qEntry
      let W := fullEntryGaussianOuterThreshold n r qEntry
      let L := B + target.coefficientSum +
        frozenResidualNormLogarithmicRadius n (D + 3)
      let u := logarithmicTailTolerance n (D + 2) / (8 * (1 + L))
      let energyCeiling := (n : ℝ) ^ 2 * (B + target.coefficientSum + (n : ℝ)) ^ 2
      let qAtlas := logarithmicTailTolerance n K
      Real.sqrt (5 : ℝ) *
          initializationFullEntryScaledFactorialCauchyHiddenTaylorScoreComparisonEnvelope
            n r (r / 4) B factorialScale W B (B + target.coefficientSum) 1 ≤
        initializationResidualFloorSharedQuantile
          (compactifiedChordActualScorePolynomialSigma r u energyCeiling) qAtlas / 2 := by
  let C : ℝ := 7 + target.coefficientSum + D
  have hC : 0 < C := by
    dsimp only [C]
    have hcoeff := target.coefficientSum_nonneg
    linarith
  have hQ : 0 ≤ K + 5 * (D + 3) := by linarith
  have hpoly :=
    eventually_fullEntryScaledFactorialScoreEnvelope_quarterRank_le_polyRankExp
      hR hD target
  have henergy := eventually_compactifiedChordActualScore_widthEnergyCeiling_le_pow_five
    (R := R) hD target
  have huLower := eventually_compactifiedChordActualScore_energyFloorParameter_lower
    (R := R) hD target
  have hRpos : 0 < R := by linarith
  have hrank : ∀ᶠ n : ℕ in atTop, 1 ≤ logarithmicHiddenRank R n :=
    (tendsto_logarithmicHiddenRank_atTop hRpos).eventually (eventually_ge_atTop 1)
  have hrankUpper := eventually_logarithmicHiddenRank_cast_le_two_mul (R := R)
  have hrate :=
    eventually_natCast_pow_mul_exp_neg_logarithmicHiddenRank_lt_logarithmicTailTolerance
      hR (6144000000 * (8 * C) ^ 5) (1 / 16) (K + 5 * (D + 3)) 21
        (by positivity) (by norm_num) hQ
  filter_upwards [eventually_gt_atTop 1, hpoly, henergy, huLower, hrank,
    hrankUpper, hrate] with n hn hpoly henergy huLower hr hrUpper hrate
  dsimp only
  let r := logarithmicHiddenRank R n
  let qEntry := logarithmicTailTolerance n (D + 5)
  let factorialScale := factorialCauchyAllOrderCalibrationAmplitude r (qEntry / 8)
  let B := fullEntryGaussianTrainableThreshold n r qEntry
  let W := fullEntryGaussianOuterThreshold n r qEntry
  let L := B + target.coefficientSum + frozenResidualNormLogarithmicRadius n (D + 3)
  let u := logarithmicTailTolerance n (D + 2) / (8 * (1 + L))
  let energyCeiling := (n : ℝ) ^ 2 * (B + target.coefficientSum + (n : ℝ)) ^ 2
  let qAtlas := logarithmicTailTolerance n K
  let qNext := logarithmicTailTolerance n (D + 3)
  let err := initializationFullEntryScaledFactorialCauchyHiddenTaylorScoreComparisonEnvelope
    n r (r / 4) B factorialScale W B (B + target.coefficientSum) 1
  have hB : 0 ≤ B := Real.sqrt_nonneg _
  have hW : 0 ≤ W := Real.sqrt_nonneg _
  have herrNonneg : 0 ≤ err := by
    have hcoeff := target.coefficientSum_nonneg
    have hfactorial : 0 ≤ factorialScale := by
      dsimp only [factorialScale, factorialCauchyAllOrderCalibrationAmplitude]
      positivity
    dsimp only [err,
      initializationFullEntryScaledFactorialCauchyHiddenTaylorScoreComparisonEnvelope,
      initializationFullEntryScaledFactorialCauchyHiddenTaylorPhaseTail,
      initializationScoreComparisonErrorOfTail,
      initializationFullEntryHiddenTaylorPhaseTail]
    positivity
  have hrate' : (6144000000 * (8 * C) ^ 5) *
      ((n : ℝ) ^ 21 * Real.exp (-((r : ℝ) / 16))) ≤ qAtlas * qNext ^ 5 := by
    have hExpEq : -(1 / 16 * (r : ℝ)) = -((r : ℝ) / 16) := by ring
    rw [hExpEq] at hrate
    have hproduct := logarithmicTailTolerance_mul_pow hn K (D + 3) 5
    calc
      (6144000000 * (8 * C) ^ 5) *
          ((n : ℝ) ^ 21 * Real.exp (-((r : ℝ) / 16))) ≤
        logarithmicTailTolerance n (K + 5 * (D + 3)) := by
          simpa only [C, r, mul_assoc] using hrate.le
      _ = qAtlas * qNext ^ 5 := by
        simpa only [qAtlas, qNext, Nat.cast_ofNat] using hproduct.symm
  exact compactifiedChordActualScore_polynomialSigma_taylorFit_of_rate_extraWidth
    (n := n) (r := r) (u := u) (energyCeiling := energyCeiling)
    (q := qAtlas) (qNext := qNext) (C := C) (err := err)
    (by omega) hr hrUpper henergy.1 henergy.2 hC
    (logarithmicTailTolerance_pos hn K)
    (logarithmicTailTolerance_pos hn (D + 3)) huLower
    herrNonneg hpoly hrate'

/-- Half of the explicit atlas quantile is a positive literal-score radius;
the other half absorbs the Taylor error, and the fifth-power charge is paid. -/
theorem eventually_compactifiedChordActualScore_polynomialSigma_atlasCharge_le
    {R D K : ℝ} (hR : 2 ≤ R) (hD : 0 ≤ D) (hK : 0 < K)
    (target : RealTrigPolynomial) :
    ∀ᶠ n : ℕ in atTop,
      let r := logarithmicHiddenRank R n
      let qEntry := logarithmicTailTolerance n (D + 5)
      let B := fullEntryGaussianTrainableThreshold n r qEntry
      let W := fullEntryGaussianOuterThreshold n r qEntry
      let L := B + target.coefficientSum +
        frozenResidualNormLogarithmicRadius n (D + 3)
      let u := logarithmicTailTolerance n (D + 2) / (8 * (1 + L))
      let energyCeiling := (n : ℝ) ^ 2 * (B + target.coefficientSum + (n : ℝ)) ^ 2
      let qAtlas := logarithmicTailTolerance n K
      let sigma := compactifiedChordActualScorePolynomialSigma r u energyCeiling
      let t := initializationResidualFloorSharedQuantile sigma qAtlas /
        (2 * Real.sqrt (5 : ℝ))
      0 < t ∧
        Real.sqrt (5 : ℝ) *
            (t + initializationFullEntryHiddenTaylorScoreComparisonEnvelope
              n r (r / 4) B W B (B + target.coefficientSum) 1) ≤
          initializationResidualFloorSharedQuantile sigma qAtlas ∧
        ((ENNReal.ofReal ((√(2 * Real.pi) * sigma)⁻¹) *
          ENNReal.ofReal (2 * (Real.sqrt (5 : ℝ) *
            (t + initializationFullEntryHiddenTaylorScoreComparisonEnvelope
              n r (r / 4) B W B (B + target.coefficientSum) 1)))) ^ 5).toReal ≤
            qAtlas / 8 := by
  have hfit :=
    eventually_compactifiedChordActualScore_quarterRank_taylorFits_polynomialSigma
      hR hD hK.le target
  have hadm := eventually_compactifiedChordActualScore_polynomialSigma_admissible
    (D := D) hR target
  have henergy := eventually_compactifiedChordActualScore_widthEnergyCeiling_le_pow_five
    (R := R) hD target
  have hqOne := eventually_logarithmicTailTolerance_lt hK
    (by norm_num : (0 : ℝ) < 1)
  filter_upwards [eventually_gt_atTop 1, hfit, hadm, henergy, hqOne]
    with n hn hfit hadm henergy hqOne
  dsimp only
  let r := logarithmicHiddenRank R n
  let qEntry := logarithmicTailTolerance n (D + 5)
  let B := fullEntryGaussianTrainableThreshold n r qEntry
  let W := fullEntryGaussianOuterThreshold n r qEntry
  let L := B + target.coefficientSum + frozenResidualNormLogarithmicRadius n (D + 3)
  let u := logarithmicTailTolerance n (D + 2) / (8 * (1 + L))
  let energyCeiling := (n : ℝ) ^ 2 * (B + target.coefficientSum + (n : ℝ)) ^ 2
  let qAtlas := logarithmicTailTolerance n K
  let sigma := compactifiedChordActualScorePolynomialSigma r u energyCeiling
  let err := initializationFullEntryHiddenTaylorScoreComparisonEnvelope
    n r (r / 4) B W B (B + target.coefficientSum) 1
  let t := initializationResidualFloorSharedQuantile sigma qAtlas /
    (2 * Real.sqrt (5 : ℝ))
  have hsigma : 0 < sigma := (hadm energyCeiling henergy.1).1
  have hq : 0 < qAtlas := logarithmicTailTolerance_pos hn K
  have hquant : 0 < initializationResidualFloorSharedQuantile sigma qAtlas := by
    unfold initializationResidualFloorSharedQuantile
    positivity
  have hroot : 0 < Real.sqrt (5 : ℝ) := Real.sqrt_pos.2 (by norm_num)
  have ht : 0 < t := by
    dsimp only [t]
    positivity
  have htHalf : Real.sqrt (5 : ℝ) * t =
      initializationResidualFloorSharedQuantile sigma qAtlas / 2 := by
    dsimp only [t]
    field_simp
  have hfit' : Real.sqrt (5 : ℝ) * (t + err) ≤
      initializationResidualFloorSharedQuantile sigma qAtlas := by
    rw [mul_add, htHalf]
    linarith
  exact ⟨ht, hfit',
    compactifiedChordActualScore_atlasCharge_toReal_le_q_div_eight
      hsigma hq hqOne.le hfit'⟩

/-- The positive half-quantile radius also pays the scaled-factorial atlas
charge once the calibrated Taylor error fits its other half. -/
theorem eventually_compactifiedChordActualScore_polynomialSigma_scaledFactorial_atlasCharge_le
    {R D K : ℝ} (hR : 2 ≤ R) (hD : 0 ≤ D) (hK : 0 < K)
    (target : RealTrigPolynomial) :
    ∀ᶠ n : ℕ in atTop,
      let r := logarithmicHiddenRank R n
      let qEntry := logarithmicTailTolerance n (D + 5)
      let factorialScale := factorialCauchyAllOrderCalibrationAmplitude r (qEntry / 8)
      let B := fullEntryGaussianTrainableThreshold n r qEntry
      let W := fullEntryGaussianOuterThreshold n r qEntry
      let L := B + target.coefficientSum +
        frozenResidualNormLogarithmicRadius n (D + 3)
      let u := logarithmicTailTolerance n (D + 2) / (8 * (1 + L))
      let energyCeiling := (n : ℝ) ^ 2 * (B + target.coefficientSum + (n : ℝ)) ^ 2
      let qAtlas := logarithmicTailTolerance n K
      let sigma := compactifiedChordActualScorePolynomialSigma r u energyCeiling
      let t := initializationResidualFloorSharedQuantile sigma qAtlas /
        (2 * Real.sqrt (5 : ℝ))
      0 < t ∧
        Real.sqrt (5 : ℝ) *
            (t + initializationFullEntryScaledFactorialCauchyHiddenTaylorScoreComparisonEnvelope
              n r (r / 4) B factorialScale W B (B + target.coefficientSum) 1) ≤
          initializationResidualFloorSharedQuantile sigma qAtlas ∧
        ((ENNReal.ofReal ((√(2 * Real.pi) * sigma)⁻¹) *
          ENNReal.ofReal (2 * (Real.sqrt (5 : ℝ) *
            (t + initializationFullEntryScaledFactorialCauchyHiddenTaylorScoreComparisonEnvelope
              n r (r / 4) B factorialScale W B
                (B + target.coefficientSum) 1)))) ^ 5).toReal ≤
            qAtlas / 8 := by
  have hfit :=
    eventually_compactifiedChordActualScore_quarterRank_scaledFactorial_taylorFits_polynomialSigma
      hR hD hK.le target
  have hadm := eventually_compactifiedChordActualScore_polynomialSigma_admissible
    (D := D) hR target
  have henergy := eventually_compactifiedChordActualScore_widthEnergyCeiling_le_pow_five
    (R := R) hD target
  have hqOne := eventually_logarithmicTailTolerance_lt hK
    (by norm_num : (0 : ℝ) < 1)
  filter_upwards [eventually_gt_atTop 1, hfit, hadm, henergy, hqOne]
    with n hn hfit hadm henergy hqOne
  dsimp only
  let r := logarithmicHiddenRank R n
  let qEntry := logarithmicTailTolerance n (D + 5)
  let factorialScale := factorialCauchyAllOrderCalibrationAmplitude r (qEntry / 8)
  let B := fullEntryGaussianTrainableThreshold n r qEntry
  let W := fullEntryGaussianOuterThreshold n r qEntry
  let L := B + target.coefficientSum + frozenResidualNormLogarithmicRadius n (D + 3)
  let u := logarithmicTailTolerance n (D + 2) / (8 * (1 + L))
  let energyCeiling := (n : ℝ) ^ 2 * (B + target.coefficientSum + (n : ℝ)) ^ 2
  let qAtlas := logarithmicTailTolerance n K
  let sigma := compactifiedChordActualScorePolynomialSigma r u energyCeiling
  let err := initializationFullEntryScaledFactorialCauchyHiddenTaylorScoreComparisonEnvelope
    n r (r / 4) B factorialScale W B (B + target.coefficientSum) 1
  let t := initializationResidualFloorSharedQuantile sigma qAtlas /
    (2 * Real.sqrt (5 : ℝ))
  have hsigma : 0 < sigma := (hadm energyCeiling henergy.1).1
  have hq : 0 < qAtlas := logarithmicTailTolerance_pos hn K
  have hquant : 0 < initializationResidualFloorSharedQuantile sigma qAtlas := by
    unfold initializationResidualFloorSharedQuantile
    positivity
  have hroot : 0 < Real.sqrt (5 : ℝ) := Real.sqrt_pos.2 (by norm_num)
  have ht : 0 < t := by
    dsimp only [t]
    positivity
  have htHalf : Real.sqrt (5 : ℝ) * t =
      initializationResidualFloorSharedQuantile sigma qAtlas / 2 := by
    dsimp only [t]
    field_simp
  have hfit' : Real.sqrt (5 : ℝ) * (t + err) ≤
      initializationResidualFloorSharedQuantile sigma qAtlas := by
    rw [mul_add, htHalf]
    linarith
  exact ⟨ht, hfit',
    compactifiedChordActualScore_atlasCharge_toReal_le_q_div_eight
      hsigma hq hqOne.le hfit'⟩

/-- A common lower-tail event for all compactified endpoints can be inserted
into the actual-score volume atlas at any fixed endpoint. -/
theorem measure_compactifiedChordActualScore_sq_le_of_uniform_energy_tail
    {n r M : ℕ} (B A W H : ℝ) (target : RealTrigPolynomial)
    (p : CompactifiedChordEndpoint) {energyFloor energyCeiling sigma t : ℝ}
    {lowerCharge upperCharge : ℝ≥0∞}
    (hn : n ≠ 0) (hcenter : 1 ≤ ((n : ℝ) + 1) * H)
    (hB : 0 ≤ B) (hA : 0 ≤ A) (hW : 0 ≤ W) (hH : 0 ≤ H)
    (hrank : 2 * (M + 3) < r) (henergyFloor : 0 ≤ energyFloor)
    (hT : 0 < 5 * (outerWeightVariance r : ℝ) * energyCeiling)
    (hsigmaSq : sigma ^ 2 ≤
      ((outerWeightVariance r : ℝ) * energyFloor) ^ 5 * (1 / 32 : ℝ) /
        (5 * (outerWeightVariance r : ℝ) * energyCeiling) ^ 4)
    (ht : 0 ≤ t)
    (hthreshold : 0 ≤
      t + initializationFullEntryHiddenTaylorScoreComparisonEnvelope n r M A W H
        (B + target.coefficientSum) 1)
    (hsigma : 0 < sigma)
    (hlower :
      (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
        {z | ∃ q : CompactifiedChordEndpoint,
          compactifiedChordConditionalCoefficientEnergy n r M target q.1.1 q.1.2
            (nonAmplitudeEnvironmentTuple n r z)
            (initializationStandardizedOutputAmplitudeEuclideanVector n r z) ≤
              energyFloor} ≤ lowerCharge)
    (hupper :
      (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
        {z | energyCeiling <
          initializationEnvironmentDependentFrozenCommonSectionCoefficientEnergy
            n r M target.eval
            (outerWeightMatrixEnvironmentCompactifiedChordSectionFamily
              n r 5 p.1.1 p.1.2)
            (outerWeightMatrixEnvironmentTuple n r z,
              (initializationOuterWeightMatrixEnvironmentHiddenTaylorProjectionPairFunctional
                n r M z).fst)} ≤ upperCharge) :
    (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
      {z | ∑ i, (initialHiddenKickCompactifiedChordScore
        (nonAmplitudeEnvironmentTuple n r z) target.eval
        (initializationOutputAmplitudeVector n r z) (decodeInitialization z).1
        p.1.1 p.1.2 i) ^ 2 ≤ t ^ 2} ≤
      lowerCharge + upperCharge +
        ENNReal.ofReal (fullEntryGaussianFailureBudget n r B A W H +
          (∑' q : Fin r × {m : ℕ // 0 < m}, factorialCauchyThresholdTail q.2).toReal) +
        (ENNReal.ofReal ((√(2 * Real.pi) * sigma)⁻¹) *
          ENNReal.ofReal (2 * (Real.sqrt (5 : ℝ) *
            (t + initializationFullEntryHiddenTaylorScoreComparisonEnvelope
              n r M A W H (B + target.coefficientSum) 1)))) ^ 5 := by
  let μ : Measure (InitializationCoordinate n r → ℝ) := initializationProbabilitySpace n r
  let raw := fun z : InitializationCoordinate n r → ℝ ↦
    initializationEnvironmentDependentFrozenCommonSectionCoefficientEnergy
      n r M target.eval
      (outerWeightMatrixEnvironmentCompactifiedChordSectionFamily n r 5 p.1.1 p.1.2)
      (outerWeightMatrixEnvironmentTuple n r z,
        (initializationOuterWeightMatrixEnvironmentHiddenTaylorProjectionPairFunctional
          n r M z).fst)
  let conditional := fun z : InitializationCoordinate n r → ℝ ↦
    compactifiedChordConditionalCoefficientEnergy n r M target p.1.1 p.1.2
      (nonAmplitudeEnvironmentTuple n r z)
      (initializationStandardizedOutputAmplitudeEuclideanVector n r z)
  let band := (fun z : InitializationCoordinate n r → ℝ ↦
    (outerWeightMatrixEnvironmentTuple n r z,
      (initializationOuterWeightMatrixEnvironmentHiddenTaylorProjectionPairFunctional
        n r M z).fst)) ⁻¹'
      initializationEnvironmentDependentFrozenCommonSectionEnergyBandEvent
        n r M target.eval
        (outerWeightMatrixEnvironmentCompactifiedChordSectionFamily
          n r 5 p.1.1 p.1.2) energyFloor energyCeiling
  have hraw : ∀ z, raw z = conditional z := by
    intro z
    simpa only [raw, conditional, compactifiedChordConditionalCoefficientEnergy,
      frozenHiddenTaylorStandardizedConditionalCoefficientEnergy,
      frozenHiddenTaylorStandardizedConditionalCoefficient,
      frozenHiddenTaylorConditionalCoefficientEnergy] using
      initializationEnvironmentDependentFrozenCommonSectionCoefficientEnergy_compactifiedChord_eq
        hn z target.eval p.1.1 p.1.2
  have hsubset : bandᶜ ⊆
      {z | ∃ q : CompactifiedChordEndpoint,
        compactifiedChordConditionalCoefficientEnergy n r M target q.1.1 q.1.2
          (nonAmplitudeEnvironmentTuple n r z)
          (initializationStandardizedOutputAmplitudeEuclideanVector n r z) ≤ energyFloor} ∪
        {z | energyCeiling < raw z} := by
    intro z hz
    change ¬ (energyFloor ≤ raw z ∧ raw z ≤ energyCeiling) at hz
    by_cases hfloor : energyFloor ≤ raw z
    · exact Or.inr (lt_of_not_ge fun hceiling ↦ hz ⟨hfloor, hceiling⟩)
    · left
      refine ⟨p, ?_⟩
      change conditional z ≤ energyFloor
      rw [← hraw z]
      exact (lt_of_not_ge hfloor).le
  have hband : μ bandᶜ ≤ lowerCharge + upperCharge := by
    calc
      μ bandᶜ ≤ μ ({z | ∃ q : CompactifiedChordEndpoint,
          compactifiedChordConditionalCoefficientEnergy n r M target q.1.1 q.1.2
            (nonAmplitudeEnvironmentTuple n r z)
            (initializationStandardizedOutputAmplitudeEuclideanVector n r z) ≤ energyFloor} ∪
          {z | energyCeiling < raw z}) := measure_mono hsubset
      _ ≤ μ {z | ∃ q : CompactifiedChordEndpoint,
            compactifiedChordConditionalCoefficientEnergy n r M target q.1.1 q.1.2
              (nonAmplitudeEnvironmentTuple n r z)
              (initializationStandardizedOutputAmplitudeEuclideanVector n r z) ≤
                energyFloor} + μ {z | energyCeiling < raw z} := measure_union_le _ _
      _ ≤ lowerCharge + upperCharge := add_le_add hlower hupper
  have hscore := measure_initialHiddenKickCompactifiedChordScore_sum_sq_le_of_commonEnergyBand
    B A W H M target p.1.1 p.1.2 hn hcenter hB hA hW hH hrank henergyFloor
      (energyCeiling := energyCeiling) (sigma := sigma) hT hsigmaSq ht hthreshold hsigma
  calc
    μ {z | ∑ i, (initialHiddenKickCompactifiedChordScore
        (nonAmplitudeEnvironmentTuple n r z) target.eval
        (initializationOutputAmplitudeVector n r z) (decodeInitialization z).1
        p.1.1 p.1.2 i) ^ 2 ≤ t ^ 2} ≤
      μ bandᶜ +
        ENNReal.ofReal (fullEntryGaussianFailureBudget n r B A W H +
          (∑' q : Fin r × {m : ℕ // 0 < m}, factorialCauchyThresholdTail q.2).toReal) +
        (ENNReal.ofReal ((√(2 * Real.pi) * sigma)⁻¹) *
          ENNReal.ofReal (2 * (Real.sqrt (5 : ℝ) *
            (t + initializationFullEntryHiddenTaylorScoreComparisonEnvelope
              n r M A W H (B + target.coefficientSum) 1)))) ^ 5 := by
        simpa only [μ, band] using hscore
    _ ≤ lowerCharge + upperCharge +
        ENNReal.ofReal (fullEntryGaussianFailureBudget n r B A W H +
          (∑' q : Fin r × {m : ℕ // 0 < m}, factorialCauchyThresholdTail q.2).toReal) +
        (ENNReal.ofReal ((√(2 * Real.pi) * sigma)⁻¹) *
          ENNReal.ofReal (2 * (Real.sqrt (5 : ℝ) *
            (t + initializationFullEntryHiddenTaylorScoreComparisonEnvelope
              n r M A W H (B + target.coefficientSum) 1)))) ^ 5 := by
        gcongr

/-- The calibrated scaled-factorial atlas and a uniform energy tail bound
the literal compactified score at any fixed endpoint. -/
theorem measure_compactifiedChordActualScore_sq_le_of_uniform_energy_tail_scaled
    {n r M : ℕ} (B A W H : ℝ) (target : RealTrigPolynomial)
    (p : CompactifiedChordEndpoint) {delta energyFloor energyCeiling sigma t : ℝ}
    {lowerCharge upperCharge : ℝ≥0∞}
    (hn : n ≠ 0) (hr : r ≠ 0) (hdelta : 0 < delta)
    (hsmall : delta ≤ 20 * (r : ℝ)) (hcenter : 1 ≤ ((n : ℝ) + 1) * H)
    (hB : 0 ≤ B) (hA : 0 ≤ A) (hW : 0 ≤ W) (hH : 0 ≤ H)
    (hrank : 2 * (M + 3) < r) (henergyFloor : 0 ≤ energyFloor)
    (hT : 0 < 5 * (outerWeightVariance r : ℝ) * energyCeiling)
    (hsigmaSq : sigma ^ 2 ≤
      ((outerWeightVariance r : ℝ) * energyFloor) ^ 5 * (1 / 32 : ℝ) /
        (5 * (outerWeightVariance r : ℝ) * energyCeiling) ^ 4)
    (ht : 0 ≤ t)
    (hthreshold : 0 ≤
      t + initializationFullEntryScaledFactorialCauchyHiddenTaylorScoreComparisonEnvelope
        n r M A (factorialCauchyAllOrderCalibrationAmplitude r delta) W H
          (B + target.coefficientSum) 1)
    (hsigma : 0 < sigma)
    (hlower :
      (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
        {z | ∃ q : CompactifiedChordEndpoint,
          compactifiedChordConditionalCoefficientEnergy n r M target q.1.1 q.1.2
            (nonAmplitudeEnvironmentTuple n r z)
            (initializationStandardizedOutputAmplitudeEuclideanVector n r z) ≤
              energyFloor} ≤ lowerCharge)
    (hupper :
      (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
        {z | energyCeiling <
          initializationEnvironmentDependentFrozenCommonSectionCoefficientEnergy
            n r M target.eval
            (outerWeightMatrixEnvironmentCompactifiedChordSectionFamily
              n r 5 p.1.1 p.1.2)
            (outerWeightMatrixEnvironmentTuple n r z,
              (initializationOuterWeightMatrixEnvironmentHiddenTaylorProjectionPairFunctional
                n r M z).fst)} ≤ upperCharge) :
    (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
      {z | ∑ i, (initialHiddenKickCompactifiedChordScore
        (nonAmplitudeEnvironmentTuple n r z) target.eval
        (initializationOutputAmplitudeVector n r z) (decodeInitialization z).1
        p.1.1 p.1.2 i) ^ 2 ≤ t ^ 2} ≤
      lowerCharge + upperCharge +
        ENNReal.ofReal (fullEntryGaussianFailureBudget n r B A W H + delta) +
        (ENNReal.ofReal ((√(2 * Real.pi) * sigma)⁻¹) *
          ENNReal.ofReal (2 * (Real.sqrt (5 : ℝ) *
            (t + initializationFullEntryScaledFactorialCauchyHiddenTaylorScoreComparisonEnvelope
              n r M A (factorialCauchyAllOrderCalibrationAmplitude r delta) W H
                (B + target.coefficientSum) 1)))) ^ 5 := by
  let μ : Measure (InitializationCoordinate n r → ℝ) := initializationProbabilitySpace n r
  let raw := fun z : InitializationCoordinate n r → ℝ ↦
    initializationEnvironmentDependentFrozenCommonSectionCoefficientEnergy
      n r M target.eval
      (outerWeightMatrixEnvironmentCompactifiedChordSectionFamily n r 5 p.1.1 p.1.2)
      (outerWeightMatrixEnvironmentTuple n r z,
        (initializationOuterWeightMatrixEnvironmentHiddenTaylorProjectionPairFunctional
          n r M z).fst)
  let conditional := fun z : InitializationCoordinate n r → ℝ ↦
    compactifiedChordConditionalCoefficientEnergy n r M target p.1.1 p.1.2
      (nonAmplitudeEnvironmentTuple n r z)
      (initializationStandardizedOutputAmplitudeEuclideanVector n r z)
  let band := (fun z : InitializationCoordinate n r → ℝ ↦
    (outerWeightMatrixEnvironmentTuple n r z,
      (initializationOuterWeightMatrixEnvironmentHiddenTaylorProjectionPairFunctional
        n r M z).fst)) ⁻¹'
      initializationEnvironmentDependentFrozenCommonSectionEnergyBandEvent
        n r M target.eval
        (outerWeightMatrixEnvironmentCompactifiedChordSectionFamily
          n r 5 p.1.1 p.1.2) energyFloor energyCeiling
  have hraw : ∀ z, raw z = conditional z := by
    intro z
    simpa only [raw, conditional, compactifiedChordConditionalCoefficientEnergy,
      frozenHiddenTaylorStandardizedConditionalCoefficientEnergy,
      frozenHiddenTaylorStandardizedConditionalCoefficient,
      frozenHiddenTaylorConditionalCoefficientEnergy] using
      initializationEnvironmentDependentFrozenCommonSectionCoefficientEnergy_compactifiedChord_eq
        hn z target.eval p.1.1 p.1.2
  have hsubset : bandᶜ ⊆
      {z | ∃ q : CompactifiedChordEndpoint,
        compactifiedChordConditionalCoefficientEnergy n r M target q.1.1 q.1.2
          (nonAmplitudeEnvironmentTuple n r z)
          (initializationStandardizedOutputAmplitudeEuclideanVector n r z) ≤ energyFloor} ∪
        {z | energyCeiling < raw z} := by
    intro z hz
    change ¬ (energyFloor ≤ raw z ∧ raw z ≤ energyCeiling) at hz
    by_cases hfloor : energyFloor ≤ raw z
    · exact Or.inr (lt_of_not_ge fun hceiling ↦ hz ⟨hfloor, hceiling⟩)
    · left
      refine ⟨p, ?_⟩
      change conditional z ≤ energyFloor
      rw [← hraw z]
      exact (lt_of_not_ge hfloor).le
  have hband : μ bandᶜ ≤ lowerCharge + upperCharge := by
    calc
      μ bandᶜ ≤ μ ({z | ∃ q : CompactifiedChordEndpoint,
          compactifiedChordConditionalCoefficientEnergy n r M target q.1.1 q.1.2
            (nonAmplitudeEnvironmentTuple n r z)
            (initializationStandardizedOutputAmplitudeEuclideanVector n r z) ≤ energyFloor} ∪
          {z | energyCeiling < raw z}) := measure_mono hsubset
      _ ≤ μ {z | ∃ q : CompactifiedChordEndpoint,
            compactifiedChordConditionalCoefficientEnergy n r M target q.1.1 q.1.2
              (nonAmplitudeEnvironmentTuple n r z)
              (initializationStandardizedOutputAmplitudeEuclideanVector n r z) ≤
                energyFloor} + μ {z | energyCeiling < raw z} := measure_union_le _ _
      _ ≤ lowerCharge + upperCharge := add_le_add hlower hupper
  have hscore :=
    measure_initialHiddenKickCompactifiedChordScore_sum_sq_le_of_commonEnergyBand_scaled
    B A W H M target p.1.1 p.1.2 hn hr hdelta hsmall hcenter hB hA hW hH hrank henergyFloor
      (energyCeiling := energyCeiling) (sigma := sigma) hT hsigmaSq ht hthreshold hsigma
  calc
    μ {z | ∑ i, (initialHiddenKickCompactifiedChordScore
        (nonAmplitudeEnvironmentTuple n r z) target.eval
        (initializationOutputAmplitudeVector n r z) (decodeInitialization z).1
        p.1.1 p.1.2 i) ^ 2 ≤ t ^ 2} ≤
      μ bandᶜ +
        ENNReal.ofReal (fullEntryGaussianFailureBudget n r B A W H + delta) +
        (ENNReal.ofReal ((√(2 * Real.pi) * sigma)⁻¹) *
          ENNReal.ofReal (2 * (Real.sqrt (5 : ℝ) *
            (t + initializationFullEntryScaledFactorialCauchyHiddenTaylorScoreComparisonEnvelope
              n r M A (factorialCauchyAllOrderCalibrationAmplitude r delta) W H
                (B + target.coefficientSum) 1)))) ^ 5 := by
        simpa only [μ, band] using hscore
    _ ≤ lowerCharge + upperCharge +
        ENNReal.ofReal (fullEntryGaussianFailureBudget n r B A W H + delta) +
        (ENNReal.ofReal ((√(2 * Real.pi) * sigma)⁻¹) *
          ENNReal.ofReal (2 * (Real.sqrt (5 : ℝ) *
            (t + initializationFullEntryScaledFactorialCauchyHiddenTaylorScoreComparisonEnvelope
              n r M A (factorialCauchyAllOrderCalibrationAmplitude r delta) W H
                (B + target.coefficientSum) 1)))) ^ 5 := by
        gcongr

#print axioms measure_compactifiedChordActualScore_sq_le_of_uniform_energy_tail_scaled

/-- The width-bounded continuum energy schedule supplies the lower-tail
charge in the literal score bound at every compactified endpoint. The scalar
atlas margin and Taylor comparison budgets remain explicit. -/
theorem exists_eventually_compactifiedChordActualScore_tail_quarterRank
    {R D : ℝ} (hR : 2 ≤ R) (hD : 0 ≤ D) (target : RealTrigPolynomial) :
    ∀ᶠ n : ℕ in atTop,
      ∃ M : ℕ,
        let r := logarithmicHiddenRank R n
        let B := fullEntryGaussianTrainableThreshold n r
          (logarithmicTailTolerance n (D + 5))
        let W := fullEntryGaussianOuterThreshold n r
          (logarithmicTailTolerance n (D + 5))
        let L := B + target.coefficientSum +
          frozenResidualNormLogarithmicRadius n (D + 3)
        let u := logarithmicTailTolerance n (D + 2) / (8 * (1 + L))
        M = r / 4 ∧ 2 * (M + 3) < r ∧
          ∀ (p : CompactifiedChordEndpoint)
            (A H amplitudeCap biasCap radius sigma t : ℝ),
            let energyCeiling :=
              amplitudeCap ^ 2 * (biasCap + target.coefficientSum + radius) ^ 2
            let upperCharge : ℝ≥0∞ :=
              ENNReal.ofReal (2 * Real.exp
                (-biasCap ^ 2 / (2 * (trainableVariance n : ℝ)))) +
              ENNReal.ofReal (∑ _k : Fin n,
                2 * Real.exp (-amplitudeCap ^ 2 / (2 * (1 / 3 : ℝ)))) +
              ENNReal.ofReal ((1 / 3 : ℝ) / radius ^ 2)
            1 ≤ ((n : ℝ) + 1) * H →
            0 ≤ A → 0 ≤ H → 0 ≤ amplitudeCap → 0 ≤ biasCap → 0 < radius →
            0 < 5 * (outerWeightVariance r : ℝ) * energyCeiling →
            sigma ^ 2 ≤
              ((outerWeightVariance r : ℝ) * (u ^ 2 / 6)) ^ 5 * (1 / 32 : ℝ) /
                (5 * (outerWeightVariance r : ℝ) * energyCeiling) ^ 4 →
            0 ≤ t →
            0 ≤ t + initializationFullEntryHiddenTaylorScoreComparisonEnvelope
              n r M A W H (B + target.coefficientSum) 1 →
            0 < sigma →
            (initializationProbabilitySpace n r :
              Measure (InitializationCoordinate n r → ℝ))
              {z | ∑ i, (initialHiddenKickCompactifiedChordScore
                (nonAmplitudeEnvironmentTuple n r z) target.eval
                (initializationOutputAmplitudeVector n r z) (decodeInitialization z).1
                p.1.1 p.1.2 i) ^ 2 ≤ t ^ 2} ≤
              ENNReal.ofReal (logarithmicTailTolerance n D) + upperCharge +
                ENNReal.ofReal (fullEntryGaussianFailureBudget n r B A W H +
                  (∑' q : Fin r × {m : ℕ // 0 < m},
                    factorialCauchyThresholdTail q.2).toReal) +
                (ENNReal.ofReal ((√(2 * Real.pi) * sigma)⁻¹) *
                  ENNReal.ofReal (2 * (Real.sqrt (5 : ℝ) *
                    (t + initializationFullEntryHiddenTaylorScoreComparisonEnvelope
                      n r M A W H (B + target.coefficientSum) 1)))) ^ 5 := by
  have htail :=
    exists_eventually_compactifiedChordConditionalCoefficientEnergy_continuum_tail_quarterRank
      hR hD target
  filter_upwards [htail, eventually_gt_atTop 0] with n htail hn
  obtain ⟨M, hquarter, hwidth, htail⟩ := htail
  let r := logarithmicHiddenRank R n
  let B := fullEntryGaussianTrainableThreshold n r
    (logarithmicTailTolerance n (D + 5))
  let W := fullEntryGaussianOuterThreshold n r
    (logarithmicTailTolerance n (D + 5))
  let L := B + target.coefficientSum +
    frozenResidualNormLogarithmicRadius n (D + 3)
  let u := logarithmicTailTolerance n (D + 2) / (8 * (1 + L))
  refine ⟨M, ?_⟩
  change M = r / 4 ∧ 2 * (M + 3) < r ∧ _
  refine ⟨?_, hwidth, ?_⟩
  · simpa only [r] using hquarter
  intro p A H amplitudeCap biasCap radius sigma t
  dsimp only
  intro hcenter hA hH hamplitudeCap hbiasCap hradius hT hsigmaSq ht hthreshold hsigma
  let energyCeiling :=
    amplitudeCap ^ 2 * (biasCap + target.coefficientSum + radius) ^ 2
  let upperCharge : ℝ≥0∞ :=
    ENNReal.ofReal (2 * Real.exp
      (-biasCap ^ 2 / (2 * (trainableVariance n : ℝ)))) +
    ENNReal.ofReal (∑ _k : Fin n,
      2 * Real.exp (-amplitudeCap ^ 2 / (2 * (1 / 3 : ℝ)))) +
    ENNReal.ofReal ((1 / 3 : ℝ) / radius ^ 2)
  have hn0 : n ≠ 0 := by omega
  have hB : 0 ≤ B := Real.sqrt_nonneg _
  have hW : 0 ≤ W := Real.sqrt_nonneg _
  have hfloor : 0 ≤ u ^ 2 / 6 := by positivity
  have hlower :
      (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
        {z | ∃ q : CompactifiedChordEndpoint,
          compactifiedChordConditionalCoefficientEnergy n r M target q.1.1 q.1.2
            (nonAmplitudeEnvironmentTuple n r z)
            (initializationStandardizedOutputAmplitudeEuclideanVector n r z) ≤
              u ^ 2 / 6} ≤
        ENNReal.ofReal (logarithmicTailTolerance n D) := by
    simpa only [r, B, L, u] using htail.le
  have hupper :
      (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
        {z | energyCeiling <
          initializationEnvironmentDependentFrozenCommonSectionCoefficientEnergy
            n r M target.eval
            (outerWeightMatrixEnvironmentCompactifiedChordSectionFamily
              n r 5 p.1.1 p.1.2)
            (outerWeightMatrixEnvironmentTuple n r z,
              (initializationOuterWeightMatrixEnvironmentHiddenTaylorProjectionPairFunctional
                n r M z).fst)} ≤ upperCharge := by
    simpa only [energyCeiling, upperCharge] using
      (measure_initializationCommonSectionEnergy_compactifiedChord_lt_le_frequencyUnit_outputBias
        (M := M) hn0 target p.1.1 p.1.2 hamplitudeCap hbiasCap hradius)
  have hscore := measure_compactifiedChordActualScore_sq_le_of_uniform_energy_tail
    B A W H target p (energyFloor := u ^ 2 / 6)
      (energyCeiling := energyCeiling) (sigma := sigma) (t := t)
      (lowerCharge := ENNReal.ofReal (logarithmicTailTolerance n D))
      (upperCharge := upperCharge)
      hn0 hcenter hB hA hW hH hwidth hfloor hT hsigmaSq ht hthreshold hsigma hlower hupper
  simpa only [r, B, W, L, u, energyCeiling, upperCharge] using hscore

/-- The calibrated factorial score tail uses the same selected quarter-rank
energy witness, with the factorial failure allocated by delta. -/
theorem exists_eventually_compactifiedChordActualScore_tail_scaledFactorial_quarterRank
    {R D : ℝ} (hR : 2 ≤ R) (hD : 0 ≤ D) (target : RealTrigPolynomial) :
    ∀ᶠ n : ℕ in atTop,
      ∃ M : ℕ,
        let r := logarithmicHiddenRank R n
        let B := fullEntryGaussianTrainableThreshold n r
          (logarithmicTailTolerance n (D + 5))
        let W := fullEntryGaussianOuterThreshold n r
          (logarithmicTailTolerance n (D + 5))
        let L := B + target.coefficientSum +
          frozenResidualNormLogarithmicRadius n (D + 3)
        let u := logarithmicTailTolerance n (D + 2) / (8 * (1 + L))
        M = r / 4 ∧ 2 * (M + 3) < r ∧
          ∀ (p : CompactifiedChordEndpoint)
            (delta A H amplitudeCap biasCap radius sigma t : ℝ),
            let energyCeiling :=
              amplitudeCap ^ 2 * (biasCap + target.coefficientSum + radius) ^ 2
            let upperCharge : ℝ≥0∞ :=
              ENNReal.ofReal (2 * Real.exp
                (-biasCap ^ 2 / (2 * (trainableVariance n : ℝ)))) +
              ENNReal.ofReal (∑ _k : Fin n,
                2 * Real.exp (-amplitudeCap ^ 2 / (2 * (1 / 3 : ℝ)))) +
              ENNReal.ofReal ((1 / 3 : ℝ) / radius ^ 2)
            0 < delta → delta ≤ 20 * (r : ℝ) →
            1 ≤ ((n : ℝ) + 1) * H →
            0 ≤ A → 0 ≤ H → 0 ≤ amplitudeCap → 0 ≤ biasCap → 0 < radius →
            0 < 5 * (outerWeightVariance r : ℝ) * energyCeiling →
            sigma ^ 2 ≤
              ((outerWeightVariance r : ℝ) * (u ^ 2 / 6)) ^ 5 * (1 / 32 : ℝ) /
                (5 * (outerWeightVariance r : ℝ) * energyCeiling) ^ 4 →
            0 ≤ t →
            0 ≤ t +
              initializationFullEntryScaledFactorialCauchyHiddenTaylorScoreComparisonEnvelope
              n r M A (factorialCauchyAllOrderCalibrationAmplitude r delta) W H
                (B + target.coefficientSum) 1 →
            0 < sigma →
            (initializationProbabilitySpace n r :
              Measure (InitializationCoordinate n r → ℝ))
              {z | ∑ i, (initialHiddenKickCompactifiedChordScore
                (nonAmplitudeEnvironmentTuple n r z) target.eval
                (initializationOutputAmplitudeVector n r z) (decodeInitialization z).1
                p.1.1 p.1.2 i) ^ 2 ≤ t ^ 2} ≤
              ENNReal.ofReal (logarithmicTailTolerance n D) + upperCharge +
                ENNReal.ofReal (fullEntryGaussianFailureBudget n r B A W H + delta) +
                (ENNReal.ofReal ((√(2 * Real.pi) * sigma)⁻¹) *
                  ENNReal.ofReal (2 * (Real.sqrt (5 : ℝ) *
                    (t +
                    initializationFullEntryScaledFactorialCauchyHiddenTaylorScoreComparisonEnvelope
                      n r M A (factorialCauchyAllOrderCalibrationAmplitude r delta) W H
                        (B + target.coefficientSum) 1)))) ^ 5 := by
  have htail :=
    exists_eventually_compactifiedChordConditionalCoefficientEnergy_continuum_tail_quarterRank
      hR hD target
  filter_upwards [htail, eventually_gt_atTop 0] with n htail hn
  obtain ⟨M, hquarter, hwidth, htail⟩ := htail
  let r := logarithmicHiddenRank R n
  let B := fullEntryGaussianTrainableThreshold n r
    (logarithmicTailTolerance n (D + 5))
  let W := fullEntryGaussianOuterThreshold n r
    (logarithmicTailTolerance n (D + 5))
  let L := B + target.coefficientSum +
    frozenResidualNormLogarithmicRadius n (D + 3)
  let u := logarithmicTailTolerance n (D + 2) / (8 * (1 + L))
  refine ⟨M, ?_⟩
  change M = r / 4 ∧ 2 * (M + 3) < r ∧ _
  refine ⟨?_, hwidth, ?_⟩
  · simpa only [r] using hquarter
  intro p delta A H amplitudeCap biasCap radius sigma t
  dsimp only
  intro hdelta hsmall hcenter hA hH hamplitudeCap hbiasCap hradius hT hsigmaSq ht
    hthreshold hsigma
  let energyCeiling :=
    amplitudeCap ^ 2 * (biasCap + target.coefficientSum + radius) ^ 2
  let upperCharge : ℝ≥0∞ :=
    ENNReal.ofReal (2 * Real.exp
      (-biasCap ^ 2 / (2 * (trainableVariance n : ℝ)))) +
    ENNReal.ofReal (∑ _k : Fin n,
      2 * Real.exp (-amplitudeCap ^ 2 / (2 * (1 / 3 : ℝ)))) +
    ENNReal.ofReal ((1 / 3 : ℝ) / radius ^ 2)
  have hn0 : n ≠ 0 := by omega
  have hr0 : r ≠ 0 := by omega
  have hB : 0 ≤ B := Real.sqrt_nonneg _
  have hW : 0 ≤ W := Real.sqrt_nonneg _
  have hfloor : 0 ≤ u ^ 2 / 6 := by positivity
  have hlower :
      (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
        {z | ∃ q : CompactifiedChordEndpoint,
          compactifiedChordConditionalCoefficientEnergy n r M target q.1.1 q.1.2
            (nonAmplitudeEnvironmentTuple n r z)
            (initializationStandardizedOutputAmplitudeEuclideanVector n r z) ≤
              u ^ 2 / 6} ≤
        ENNReal.ofReal (logarithmicTailTolerance n D) := by
    simpa only [r, B, L, u] using htail.le
  have hupper :
      (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
        {z | energyCeiling <
          initializationEnvironmentDependentFrozenCommonSectionCoefficientEnergy
            n r M target.eval
            (outerWeightMatrixEnvironmentCompactifiedChordSectionFamily
              n r 5 p.1.1 p.1.2)
            (outerWeightMatrixEnvironmentTuple n r z,
              (initializationOuterWeightMatrixEnvironmentHiddenTaylorProjectionPairFunctional
                n r M z).fst)} ≤ upperCharge := by
    simpa only [energyCeiling, upperCharge] using
      (measure_initializationCommonSectionEnergy_compactifiedChord_lt_le_frequencyUnit_outputBias
        (M := M) hn0 target p.1.1 p.1.2 hamplitudeCap hbiasCap hradius)
  have hscore := measure_compactifiedChordActualScore_sq_le_of_uniform_energy_tail_scaled
    B A W H target p (energyFloor := u ^ 2 / 6)
      (energyCeiling := energyCeiling) (sigma := sigma) (t := t)
      (lowerCharge := ENNReal.ofReal (logarithmicTailTolerance n D))
      (upperCharge := upperCharge)
      hn0 hr0 hdelta hsmall hcenter hB hA hW hH hwidth hfloor hT hsigmaSq ht
        hthreshold hsigma hlower hupper
  simpa only [r, B, W, L, u, energyCeiling, upperCharge] using hscore

/-- Width-sized amplitude and residual caps make every upper-energy failure
charge smaller than a selected inverse-logarithmic allocation. -/
theorem eventually_compactifiedChordActualScore_widthCaps_upperCharge_le
    {R D : ℝ} (hR : 2 ≤ R) (hD : 0 ≤ D) :
    ∀ᶠ n : ℕ in atTop,
      let r := logarithmicHiddenRank R n
      let qEntry := logarithmicTailTolerance n (D + 5)
      let qUpper := logarithmicTailTolerance n (D + 4)
      let B := fullEntryGaussianTrainableThreshold n r qEntry
      ENNReal.ofReal
          (2 * Real.exp (-B ^ 2 / (2 * (trainableVariance n : ℝ)))) +
        ENNReal.ofReal (∑ _k : Fin n,
          2 * Real.exp (-(n : ℝ) ^ 2 / (2 * (1 / 3 : ℝ)))) +
        ENNReal.ofReal ((1 / 3 : ℝ) / (n : ℝ) ^ 2) ≤
          ENNReal.ofReal qEntry + ENNReal.ofReal qUpper + ENNReal.ofReal qUpper := by
  have hRpos : 0 < R := by linarith
  have hrank : ∀ᶠ n : ℕ in atTop, 1 ≤ logarithmicHiddenRank R n :=
    (tendsto_logarithmicHiddenRank_atTop hRpos).eventually (eventually_ge_atTop 1)
  have hqOne := eventually_logarithmicTailTolerance_lt
    (show 0 < D + 5 by linarith) (by norm_num : (0 : ℝ) < 1)
  have hrateExp := eventually_natCast_pow_mul_exp_neg_mul_lt_logarithmicTailTolerance
    2 1 (D + 4) 1 (by norm_num) (by norm_num) (by linarith)
  have hrateInv := eventually_const_div_width_lt_logarithmicTailTolerance
    (1 / 3) (D + 4)
  filter_upwards [eventually_gt_atTop 1, hrank, hqOne, hrateExp, hrateInv]
    with n hn hrank hqOne hrateExp hrateInv
  dsimp only
  let r := logarithmicHiddenRank R n
  let qEntry := logarithmicTailTolerance n (D + 5)
  let qUpper := logarithmicTailTolerance n (D + 4)
  let B := fullEntryGaussianTrainableThreshold n r qEntry
  have hn0 : n ≠ 0 := by omega
  have hqPos : 0 < qEntry := logarithmicTailTolerance_pos hn (D + 5)
  have hcount : 1 ≤ (fullEntryGaussianCoordinateCount n r : ℝ) := by
    rw [Nat.one_le_cast]
    unfold fullEntryGaussianCoordinateCount
    omega
  have hbudget : qEntry ≤ 2 * (fullEntryGaussianCoordinateCount n r : ℝ) := by
    linarith
  have htrain : 2 * Real.exp (-B ^ 2 / (2 * (trainableVariance n : ℝ))) ≤
      qEntry := by
    have htail := fullEntryGaussian_trainableTail_eq_sharedBudget n r hn0 hqPos hbudget
    rw [htail]
    apply (div_le_iff₀ (by linarith : 0 < (fullEntryGaussianCoordinateCount n r : ℝ))).2
    nlinarith [mul_nonneg hqPos.le (sub_nonneg.mpr hcount)]
  have hnReal : 1 ≤ (n : ℝ) := by exact_mod_cast (Nat.le_of_lt hn)
  have hexpExponent : -(n : ℝ) ^ 2 / (2 * (1 / 3 : ℝ)) ≤ -(n : ℝ) := by
    norm_num
    nlinarith [mul_nonneg (sub_nonneg.mpr hnReal) (by linarith : 0 ≤ (n : ℝ))]
  have hsum : (∑ _k : Fin n,
      2 * Real.exp (-(n : ℝ) ^ 2 / (2 * (1 / 3 : ℝ)))) ≤ qUpper := by
    have hsumEq : (∑ _k : Fin n,
        2 * Real.exp (-(n : ℝ) ^ 2 / (2 * (1 / 3 : ℝ)))) =
        2 * (n : ℝ) * Real.exp (-(n : ℝ) ^ 2 / (2 * (1 / 3 : ℝ))) := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      ring
    rw [hsumEq]
    have hExp := Real.exp_le_exp.mpr hexpExponent
    have hexpEq : -(1 : ℝ) * (n : ℝ) = -(n : ℝ) := by ring
    rw [hexpEq] at hrateExp
    calc
      2 * (n : ℝ) * Real.exp (-(n : ℝ) ^ 2 / (2 * (1 / 3 : ℝ))) ≤
          2 * (n : ℝ) * Real.exp (-(n : ℝ)) := by
        exact mul_le_mul_of_nonneg_left hExp (by positivity)
      _ ≤ qUpper := by
        simpa only [qUpper, pow_one, mul_assoc] using hrateExp.le
  have hmarkov : (1 / 3 : ℝ) / (n : ℝ) ^ 2 ≤ qUpper := by
    have hdiv : (1 / 3 : ℝ) / (n : ℝ) ^ 2 ≤ (1 / 3 : ℝ) / (n : ℝ) := by
      apply (div_le_div_iff₀ (by positivity) (by positivity)).2
      nlinarith [mul_nonneg (sub_nonneg.mpr hnReal) (by linarith : 0 ≤ (n : ℝ))]
    exact hdiv.trans hrateInv.le
  exact add_le_add
    (add_le_add (ENNReal.ofReal_le_ofReal htrain) (ENNReal.ofReal_le_ofReal hsum))
    (ENNReal.ofReal_le_ofReal hmarkov)

#print axioms eventually_compactifiedChordActualScore_widthCaps_upperCharge_le

/-- At concrete width-sized caps, the calibrated score atlas has an explicit
inverse-logarithmic ledger at each compactified endpoint. -/
theorem eventually_compactifiedChordActualScore_scaledFactorial_widthCaps_probability_le
    {R D : ℝ} (hR : 2 ≤ R) (hD : 0 ≤ D) (target : RealTrigPolynomial) :
    ∀ᶠ n : ℕ in atTop,
      let r := logarithmicHiddenRank R n
      let qEnergy := logarithmicTailTolerance n D
      let qEntry := logarithmicTailTolerance n (D + 5)
      let qUpper := logarithmicTailTolerance n (D + 4)
      let qAtlas := logarithmicTailTolerance n (D + 4)
      let B := fullEntryGaussianTrainableThreshold n r qEntry
      let L := B + target.coefficientSum +
        frozenResidualNormLogarithmicRadius n (D + 3)
      let u := logarithmicTailTolerance n (D + 2) / (8 * (1 + L))
      let energyCeiling := (n : ℝ) ^ 2 * (B + target.coefficientSum + (n : ℝ)) ^ 2
      let sigma := compactifiedChordActualScorePolynomialSigma r u energyCeiling
      let t := initializationResidualFloorSharedQuantile sigma qAtlas /
        (2 * Real.sqrt (5 : ℝ))
      ∃ M : ℕ, M = r / 4 ∧ ∀ p : CompactifiedChordEndpoint,
        (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
          {z | ∑ i, (initialHiddenKickCompactifiedChordScore
            (nonAmplitudeEnvironmentTuple n r z) target.eval
            (initializationOutputAmplitudeVector n r z) (decodeInitialization z).1
            p.1.1 p.1.2 i) ^ 2 ≤ t ^ 2} ≤
        ENNReal.ofReal qEnergy +
          (ENNReal.ofReal qEntry + ENNReal.ofReal qUpper + ENNReal.ofReal qUpper) +
          ENNReal.ofReal (qEntry + qEntry / 8) + ENNReal.ofReal (qAtlas / 8) := by
  have hRpos : 0 < R := by linarith
  have htail := exists_eventually_compactifiedChordActualScore_tail_scaledFactorial_quarterRank
    hR hD target
  have hfit :=
    eventually_compactifiedChordActualScore_polynomialSigma_scaledFactorial_atlasCharge_le
      hR hD (show 0 < D + 4 by linarith) target
  have hupper := eventually_compactifiedChordActualScore_widthCaps_upperCharge_le hR hD
  have hentry := eventually_fullEntryGaussianFailureBudget_sharedQuantile_logarithmicRank_le
    hRpos (show 0 < D + 5 by linarith)
  have hadm := eventually_compactifiedChordActualScore_polynomialSigma_admissible
    (D := D) hR target
  have henergy := eventually_compactifiedChordActualScore_widthEnergyCeiling_le_pow_five
    (R := R) hD target
  have hquant := eventually_sharedGaussianQuantiles_adaptedGrid_admissible
    hRpos (show 0 < D + 5 by linarith)
  have hqAtlasOne := eventually_logarithmicTailTolerance_lt
    (show 0 < D + 4 by linarith) (by norm_num : (0 : ℝ) < 1)
  filter_upwards [eventually_gt_atTop 1, htail, hfit, hupper, hentry, hadm,
    henergy, hquant, hqAtlasOne]
    with n hnStrong htail hfit hupper hentry hadm henergy hquant hqAtlasOne
  dsimp only
  let r := logarithmicHiddenRank R n
  let qEnergy := logarithmicTailTolerance n D
  let qEntry := logarithmicTailTolerance n (D + 5)
  let qUpper := logarithmicTailTolerance n (D + 4)
  let qAtlas := logarithmicTailTolerance n (D + 4)
  let B := fullEntryGaussianTrainableThreshold n r qEntry
  let W := fullEntryGaussianOuterThreshold n r qEntry
  let L := B + target.coefficientSum + frozenResidualNormLogarithmicRadius n (D + 3)
  let u := logarithmicTailTolerance n (D + 2) / (8 * (1 + L))
  let energyCeiling := (n : ℝ) ^ 2 * (B + target.coefficientSum + (n : ℝ)) ^ 2
  let sigma := compactifiedChordActualScorePolynomialSigma r u energyCeiling
  let t := initializationResidualFloorSharedQuantile sigma qAtlas /
    (2 * Real.sqrt (5 : ℝ))
  obtain ⟨M, hM, _hwidth, hscore⟩ := htail
  have hM' : M = r / 4 := by simpa only [r] using hM
  subst M
  refine ⟨r / 4, rfl, ?_⟩
  intro p
  rcases hquant with ⟨hn, hr, hqEntry, hqEntryOne, hB, hW, hcenter⟩
  have hqAtlas : 0 < qAtlas := logarithmicTailTolerance_pos hnStrong (D + 4)
  have hdelta : 0 < qEntry / 8 := by positivity
  have hsmall : qEntry / 8 ≤ 20 * (r : ℝ) := by
    have hrReal : 1 ≤ (r : ℝ) := by exact_mod_cast hr
    linarith
  have henergy' : 0 < energyCeiling := by simpa only [energyCeiling] using henergy.1
  obtain ⟨hsigma, hsigmaSq, hT⟩ := hadm energyCeiling henergy'
  have ht : 0 < t := by simpa only [t] using hfit.1
  have hfactorial : 0 ≤ factorialCauchyAllOrderCalibrationAmplitude r (qEntry / 8) :=
    Real.sqrt_nonneg _
  have herror : 0 ≤
      initializationFullEntryScaledFactorialCauchyHiddenTaylorScoreComparisonEnvelope
        n r (r / 4) B
          (factorialCauchyAllOrderCalibrationAmplitude r (qEntry / 8)) W B
            (B + target.coefficientSum) 1 :=
    initializationFullEntryScaledFactorialScoreEnvelope_nonneg n r (r / 4)
      hB hfactorial hW hB (add_nonneg hB target.coefficientSum_nonneg) (by norm_num)
  have hthreshold : 0 ≤ t +
      initializationFullEntryScaledFactorialCauchyHiddenTaylorScoreComparisonEnvelope
        n r (r / 4) B
          (factorialCauchyAllOrderCalibrationAmplitude r (qEntry / 8)) W B
            (B + target.coefficientSum) 1 := by linarith
  have hscore' := hscore p (qEntry / 8) B B (n : ℝ) B (n : ℝ) sigma t
    hdelta hsmall hcenter hB hB (Nat.cast_nonneg n) hB (by exact_mod_cast hn)
      hT hsigmaSq ht.le hthreshold hsigma
  have hupper' :
      ENNReal.ofReal (2 * Real.exp (-B ^ 2 / (2 * (trainableVariance n : ℝ)))) +
        ENNReal.ofReal (∑ _k : Fin n,
          2 * Real.exp (-(n : ℝ) ^ 2 / (2 * (1 / 3 : ℝ)))) +
        ENNReal.ofReal ((1 / 3 : ℝ) / (n : ℝ) ^ 2) ≤
      ENNReal.ofReal qEntry + ENNReal.ofReal qUpper + ENNReal.ofReal qUpper := by
    simpa only [r, qEntry, qUpper, B] using hupper
  have hentry' : fullEntryGaussianFailureBudget n r B B W B ≤ qEntry := by
    simpa only [r, qEntry, B, W] using hentry
  have hatlas :
      (ENNReal.ofReal ((√(2 * Real.pi) * sigma)⁻¹) *
        ENNReal.ofReal (2 * (Real.sqrt (5 : ℝ) *
          (t + initializationFullEntryScaledFactorialCauchyHiddenTaylorScoreComparisonEnvelope
            n r (r / 4) B
              (factorialCauchyAllOrderCalibrationAmplitude r (qEntry / 8)) W B
                (B + target.coefficientSum) 1)))) ^ 5 ≤
          ENNReal.ofReal (qAtlas / 8) :=
    compactifiedChordActualScore_atlasCharge_le_q_div_eight
      hsigma hqAtlas hqAtlasOne.le hfit.2.1
  have hgaussian : ENNReal.ofReal
      (fullEntryGaussianFailureBudget n r B B W B + qEntry / 8) ≤
        ENNReal.ofReal (qEntry + qEntry / 8) :=
    ENNReal.ofReal_le_ofReal (by
      simpa only [add_comm] using add_le_add_right hentry' (qEntry / 8))
  calc
    (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
        {z | ∑ i, (initialHiddenKickCompactifiedChordScore
          (nonAmplitudeEnvironmentTuple n r z) target.eval
          (initializationOutputAmplitudeVector n r z) (decodeInitialization z).1
          p.1.1 p.1.2 i) ^ 2 ≤ t ^ 2} ≤
      ENNReal.ofReal qEnergy +
        (ENNReal.ofReal (2 * Real.exp (-B ^ 2 / (2 * (trainableVariance n : ℝ)))) +
          ENNReal.ofReal (∑ _k : Fin n,
            2 * Real.exp (-(n : ℝ) ^ 2 / (2 * (1 / 3 : ℝ)))) +
          ENNReal.ofReal ((1 / 3 : ℝ) / (n : ℝ) ^ 2)) +
        ENNReal.ofReal (fullEntryGaussianFailureBudget n r B B W B + qEntry / 8) +
        (ENNReal.ofReal ((√(2 * Real.pi) * sigma)⁻¹) *
          ENNReal.ofReal (2 * (Real.sqrt (5 : ℝ) *
            (t + initializationFullEntryScaledFactorialCauchyHiddenTaylorScoreComparisonEnvelope
              n r (r / 4) B
                (factorialCauchyAllOrderCalibrationAmplitude r (qEntry / 8)) W B
                  (B + target.coefficientSum) 1)))) ^ 5 := by
      simpa only [r, qEnergy, qEntry, B, W, L, u, energyCeiling, sigma, t] using hscore'
    _ ≤ ENNReal.ofReal qEnergy +
        (ENNReal.ofReal qEntry + ENNReal.ofReal qUpper + ENNReal.ofReal qUpper) +
        ENNReal.ofReal (qEntry + qEntry / 8) + ENNReal.ofReal (qAtlas / 8) := by
      gcongr

#print axioms eventually_compactifiedChordActualScore_scaledFactorial_widthCaps_probability_le

/-- The complete calibrated scalar ledger yields the requested inverse-log
small-score tail at every fixed compactified endpoint. -/
theorem eventually_compactifiedChordActualScore_scaledFactorial_fixedEndpoint_tail
    {R D : ℝ} (hR : 2 ≤ R) (hD : 0 ≤ D) (target : RealTrigPolynomial) :
    ∀ᶠ n : ℕ in atTop,
      let Dscore := D + 1
      let r := logarithmicHiddenRank R n
      let qEntry := logarithmicTailTolerance n (Dscore + 5)
      let qAtlas := logarithmicTailTolerance n (Dscore + 4)
      let B := fullEntryGaussianTrainableThreshold n r qEntry
      let L := B + target.coefficientSum +
        frozenResidualNormLogarithmicRadius n (Dscore + 3)
      let u := logarithmicTailTolerance n (Dscore + 2) / (8 * (1 + L))
      let energyCeiling := (n : ℝ) ^ 2 * (B + target.coefficientSum + (n : ℝ)) ^ 2
      let sigma := compactifiedChordActualScorePolynomialSigma r u energyCeiling
      let t := initializationResidualFloorSharedQuantile sigma qAtlas /
        (2 * Real.sqrt (5 : ℝ))
      ∃ M : ℕ, M = r / 4 ∧ ∀ p : CompactifiedChordEndpoint,
        (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
          {z | ∑ i, (initialHiddenKickCompactifiedChordScore
            (nonAmplitudeEnvironmentTuple n r z) target.eval
            (initializationOutputAmplitudeVector n r z) (decodeInitialization z).1
            p.1.1 p.1.2 i) ^ 2 ≤ t ^ 2} ≤
          ENNReal.ofReal (logarithmicTailTolerance n D) := by
  have hprob := eventually_compactifiedChordActualScore_scaledFactorial_widthCaps_probability_le
    hR (show 0 ≤ D + 1 by linarith) target
  have hlogAtTop : Tendsto (fun n : ℕ ↦ Real.log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hlog : ∀ᶠ n : ℕ in atTop, 1 ≤ Real.log (n : ℝ) :=
    hlogAtTop.eventually (eventually_ge_atTop 1)
  have hscale := eventually_const_mul_logarithmicTailTolerance_succ_lt
    6 D (by norm_num)
  filter_upwards [eventually_gt_atTop 1, hprob, hlog, hscale]
    with n hn hprob hlog hscale
  dsimp only
  let Dscore := D + 1
  let r := logarithmicHiddenRank R n
  let q0 := logarithmicTailTolerance n Dscore
  let qEntry := logarithmicTailTolerance n (Dscore + 5)
  let qUpper := logarithmicTailTolerance n (Dscore + 4)
  let qAtlas := logarithmicTailTolerance n (Dscore + 4)
  let B := fullEntryGaussianTrainableThreshold n r qEntry
  let L := B + target.coefficientSum +
    frozenResidualNormLogarithmicRadius n (Dscore + 3)
  let u := logarithmicTailTolerance n (Dscore + 2) / (8 * (1 + L))
  let energyCeiling := (n : ℝ) ^ 2 * (B + target.coefficientSum + (n : ℝ)) ^ 2
  let sigma := compactifiedChordActualScorePolynomialSigma r u energyCeiling
  let t := initializationResidualFloorSharedQuantile sigma qAtlas /
    (2 * Real.sqrt (5 : ℝ))
  obtain ⟨M, hM, hprob⟩ := hprob
  refine ⟨M, ?_, ?_⟩
  · simpa only [Dscore, r] using hM
  intro p
  have hq0 : 0 ≤ q0 := (logarithmicTailTolerance_pos hn Dscore).le
  have hqEntry : 0 ≤ qEntry :=
    (logarithmicTailTolerance_pos hn (Dscore + 5)).le
  have hqUpper : 0 ≤ qUpper :=
    (logarithmicTailTolerance_pos hn (Dscore + 4)).le
  have hqEntryLe : qEntry ≤ q0 :=
    logarithmicTailTolerance_antitone_of_log_ge_one hlog (by linarith)
  have hqUpperLe : qUpper ≤ q0 :=
    logarithmicTailTolerance_antitone_of_log_ge_one hlog (by linarith)
  have hqAtlasLe : qAtlas ≤ q0 := hqUpperLe
  have hchargeReal :
      q0 + (qEntry + qUpper + qUpper) + (qEntry + qEntry / 8) + qAtlas / 8 ≤
        6 * q0 := by
    nlinarith
  have hchargeEq :
      ENNReal.ofReal q0 +
          (ENNReal.ofReal qEntry + ENNReal.ofReal qUpper + ENNReal.ofReal qUpper) +
          ENNReal.ofReal (qEntry + qEntry / 8) + ENNReal.ofReal (qAtlas / 8) =
        ENNReal.ofReal
          (q0 + (qEntry + qUpper + qUpper) + (qEntry + qEntry / 8) + qAtlas / 8) := by
    rw [← ENNReal.ofReal_add hqEntry hqUpper,
      ← ENNReal.ofReal_add (add_nonneg hqEntry hqUpper) hqUpper,
      ← ENNReal.ofReal_add hq0 (by positivity),
      ← ENNReal.ofReal_add (by positivity : 0 ≤ q0 + (qEntry + qUpper + qUpper))
        (by positivity : 0 ≤ qEntry + qEntry / 8),
      ← ENNReal.ofReal_add (by positivity :
        0 ≤ q0 + (qEntry + qUpper + qUpper) + (qEntry + qEntry / 8))
        (by positivity : 0 ≤ qAtlas / 8)]
  have hscale' : 6 * q0 < logarithmicTailTolerance n D := by
    simpa only [q0, Dscore] using hscale
  calc
    (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
        {z | ∑ i, (initialHiddenKickCompactifiedChordScore
          (nonAmplitudeEnvironmentTuple n r z) target.eval
          (initializationOutputAmplitudeVector n r z) (decodeInitialization z).1
          p.1.1 p.1.2 i) ^ 2 ≤ t ^ 2} ≤
      ENNReal.ofReal q0 +
        (ENNReal.ofReal qEntry + ENNReal.ofReal qUpper + ENNReal.ofReal qUpper) +
        ENNReal.ofReal (qEntry + qEntry / 8) + ENNReal.ofReal (qAtlas / 8) := by
      simpa only [Dscore, r, q0, qEntry, qUpper, qAtlas, B, L, u,
        energyCeiling, sigma, t] using hprob p
    _ = ENNReal.ofReal
        (q0 + (qEntry + qUpper + qUpper) + (qEntry + qEntry / 8) + qAtlas / 8) :=
      hchargeEq
    _ ≤ ENNReal.ofReal (logarithmicTailTolerance n D) :=
      ENNReal.ofReal_le_ofReal (hchargeReal.trans hscale'.le)

#print axioms eventually_compactifiedChordActualScore_scaledFactorial_fixedEndpoint_tail

/-- The literal compactified score tail with the original width-only
degree interface. -/
theorem exists_eventually_compactifiedChordActualScore_tail_with_width
    {R D : ℝ} (hR : 2 ≤ R) (hD : 0 ≤ D) (target : RealTrigPolynomial) :
    ∀ᶠ n : ℕ in atTop,
      ∃ M : ℕ,
        let r := logarithmicHiddenRank R n
        let B := fullEntryGaussianTrainableThreshold n r
          (logarithmicTailTolerance n (D + 5))
        let W := fullEntryGaussianOuterThreshold n r
          (logarithmicTailTolerance n (D + 5))
        let L := B + target.coefficientSum +
          frozenResidualNormLogarithmicRadius n (D + 3)
        let u := logarithmicTailTolerance n (D + 2) / (8 * (1 + L))
        2 * (M + 3) < r ∧
          ∀ (p : CompactifiedChordEndpoint)
            (A H amplitudeCap biasCap radius sigma t : ℝ),
            let energyCeiling :=
              amplitudeCap ^ 2 * (biasCap + target.coefficientSum + radius) ^ 2
            let upperCharge : ℝ≥0∞ :=
              ENNReal.ofReal (2 * Real.exp
                (-biasCap ^ 2 / (2 * (trainableVariance n : ℝ)))) +
              ENNReal.ofReal (∑ _k : Fin n,
                2 * Real.exp (-amplitudeCap ^ 2 / (2 * (1 / 3 : ℝ)))) +
              ENNReal.ofReal ((1 / 3 : ℝ) / radius ^ 2)
            1 ≤ ((n : ℝ) + 1) * H →
            0 ≤ A → 0 ≤ H → 0 ≤ amplitudeCap → 0 ≤ biasCap → 0 < radius →
            0 < 5 * (outerWeightVariance r : ℝ) * energyCeiling →
            sigma ^ 2 ≤
              ((outerWeightVariance r : ℝ) * (u ^ 2 / 6)) ^ 5 * (1 / 32 : ℝ) /
                (5 * (outerWeightVariance r : ℝ) * energyCeiling) ^ 4 →
            0 ≤ t →
            0 ≤ t + initializationFullEntryHiddenTaylorScoreComparisonEnvelope
              n r M A W H (B + target.coefficientSum) 1 →
            0 < sigma →
            (initializationProbabilitySpace n r :
              Measure (InitializationCoordinate n r → ℝ))
              {z | ∑ i, (initialHiddenKickCompactifiedChordScore
                (nonAmplitudeEnvironmentTuple n r z) target.eval
                (initializationOutputAmplitudeVector n r z) (decodeInitialization z).1
                p.1.1 p.1.2 i) ^ 2 ≤ t ^ 2} ≤
              ENNReal.ofReal (logarithmicTailTolerance n D) + upperCharge +
                ENNReal.ofReal (fullEntryGaussianFailureBudget n r B A W H +
                  (∑' q : Fin r × {m : ℕ // 0 < m},
                    factorialCauchyThresholdTail q.2).toReal) +
                (ENNReal.ofReal ((√(2 * Real.pi) * sigma)⁻¹) *
                  ENNReal.ofReal (2 * (Real.sqrt (5 : ℝ) *
                    (t + initializationFullEntryHiddenTaylorScoreComparisonEnvelope
                      n r M A W H (B + target.coefficientSum) 1)))) ^ 5 := by
  have htail := exists_eventually_compactifiedChordActualScore_tail_quarterRank
    hR hD target
  filter_upwards [htail] with n hn
  obtain ⟨M, _hquarter, hwidth, hscore⟩ := hn
  exact ⟨M, hwidth, hscore⟩

#print axioms compactifiedChordActualScore_atlasSigma_calibration
#print axioms compactifiedChordActualScorePolynomialSigma_calibration
#print axioms compactifiedChordActualScorePolynomialSigma_sharedQuantile_eq
#print axioms compactifiedChordActualScore_polynomialSigma_taylorFit_of_rate
#print axioms compactifiedChordActualScore_polynomialSigma_taylorFit_of_rate_extraWidth
#print axioms eventually_compactifiedChordActualScore_energyFloorParameter_lower
#print axioms logarithmicTailTolerance_mul_pow
#print axioms eventually_compactifiedChordActualScore_widthEnergyCeiling_le_pow_five
#print axioms eventually_compactifiedChordActualScore_polynomialSigma_admissible
#print axioms eventually_compactifiedChordActualScore_atlasSigma_admissible
#print axioms compactifiedChordActualScore_atlasCharge_toReal_le_q_div_eight
#print axioms initializationFullEntryHiddenTaylorPhaseTail_le_rankExp
#print axioms initializationFullEntryHiddenTaylorPhaseTail_le_polyRankExp
#print axioms initializationFullEntryHiddenTaylorScoreComparisonEnvelope_le_phaseTail
#print axioms initializationFullEntryHiddenTaylorScoreComparisonEnvelope_le_rankExp
#print axioms initializationFullEntryHiddenTaylorScoreComparisonEnvelope_le_polyRankExp
#print axioms eventually_fullEntryHiddenTaylorScoreComparisonEnvelope_quarterRank_le_polyRankExp
#print axioms eventually_fullEntryHiddenTaylorScoreComparisonEnvelope_quarterRank_lt_tolerance
#print axioms eventually_compactifiedChordActualScore_quarterRank_taylorFits_polynomialSigma
#print axioms eventually_compactifiedChordActualScore_quarterRank_scaledFactorial_taylorFits_polynomialSigma
#print axioms eventually_compactifiedChordActualScore_polynomialSigma_atlasCharge_le
#print axioms eventually_compactifiedChordActualScore_polynomialSigma_scaledFactorial_atlasCharge_le
#print axioms measure_compactifiedChordActualScore_sq_le_of_uniform_energy_tail
#print axioms exists_eventually_compactifiedChordActualScore_tail_quarterRank
#print axioms exists_eventually_compactifiedChordActualScore_tail_scaledFactorial_quarterRank
#print axioms exists_eventually_compactifiedChordActualScore_tail_with_width

end

end MMNNTrain
