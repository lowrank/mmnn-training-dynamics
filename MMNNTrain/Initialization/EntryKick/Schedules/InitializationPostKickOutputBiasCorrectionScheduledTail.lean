import MMNNTrain.Initialization.EntryKick.Reference.InitializationPostKickStrictReferenceLedgerFullEntryBounds
import MMNNTrain.Dynamics.Schedules.LogarithmicHiddenRank
import MMNNTrain.Dynamics.Schedules.LogarithmicHiddenRankTailRate
import MMNNTrain.Initialization.EntryEvent.InitializationFullEntryGaussianBudgetCalibration
import MMNNTrain.Initialization.EntryEvent.InitializationFullEntryTailRate
import MMNNTrain.Initialization.EntryKick.Output.InitializationPostKickFirstUpdateCorrectionScale
import MMNNTrain.Initialization.EntryKick.Output.InitializationPostKickInitialResidualCapTail
import MMNNTrain.Model.Calculus.PopulationLossDirectionalRegularity
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Exact post-kick output-bias correction at logarithmic rank

The bias correction has one factor of the first-kick step size, not the
extra factor of width occurring in the crude combined correction budget.
-/

namespace MMNNTrain

open Filter MeasureTheory Topology

noncomputable section

/-- The exact first-kick bias correction is bounded by the step size times
the initial residual's actual normalized `L²` norm.  This sharp form avoids
the full-entry pointwise envelope `B + n*A + coefficientSum`; it is the bias
estimate aligned with the entry-package Step 2 ledger. -/
theorem norm_initializationPostFirstKickOutputBiasCorrection_le_residualL2
    {n r : ℕ} (target : RealTrigPolynomial) (eta : ℝ)
    (z : InitializationCoordinate n r → ℝ) :
    ‖initializationPostFirstKickOutputBiasCorrection target eta z‖ ≤
      |eta| * ‖residualL2 (decodeInitialization z).1 (decodeInitialization z).2
        target.continuous_eval‖ := by
  let fixed := (decodeInitialization z).1
  let initial := (decodeInitialization z).2
  have hIntegral :
      |∫ y, residual fixed initial target.eval y ∂normalizedIntervalMeasure| ≤
        ‖residualL2 fixed initial target.continuous_eval‖ := by
    have hAbs :
        |∫ y, residual fixed initial target.eval y ∂normalizedIntervalMeasure| ≤
          ∫ y, |residual fixed initial target.eval y| ∂normalizedIntervalMeasure :=
      abs_integral_le_integral_abs
    have hL1 := integral_abs_residual_le_sqrt_two_mul_populationLoss
      fixed initial target.continuous_eval
    have hnormSq : ‖residualL2 fixed initial target.continuous_eval‖ ^ 2 =
        2 * populationLoss fixed initial target.eval := by
      rw [← real_inner_self_eq_norm_sq,
        residualL2_inner_self_eq_two_populationLoss fixed initial target.continuous_eval]
    have hroot : Real.sqrt (2 * populationLoss fixed initial target.eval) =
        ‖residualL2 fixed initial target.continuous_eval‖ := by
      rw [← hnormSq, Real.sqrt_sq_eq_abs, abs_of_nonneg (norm_nonneg _)]
    calc
      |∫ y, residual fixed initial target.eval y ∂normalizedIntervalMeasure| ≤
          ∫ y, |residual fixed initial target.eval y| ∂normalizedIntervalMeasure := hAbs
      _ ≤ Real.sqrt (2 * populationLoss fixed initial target.eval) := hL1
      _ = ‖residualL2 fixed initial target.continuous_eval‖ := hroot
  unfold initializationPostFirstKickOutputBiasCorrection
  rw [norm_smul, Real.norm_eq_abs, abs_mul]
  calc
    |eta| * |∫ y, residual fixed initial target.eval y ∂normalizedIntervalMeasure| *
        ‖RealTrigPolynomial.oneL2‖ ≤
      |eta| * ‖residualL2 fixed initial target.continuous_eval‖ *
        ‖RealTrigPolynomial.oneL2‖ := by
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hIntegral (abs_nonneg _)) (norm_nonneg _)
    _ ≤ |eta| * ‖residualL2 fixed initial target.continuous_eval‖ * 1 :=
      mul_le_mul_of_nonneg_left RealTrigPolynomial.norm_oneL2_le_one
        (mul_nonneg (abs_nonneg _) (norm_nonneg _))
    _ = |eta| * ‖residualL2 fixed initial target.continuous_eval‖ := by ring

/-- The paper's logarithmic-rank/polylog kick turns any `O(log n)` initial
residual cap into the required `n⁻¹ᐟ³` bias-correction scale. The residual cap
is an independent event input; `InitializationPostKickInitialResidualCapTail`
provides it with a Gaussian tail at an `O(log log n)` threshold. -/
theorem eventually_outputBiasCorrection_le_n_inv_third_of_residualLogCap
    {R lambda : ℝ} (hR : 0 ≤ R) (hlambda : 0 ≤ lambda)
    (target : RealTrigPolynomial) :
    ∀ᶠ n : ℕ in atTop,
      let r := logarithmicHiddenRank R n
      let ell := Real.log (n : ℝ)
      let expansion := ell ^ lambda
      ∀ z : InitializationCoordinate n r → ℝ,
        ‖residualL2 (decodeInitialization z).1 (decodeInitialization z).2
          target.continuous_eval‖ ≤ 3 * ell →
        ‖initializationPostFirstKickOutputBiasCorrection target
          (etaKick n r expansion) z‖ ≤ (n : ℝ) ^ (-(1 : ℝ) / 3) := by
  have hscale := eventually_firstUpdateCorrection_sum_le_n_inv_third_of_logarithmicSchedule
    (R := R) (lambda := lambda) (d := 1) (C := 3)
      hR hlambda (by norm_num) (by norm_num)
  have hlog : Tendsto (fun n : ℕ ↦ Real.log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [hscale, hlog.eventually (eventually_ge_atTop 1),
    eventually_ge_atTop (1 : ℕ)] with n hscale hlogone hn
  dsimp only
  let r := logarithmicHiddenRank R n
  let ell := Real.log (n : ℝ)
  let expansion := ell ^ lambda
  have hnreal : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hell : 0 < ell := by dsimp [ell]; linarith
  have hexpansion : 0 ≤ expansion := by
    dsimp [expansion]
    exact Real.rpow_nonneg hell.le _
  have hrate : |etaKick n r expansion| =
      Real.sqrt (r : ℝ) * ell ^ lambda / (n : ℝ) := by
    unfold etaKick
    rw [abs_div, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _),
      abs_of_nonneg hexpansion, abs_of_pos hnreal]
  have hcapScale :
      3 * ell * (Real.sqrt (r : ℝ) * ell ^ lambda / (n : ℝ)) ≤
        (n : ℝ) ^ (-(1 : ℝ) / 3) := by
    have hpositive : 0 ≤ 3 * ell := by positivity
    have hfirst :
        Real.sqrt (r : ℝ) * ell ^ lambda / (n : ℝ) ≤
          Real.sqrt (r : ℝ) * ell ^ lambda / (n : ℝ) +
            3 * Real.sqrt (r : ℝ) * ell ^ lambda /
              (n : ℝ) ^ ((2 : ℝ) / 5) :=
      le_add_of_nonneg_right (by positivity)
    have hscaled := mul_le_mul_of_nonneg_left hfirst hpositive
    have hscale' : 3 * ell *
        (Real.sqrt (r : ℝ) * ell ^ lambda / (n : ℝ) +
          3 * Real.sqrt (r : ℝ) * ell ^ lambda /
            (n : ℝ) ^ ((2 : ℝ) / 5)) ≤
        (n : ℝ) ^ (-(1 : ℝ) / 3) := by
      simpa only [r, ell, Real.rpow_one] using hscale
    exact hscaled.trans hscale'
  intro z hz
  calc
    ‖initializationPostFirstKickOutputBiasCorrection target
        (etaKick n r expansion) z‖ ≤
      |etaKick n r expansion| *
        ‖residualL2 (decodeInitialization z).1 (decodeInitialization z).2
          target.continuous_eval‖ :=
        norm_initializationPostFirstKickOutputBiasCorrection_le_residualL2 target
          (etaKick n r expansion) z
    _ ≤ |etaKick n r expansion| * (3 * ell) :=
      mul_le_mul_of_nonneg_left hz (abs_nonneg _)
    _ ≤ (n : ℝ) ^ (-(1 : ℝ) / 3) := by
      rw [hrate]
      nlinarith [hcapScale]

/-- The existing exact initial-residual Gaussian tail instantiated at the
same `O(log log n)` threshold used by the scheduled bias-correction bound. -/
theorem measure_initializationExactResidualL2CapEvent_compl_le_logLogThreshold
    {n r : ℕ} (hn : 1 < n) (target : RealTrigPolynomial)
    (B A W H D : ℝ) (hB : 0 ≤ B) (hA : 0 ≤ A) (hW : 0 ≤ W) (hH : 0 ≤ H)
    (hD : 0 ≤ D) (hlog : 1 ≤ Real.log (n : ℝ)) :
    (initializationProbabilitySpace n r :
      Measure (InitializationCoordinate n r → ℝ))
        (initializationExactResidualL2CapEvent n r target
          (B + ‖target.evalL2‖ +
            Real.sqrt (2 * (D + 3) * Real.log (Real.log (n : ℝ)) + 2)))ᶜ ≤
      ENNReal.ofReal (fullEntryGaussianFailureBudget n r B A W H) +
        ENNReal.ofReal (Real.exp
          (-((2 * (D + 3) * Real.log (Real.log (n : ℝ)) + 2) / 2) + 1 / 3)) := by
  have hthreshold : 0 ≤ 2 * (D + 3) * Real.log (Real.log (n : ℝ)) + 2 := by
    have hloglog : 0 ≤ Real.log (Real.log (n : ℝ)) := Real.log_nonneg hlog
    positivity
  exact measure_initializationExactResidualL2CapEvent_compl_le_gaussian
    n r target (by omega) B A W H
      (2 * (D + 3) * Real.log (Real.log (n : ℝ)) + 2)
      hB hA hW hH hthreshold

private theorem eventually_logarithmicHiddenRank_le_two_log_pow_for_bias
    {R : ℝ} (hR : 0 ≤ R) :
    ∀ᶠ n : ℕ in atTop,
      (logarithmicHiddenRank R n : ℝ) ≤ 2 * (Real.log (n : ℝ)) ^ R := by
  have hlog : Tendsto (fun n : ℕ ↦ Real.log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [hlog.eventually (eventually_ge_atTop 1)] with n hn
  have hpow : 1 ≤ (Real.log (n : ℝ)) ^ R := Real.one_le_rpow hn hR
  have hceil : (logarithmicHiddenRank R n : ℝ) <
      (Real.log (n : ℝ)) ^ R + 1 := by
    unfold logarithmicHiddenRank
    exact Nat.ceil_lt_add_one (Real.rpow_nonneg (by linarith) _)
  linarith

/-- The exact output-bias correction is small whenever the scalar step-size
budget is small. This uses the sharp bias term, with no artificial `n + 1`. -/
theorem fullEntryEvent_norm_outputBiasCorrection_le_one_sixteenth_of_scale
    (target : RealTrigPolynomial) {n r : ℕ} (hn : n ≠ 0)
    (B A W H expansion : ℝ) (hB : 0 ≤ B) (hA : 0 ≤ A)
    (hscale : Real.sqrt (r : ℝ) * |expansion| / (n : ℝ) *
      (B + (n : ℝ) * A + target.coefficientSum) ≤ 1 / 16)
    (z : InitializationCoordinate n r → ℝ)
    (hz : z ∈ fullEntryEvent n r B A W H) :
    ‖initializationPostFirstKickOutputBiasCorrection target (etaKick n r expansion) z‖ ≤
      1 / 16 := by
  have hnpos : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
  have habsEta : |etaKick n r expansion| =
      Real.sqrt (r : ℝ) * |expansion| / (n : ℝ) := by
    unfold etaKick
    rw [abs_div, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _), abs_of_pos hnpos]
  exact (fullEntryEvent_norm_initializationPostFirstKickOutputBiasCorrection_le
    B A W H hB hA z hz target (etaKick n r expansion)).trans (by
      rw [habsEta]
      exact hscale)

/-- The shared Gaussian trainable quantile is eventually far smaller than a
quarter power of width. This deliberately coarse envelope keeps the kick
calibration independent of logarithmic constants. -/
theorem eventually_fullEntryGaussianTrainableThreshold_le_four_div_quarter
    {R D : ℝ} (hD : 0 ≤ D) :
    ∀ᶠ n : ℕ in atTop,
      fullEntryGaussianTrainableThreshold n (logarithmicHiddenRank R n)
        (logarithmicTailTolerance n D) ≤ 4 / (n : ℝ) ^ (1 / 4 : ℝ) := by
  have hlogPow := ((isLittleO_log_rpow_rpow_atTop D
    (by norm_num : (0 : ℝ) < 1)).comp_tendsto tendsto_natCast_atTop_atTop).eventuallyLE
  have hlogSqrt := ((isLittleO_log_rpow_atTop
    (by norm_num : (0 : ℝ) < 1 / 2)).comp_tendsto tendsto_natCast_atTop_atTop).eventuallyLE
  have hrank := eventually_logarithmicHiddenRank_cast_le_two_mul (R := R)
  have hlog : Tendsto (fun n : ℕ ↦ Real.log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [hlogPow, hlogSqrt, hrank,
    hlog.eventually (eventually_ge_atTop 1), eventually_ge_atTop (400 : ℕ)] with
      n hlogPow hlogSqrt hrank hlogone hn
  let ell := Real.log (n : ℝ)
  let r := logarithmicHiddenRank R n
  let q := logarithmicTailTolerance n D
  let count := fullEntryGaussianCoordinateCount n r
  have hnpos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hnlarge : (400 : ℝ) ≤ n := by exact_mod_cast hn
  have hell : 0 < ell := by dsimp [ell]; linarith
  have hpow : 0 < (n : ℝ) ^ (1 / 4 : ℝ) := Real.rpow_pos_of_pos hnpos _
  have hlogPow' : ell ^ D ≤ (n : ℝ) := by
    have hleft : 0 ≤ ell ^ D := Real.rpow_nonneg hell.le _
    simpa only [ell, Real.norm_eq_abs, abs_of_nonneg hleft,
      abs_of_pos hnpos, Real.rpow_one, Function.comp_apply] using hlogPow
  have hlogSqrt' : ell ≤ Real.sqrt (n : ℝ) := by
    simpa only [ell, Real.norm_eq_abs, abs_of_pos hell,
      abs_of_pos (Real.rpow_pos_of_pos hnpos (1 / 2 : ℝ)),
      Real.sqrt_eq_rpow, Function.comp_apply] using hlogSqrt
  have hsqrtLarge : (20 : ℝ) ≤ Real.sqrt (n : ℝ) := by
    nlinarith [Real.sq_sqrt hnpos.le, Real.sqrt_nonneg (n : ℝ)]
  have hcount : (count : ℝ) ≤ 10 * (n : ℝ) ^ 2 := by
    dsimp [count, fullEntryGaussianCoordinateCount, r]
    push_cast
    have hnr : (logarithmicHiddenRank R n : ℝ) ≤ 2 * n := hrank
    nlinarith [mul_nonneg (sub_nonneg.mpr hnr) hnpos.le]
  have hcountPos : (0 : ℝ) < count := by
    dsimp [count, fullEntryGaussianCoordinateCount]
    positivity
  have hq : 0 < q := logarithmicTailTolerance_pos (by omega : 1 < n) D
  have hqOne : q ≤ 1 := by
    dsimp [q, logarithmicTailTolerance]
    exact Real.rpow_le_one_of_one_le_of_nonpos hlogone (by linarith)
  have hqLower : 1 / (n : ℝ) ≤ q := by
    change 1 / (n : ℝ) ≤ ell ^ (-D)
    rw [Real.rpow_neg hell.le]
    simpa only [one_div] using
      (one_div_le_one_div_of_le (Real.rpow_pos_of_pos hell D) hlogPow')
  have hratio : 2 * (count : ℝ) / q ≤ 20 * (n : ℝ) ^ 3 := by
    apply (div_le_iff₀ hq).2
    have hqMul : (1 : ℝ) ≤ q * (n : ℝ) := by
      exact (div_le_iff₀ hnpos).mp hqLower
    nlinarith [mul_nonneg (sub_nonneg.mpr hcount) (by positivity : 0 ≤ (n : ℝ))]
  have hratioOne : (1 : ℝ) ≤ 2 * (count : ℝ) / q := by
    apply (le_div_iff₀ hq).2
    have hcountOne : (1 : ℝ) ≤ count := by
      dsimp [count, fullEntryGaussianCoordinateCount]
      exact_mod_cast (by omega : 1 ≤ 2 + n + n * r + r + r * n)
    nlinarith
  have hlogRatio : Real.log (2 * (count : ℝ) / q) ≤
      23 * Real.sqrt (n : ℝ) := by
    have hmain := Real.log_le_log (by positivity : 0 < 2 * (count : ℝ) / q) hratio
    have hlogPoly : Real.log (20 * (n : ℝ) ^ 3) =
        Real.log 20 + 3 * ell := by
      dsimp [ell]
      rw [Real.log_mul (by norm_num : (20 : ℝ) ≠ 0) (pow_ne_zero 3 hnpos.ne'),
        Real.log_pow]
      ring
    rw [hlogPoly] at hmain
    have hlog20 : Real.log (20 : ℝ) ≤ 20 := Real.log_le_self (by norm_num)
    linarith
  have hradNonneg : 0 ≤ 2 * (trainableVariance n : ℝ) *
      Real.log (2 * (count : ℝ) / q) := by
    exact mul_nonneg (by positivity) (Real.log_nonneg hratioOne)
  have hBsq : fullEntryGaussianTrainableThreshold n r q ^ 2 =
      2 * (1 / (3 * (n : ℝ))) * Real.log (2 * (count : ℝ) / q) := by
    unfold fullEntryGaussianTrainableThreshold
    rw [Real.sq_sqrt hradNonneg, trainableVariance_coe]
  have hrootPow : ((n : ℝ) ^ (1 / 4 : ℝ)) ^ 2 = Real.sqrt (n : ℝ) := by
    rw [← Real.rpow_two, ← Real.rpow_mul (by positivity : 0 ≤ (n : ℝ))]
    norm_num [Real.sqrt_eq_rpow]
  have hfour : 0 ≤ 4 / (n : ℝ) ^ (1 / 4 : ℝ) := by positivity
  have hroot : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.2 hnpos
  have hbound : 2 * (1 / (3 * (n : ℝ))) *
      Real.log (2 * (count : ℝ) / q) ≤
      (4 / (n : ℝ) ^ (1 / 4 : ℝ)) ^ 2 := by
    rw [div_pow, hrootPow]
    conv_lhs => rw [show 2 * (1 / (3 * (n : ℝ))) *
        Real.log (2 * (count : ℝ) / q) =
        2 * Real.log (2 * (count : ℝ) / q) / (3 * (n : ℝ)) by ring]
    apply (div_le_div_iff₀ (by positivity : 0 < 3 * (n : ℝ)) hroot).2
    have hnsqrt : (n : ℝ) = Real.sqrt (n : ℝ) ^ 2 := by
      rw [Real.sq_sqrt hnpos.le]
    nlinarith [hlogRatio]
  change fullEntryGaussianTrainableThreshold n r q ≤ 4 / (n : ℝ) ^ (1 / 4 : ℝ)
  exact (sq_le_sq₀ (Real.sqrt_nonneg _) hfour).mp (hBsq.trans_le hbound)

/-- The scheduled residual-cap event bounds the initial residual by three
logarithms, the scale used by the first-update correction estimates. -/
theorem eventually_initializationExactResidualL2CapEvent_norm_le_threeLog
    {R D : ℝ} (hR : 0 ≤ R) (hD : 0 ≤ D)
    (target : RealTrigPolynomial) (htarget : ‖target.evalL2‖ ≤ 1) :
    ∀ᶠ n : ℕ in atTop,
      let r := logarithmicHiddenRank R n
      let ell := Real.log (n : ℝ)
      let B := fullEntryGaussianTrainableThreshold n r
        (logarithmicTailTolerance n D)
      let threshold := 2 * (D + 3) * Real.log ell + 2
      ∀ z : InitializationCoordinate n r → ℝ,
        z ∈ initializationExactResidualL2CapEvent n r target
          (B + ‖target.evalL2‖ + Real.sqrt threshold) →
        ‖residualL2 (decodeInitialization z).1 (decodeInitialization z).2
          target.continuous_eval‖ ≤ 3 * ell := by
  have hB := eventually_fullEntryGaussianTrainableThreshold_le_four_div_quarter
    (R := R) hD
  have hquarter : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (1 / 4 : ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 4)).comp
      tendsto_natCast_atTop_atTop
  have hlog : Tendsto (fun n : ℕ ↦ Real.log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [hB, hquarter.eventually (eventually_ge_atTop 4),
    hlog.eventually (eventually_ge_atTop (2 * (D + 3) + 2)),
    eventually_ge_atTop (1 : ℕ)] with n hB hquarterN hlogLarge hn
  dsimp only at hB ⊢
  let r := logarithmicHiddenRank R n
  let ell := Real.log (n : ℝ)
  let B := fullEntryGaussianTrainableThreshold n r (logarithmicTailTolerance n D)
  let threshold := 2 * (D + 3) * Real.log ell + 2
  have hnreal : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hlarge : 2 * (D + 3) + 2 ≤ ell := by
    simpa only [ell] using hlogLarge
  have hellone : 1 ≤ ell := by
    have hbase : (1 : ℝ) ≤ 2 * (D + 3) + 2 := by nlinarith [hD]
    exact hbase.trans hlarge
  have hellpos : 0 < ell := lt_of_lt_of_le zero_lt_one hellone
  have hBcap : B ≤ 1 := by
    have hB' : B ≤ 4 / (n : ℝ) ^ (1 / 4 : ℝ) := by
      simpa only [B, r] using hB
    have hquarterPos : 0 < (n : ℝ) ^ (1 / 4 : ℝ) :=
      Real.rpow_pos_of_pos hnreal _
    calc
      B ≤ 4 / (n : ℝ) ^ (1 / 4 : ℝ) := hB'
      _ ≤ 1 := by
        apply (div_le_iff₀ hquarterPos).2
        nlinarith
  have hlogell : 0 ≤ Real.log ell := Real.log_nonneg hellone
  have hthresholdNonneg : 0 ≤ threshold := by dsimp [threshold]; positivity
  have hthresholdSq : threshold ≤ ell ^ 2 := by
    dsimp only [threshold]
    have hcoef : 0 ≤ 2 * (D + 3) := by positivity
    have hlogBound : 2 * (D + 3) * Real.log ell ≤
        2 * (D + 3) * ell :=
      mul_le_mul_of_nonneg_left (Real.log_le_self hellpos.le) hcoef
    have hproduct := mul_le_mul_of_nonneg_left hlarge
      (le_trans (by norm_num : (0 : ℝ) ≤ 1) hellone)
    nlinarith [hlogBound, hproduct, hellone]
  have hsqrtThreshold : Real.sqrt threshold ≤ ell := by
    apply Real.sqrt_le_iff.mpr
    exact ⟨le_trans (by norm_num : (0 : ℝ) ≤ 1) hellone, hthresholdSq⟩
  have hcap : B + ‖target.evalL2‖ + Real.sqrt threshold ≤ 3 * ell := by
    calc
      B + ‖target.evalL2‖ + Real.sqrt threshold ≤ 1 + 1 + ell := by
        exact add_le_add (add_le_add hBcap htarget) hsqrtThreshold
      _ ≤ 3 * ell := by nlinarith [hellone]
  intro z hz
  change ‖residualL2 (decodeInitialization z).1 (decodeInitialization z).2
      target.continuous_eval‖ ≤ B + ‖target.evalL2‖ + Real.sqrt threshold at hz
  exact hz.trans hcap

/-- The exact Gaussian initial-residual cap schedule supplies the `O(log n)`
input above on a concrete event.  The cap threshold is
`2 (D + 3) log log n + 2`, so its existing tail is already at inverse-log
scale; this theorem is the pathwise bias-correction projection of that event.
-/
theorem eventually_outputBiasCorrection_le_n_inv_third_of_initialResidualCap
    {R D lambda : ℝ} (hR : 0 ≤ R) (hD : 0 ≤ D) (hlambda : 0 ≤ lambda)
    (target : RealTrigPolynomial) (htarget : ‖target.evalL2‖ ≤ 1) :
    ∀ᶠ n : ℕ in atTop,
      let r := logarithmicHiddenRank R n
      let ell := Real.log (n : ℝ)
      let B := fullEntryGaussianTrainableThreshold n r
        (logarithmicTailTolerance n D)
      let threshold := 2 * (D + 3) * Real.log ell + 2
      ∀ z : InitializationCoordinate n r → ℝ,
        z ∈ initializationExactResidualL2CapEvent n r target
          (B + ‖target.evalL2‖ + Real.sqrt threshold) →
        ‖initializationPostFirstKickOutputBiasCorrection target
          (etaKick n r (ell ^ lambda)) z‖ ≤ (n : ℝ) ^ (-(1 : ℝ) / 3) := by
  have hResidual := eventually_initializationExactResidualL2CapEvent_norm_le_threeLog
    hR hD target htarget
  have hscale := eventually_outputBiasCorrection_le_n_inv_third_of_residualLogCap
    (R := R) hR hlambda target
  filter_upwards [hResidual, hscale, eventually_ge_atTop (1 : ℕ)]
    with n hResidual hscaleN hn
  dsimp only at hResidual hscaleN ⊢
  intro z hz
  exact hscaleN z (hResidual z hz)

/-- Any trainable quantile with the natural coarse `n⁻¹ᐟ⁴` envelope makes
the exact bias correction eventually smaller than `1/16` at a polylog kick.
The shared Gaussian quantile is expected to meet this envelope. -/
theorem eventually_outputBiasCorrection_scale_le_one_sixteenth_of_quantileEnvelope
    (target : RealTrigPolynomial) {R lambda : ℝ} (hR : 0 ≤ R)
    (B : ℕ → ℝ)
    (hB : ∀ᶠ n : ℕ in atTop, 0 ≤ B n ∧ B n ≤ 4 / (n : ℝ) ^ (1 / 4 : ℝ)) :
    ∀ᶠ n : ℕ in atTop,
      let r := logarithmicHiddenRank R n
      let expansion := (Real.log (n : ℝ)) ^ lambda
      Real.sqrt (r : ℝ) * |expansion| / (n : ℝ) *
        (B n + (n : ℝ) * B n + target.coefficientSum) ≤ 1 / 16 := by
  have hlog : Tendsto (fun n : ℕ ↦ Real.log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hsmall := ((isLittleO_log_rpow_rpow_atTop (R + lambda)
    (by norm_num : (0 : ℝ) < 1 / 4)).comp_tendsto tendsto_natCast_atTop_atTop).const_mul_left
      (32 * (8 + target.coefficientSum))
  have hsmall' : ∀ᶠ n : ℕ in atTop,
      (32 * (8 + target.coefficientSum)) * (Real.log (n : ℝ)) ^ (R + lambda) ≤
        (n : ℝ) ^ (1 / 4 : ℝ) := by
    filter_upwards [hsmall.eventuallyLE,
      hlog.eventually (eventually_ge_atTop 1), eventually_ge_atTop (1 : ℕ)] with
        n hs hlogone hn
    have hleft : 0 ≤ (32 * (8 + target.coefficientSum)) *
        (Real.log (n : ℝ)) ^ (R + lambda) := by
      exact mul_nonneg (by linarith [target.coefficientSum_nonneg])
        (Real.rpow_nonneg (by linarith : 0 ≤ Real.log (n : ℝ)) _)
    have hright : 0 ≤ (n : ℝ) ^ (1 / 4 : ℝ) := by positivity
    simpa only [Real.norm_eq_abs, abs_of_nonneg hleft, abs_of_nonneg hright,
      Function.comp_apply] using hs
  have hrank := eventually_logarithmicHiddenRank_le_two_log_pow_for_bias hR
  filter_upwards [hB, hsmall', hrank,
    hlog.eventually (eventually_ge_atTop 1), eventually_ge_atTop (1 : ℕ)] with
      n hBn hsmalln hrankn hlogone hn
  dsimp only
  let ell := Real.log (n : ℝ)
  let r := logarithmicHiddenRank R n
  let S := target.coefficientSum
  have hnreal : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hnpos : (0 : ℝ) < n := by linarith
  have hell : 0 < ell := by dsimp [ell]; linarith
  have hpow : 0 < (n : ℝ) ^ (1 / 4 : ℝ) := Real.rpow_pos_of_pos hnpos _
  have hS : 0 ≤ S := target.coefficientSum_nonneg
  have hexp : 0 ≤ ell ^ lambda := Real.rpow_nonneg hell.le _
  have hrankOne : (1 : ℝ) ≤ r := by
    dsimp [r, logarithmicHiddenRank]
    have hp : 1 ≤ ell ^ R := Real.one_le_rpow hlogone hR
    exact_mod_cast (show 1 ≤ Nat.ceil (ell ^ R) by
      exact_mod_cast (Nat.le_ceil (ell ^ R)).trans' hp)
  have hsqrtRank : Real.sqrt (r : ℝ) ≤ (r : ℝ) := by
    apply Real.sqrt_le_iff.mpr
    constructor
    · exact Nat.cast_nonneg _
    · nlinarith [mul_nonneg (sub_nonneg.mpr hrankOne) (Nat.cast_nonneg r)]
  have hQ : B n + (n : ℝ) * B n + S ≤
      (8 + S) * (n : ℝ) / (n : ℝ) ^ (1 / 4 : ℝ) := by
    have hB' := hBn.2
    have hBp : B n * (n : ℝ) ^ (1 / 4 : ℝ) ≤ 4 :=
      (le_div_iff₀ hpow).mp hB'
    have hSbound : S * (n : ℝ) ^ (1 / 4 : ℝ) ≤ S * (n : ℝ) := by
      have hp : (n : ℝ) ^ (1 / 4 : ℝ) ≤ (n : ℝ) := by
        exact Real.rpow_le_self_of_one_le hnreal (by norm_num)
      exact mul_le_mul_of_nonneg_left hp hS
    apply (le_div_iff₀ hpow).2
    nlinarith
  have hscale : Real.sqrt (r : ℝ) * |ell ^ lambda| / (n : ℝ) *
      (B n + (n : ℝ) * B n + S) ≤
        2 * (8 + S) * ell ^ (R + lambda) / (n : ℝ) ^ (1 / 4 : ℝ) := by
    rw [abs_of_nonneg hexp]
    have hrl : (r : ℝ) ≤ 2 * ell ^ R := by simpa only [r, ell] using hrankn
    have hprod : 0 ≤ B n + (n : ℝ) * B n + S := by
      exact add_nonneg (add_nonneg hBn.1 (mul_nonneg hnpos.le hBn.1)) hS
    calc
      Real.sqrt (r : ℝ) * ell ^ lambda / (n : ℝ) *
          (B n + (n : ℝ) * B n + S) ≤
        (2 * ell ^ R) * ell ^ lambda / (n : ℝ) *
          ((8 + S) * (n : ℝ) / (n : ℝ) ^ (1 / 4 : ℝ)) := by
            gcongr
            exact hsqrtRank.trans hrl
      _ = 2 * (8 + S) * ell ^ (R + lambda) /
          (n : ℝ) ^ (1 / 4 : ℝ) := by
            calc
              _ = 2 * (8 + S) * (ell ^ R * ell ^ lambda) /
                    (n : ℝ) ^ (1 / 4 : ℝ) := by
                      field_simp [hnpos.ne', hpow.ne']
              _ = _ := by rw [Real.rpow_add hell]
  have hsmalln' : 2 * (8 + S) * ell ^ (R + lambda) /
      (n : ℝ) ^ (1 / 4 : ℝ) ≤ 1 / 16 := by
    apply (div_le_iff₀ hpow).2
    dsimp only [S, ell] at *
    nlinarith
  exact hscale.trans hsmalln'

/-- At logarithmic hidden rank and the manuscript polylogarithmic kick,
the exact output-bias correction is eventually at most `1/16` on the
shared full-entry event. Unlike a combined correction budget, this estimate
uses no spurious width factor on the bias term. -/
theorem eventually_fullEntryEvent_norm_outputBiasCorrection_le_one_sixteenth
    (target : RealTrigPolynomial) {R D lambda : ℝ}
    (hR : 0 ≤ R) (hD : 0 ≤ D) :
    ∀ᶠ n : ℕ in atTop,
      let r := logarithmicHiddenRank R n
      let q := logarithmicTailTolerance n D
      let B := fullEntryGaussianTrainableThreshold n r q
      let W := fullEntryGaussianOuterThreshold n r q
      let expansion := (Real.log (n : ℝ)) ^ lambda
      ∀ z : InitializationCoordinate n r → ℝ,
        z ∈ fullEntryEvent n r B B W B →
          ‖initializationPostFirstKickOutputBiasCorrection target
              (etaKick n r expansion) z‖ ≤ 1 / 16 := by
  let B : ℕ → ℝ := fun n => fullEntryGaussianTrainableThreshold n
    (logarithmicHiddenRank R n) (logarithmicTailTolerance n D)
  have hB : ∀ᶠ n : ℕ in atTop,
      0 ≤ B n ∧ B n ≤ 4 / (n : ℝ) ^ (1 / 4 : ℝ) := by
    filter_upwards [eventually_fullEntryGaussianTrainableThreshold_le_four_div_quarter
      (R := R) hD] with n hn
    exact ⟨by unfold B fullEntryGaussianTrainableThreshold; positivity, hn⟩
  have hscale := eventually_outputBiasCorrection_scale_le_one_sixteenth_of_quantileEnvelope
    target hR B hB (lambda := lambda)
  filter_upwards [hscale, eventually_ge_atTop (1 : ℕ)] with n hs hn
  dsimp only at hs ⊢
  intro z hz
  exact fullEntryEvent_norm_outputBiasCorrection_le_one_sixteenth_of_scale target
    (by omega : n ≠ 0) (B n) (B n)
    (fullEntryGaussianOuterThreshold n (logarithmicHiddenRank R n)
      (logarithmicTailTolerance n D)) (B n)
    ((Real.log (n : ℝ)) ^ lambda)
    (by unfold B fullEntryGaussianTrainableThreshold; positivity)
    (by unfold B fullEntryGaussianTrainableThreshold; positivity)
    hs z hz

#print axioms eventually_fullEntryGaussianTrainableThreshold_le_four_div_quarter
#print axioms eventually_outputBiasCorrection_scale_le_one_sixteenth_of_quantileEnvelope
#print axioms eventually_fullEntryEvent_norm_outputBiasCorrection_le_one_sixteenth

end

end MMNNTrain
