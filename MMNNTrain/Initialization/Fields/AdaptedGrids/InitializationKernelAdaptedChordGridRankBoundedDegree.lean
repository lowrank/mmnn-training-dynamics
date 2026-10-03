import MMNNTrain.Initialization.EntryEvent.InitializationFullEntryGaussianTrainableUniformBound
import MMNNTrain.Initialization.Fields.AdaptedGrids.InitializationKernelAdaptedChordGridScaledFactorialExplicitBudget
import MMNNTrain.Dynamics.Schedules.LogarithmicHiddenRankTailRate
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# A Taylor degree below the logarithmic hidden rank

The Taylor error is geometric in its degree, while the full-entry and
factorial-Cauchy amplitudes grow at most polynomially in width.  Taking one
quarter of the logarithmic rank therefore makes the error smaller than every
inverse-log budget and automatically leaves room for the five normal
coordinates.
-/

namespace MMNNTrain

open Filter

noncomputable section

private theorem eventually_factorialCauchyCalibrationAmplitude_le_width
    {R D : ℝ} (hR : 2 ≤ R) (hD : 0 ≤ D) :
    ∀ᶠ n : ℕ in atTop,
      factorialCauchyAllOrderCalibrationAmplitude (logarithmicHiddenRank R n)
        (logarithmicTailTolerance n (D + 1) / 8) ≤ n := by
  have hsqrt : Tendsto (fun n : ℕ ↦ Real.sqrt (n : ℝ)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  have hDwidth : ∀ᶠ n : ℕ in atTop, D + 1 ≤ Real.sqrt (n : ℝ) :=
    hsqrt.eventually (eventually_ge_atTop (D + 1))
  have hlogSmall :=
    (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < (1 : ℝ) / 2)).comp_tendsto
      tendsto_natCast_atTop_atTop
  have hlogSqrt : ∀ᶠ n : ℕ in atTop,
      Real.log (n : ℝ) ≤ Real.sqrt (n : ℝ) := by
    filter_upwards [hlogSmall.eventuallyLE, eventually_ge_atTop 1] with n hn hn1
    have hnnonneg : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
    have hlognonneg : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast hn1)
    calc
      Real.log (n : ℝ) = |Real.log (n : ℝ)| := (abs_of_nonneg hlognonneg).symm
      _ ≤ |(n : ℝ) ^ ((1 : ℝ) / 2)| := by
        simpa only [Function.comp_apply, Real.norm_eq_abs] using hn
      _ = Real.sqrt (n : ℝ) := by
        rw [abs_of_nonneg (Real.rpow_nonneg hnnonneg _), Real.sqrt_eq_rpow]
  have hrankUpper := eventually_logarithmicHiddenRank_cast_le_two_mul (R := R)
  have htailSmall := eventually_logarithmicTailTolerance_lt
    (show 0 < D + 1 by linarith) (by norm_num : (0 : ℝ) < 1 / 2)
  filter_upwards [eventually_ge_atTop 700, hrankUpper, hDwidth, hlogSqrt, htailSmall]
    with n hn hrank hDwidth hlogSqrt htailSmall
  let r := logarithmicHiddenRank R n
  let q := logarithmicTailTolerance n (D + 1)
  have hnreal : 0 < (n : ℝ) := by positivity
  have hlogpos : 0 < Real.log (n : ℝ) :=
    Real.log_pos (by exact_mod_cast (show 1 < n by omega))
  have hrankLower : 1 ≤ r := by
    unfold r logarithmicHiddenRank
    have hloglarge : 1 ≤ Real.log (n : ℝ) := by
      have hexp : (Real.exp 1 : ℝ) ≤ (n : ℝ) := by
        calc
          Real.exp 1 ≤ 3 := Real.exp_one_lt_three.le
          _ ≤ (n : ℝ) := by exact_mod_cast (show 3 ≤ n by omega)
      have h := Real.log_le_log (Real.exp_pos 1) hexp
      simpa using h
    have hpower : 1 ≤ (Real.log (n : ℝ)) ^ R := by
      simpa using Real.one_le_rpow hloglarge (by linarith : 0 ≤ R)
    have hceilReal : (1 : ℝ) ≤
        (Nat.ceil ((Real.log (n : ℝ)) ^ R) : ℝ) := hpower.trans (Nat.le_ceil _)
    exact_mod_cast hceilReal
  have hrpos : 0 < (r : ℝ) := by exact_mod_cast (show 0 < r by omega)
  have hqpos : 0 < q := logarithmicTailTolerance_pos (by omega) (D + 1)
  have hqlog : Real.log q = -(D + 1) * Real.log (Real.log (n : ℝ)) := by
    dsimp only [q, logarithmicTailTolerance]
    rw [Real.log_rpow hlogpos]
  have hloglog_le : Real.log (Real.log (n : ℝ)) ≤ Real.sqrt (n : ℝ) := by
    calc
      Real.log (Real.log (n : ℝ)) ≤ Real.log (n : ℝ) :=
        Real.log_le_self hlogpos.le
      _ ≤ Real.sqrt (n : ℝ) := hlogSqrt
  have hDloglog : (D + 1) * Real.log (Real.log (n : ℝ)) ≤ (n : ℝ) := by
    by_cases hll : 0 ≤ Real.log (Real.log (n : ℝ))
    · calc
        (D + 1) * Real.log (Real.log (n : ℝ)) ≤
            Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) :=
          mul_le_mul hDwidth hloglog_le hll (Real.sqrt_nonneg _)
        _ = (n : ℝ) := Real.mul_self_sqrt (Nat.cast_nonneg n)
    · exact (mul_nonpos_of_nonneg_of_nonpos (by linarith)
        (le_of_not_ge hll)).trans (Nat.cast_nonneg n)
  have hratioEq : 20 * (r : ℝ) / (q / 8) = 160 * (r : ℝ) / q := by
    field_simp
    norm_num
  have hlogratio : Real.log (20 * (r : ℝ) / (q / 8)) ≤ 4 * (n : ℝ) := by
    rw [hratioEq, Real.log_div (by positivity) hqpos.ne',
      Real.log_mul (by norm_num) hrpos.ne', hqlog]
    have hlogr : Real.log (r : ℝ) ≤ (r : ℝ) := Real.log_le_self hrpos.le
    have hlog160 : Real.log (160 : ℝ) ≤ 160 := Real.log_le_self (by norm_num)
    have hrank' : (r : ℝ) ≤ 2 * (n : ℝ) := hrank
    have hnreal700 : 700 ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  have hratioOne : 1 ≤ 20 * (r : ℝ) / (q / 8) := by
    apply (le_div_iff₀ (by positivity)).mpr
    have hq' : q / 8 ≤ 1 := by linarith
    have hrank' : 1 ≤ (r : ℝ) := by exact_mod_cast hrankLower
    nlinarith
  have hlogratioNonneg : 0 ≤ Real.log (20 * (r : ℝ) / (q / 8)) :=
    Real.log_nonneg hratioOne
  have harg : 0 ≤ 1 + (512 / 3 : ℝ) *
      Real.log (20 * (r : ℝ) / (q / 8)) := by positivity
  have hsq : factorialCauchyAllOrderCalibrationAmplitude r (q / 8) ^ 2 =
      1 + (512 / 3 : ℝ) * Real.log (20 * (r : ℝ) / (q / 8)) := by
    unfold factorialCauchyAllOrderCalibrationAmplitude
    exact Real.sq_sqrt harg
  have hsqBound :
      factorialCauchyAllOrderCalibrationAmplitude r (q / 8) ^ 2 ≤ (n : ℝ) ^ 2 := by
    rw [hsq]
    have hlogBound := hlogratio
    have hnreal700 : 700 ≤ (n : ℝ) := by exact_mod_cast hn
    nlinarith
  have hLnonneg : 0 ≤ factorialCauchyAllOrderCalibrationAmplitude r (q / 8) :=
    Real.sqrt_nonneg _
  have hL : factorialCauchyAllOrderCalibrationAmplitude r (q / 8) ≤ (n : ℝ) := by
    nlinarith [hsqBound]
  simpa only [r, q] using hL

/-- The calibrated all-order amplitude fits under the width cap at the
logarithmic rank schedule. -/
theorem eventually_factorialCauchyAllOrderCalibrationAmplitude_le_width
    {R D : ℝ} (hR : 2 ≤ R) (hD : 0 ≤ D) :
    ∀ᶠ n : ℕ in atTop,
      factorialCauchyAllOrderCalibrationAmplitude (logarithmicHiddenRank R n)
        (logarithmicTailTolerance n (D + 1) / 8) ≤ n :=
  eventually_factorialCauchyCalibrationAmplitude_le_width hR hD

#print axioms eventually_factorialCauchyAllOrderCalibrationAmplitude_le_width

private theorem halfPow_rankDivFour_le_exp_rank
    {r : ℕ} (hr : 8 ≤ r) :
    (1 / 2 : ℝ) ^ (r / 4) ≤ Real.exp (-((r : ℝ) / 16)) := by
  have hdiv : r ≤ 8 * (r / 4) := by omega
  have hM : (r : ℝ) / 8 ≤ ((r / 4 : ℕ) : ℝ) := by
    have hcast : (r : ℝ) ≤ 8 * ((r / 4 : ℕ) : ℝ) := by exact_mod_cast hdiv
    linarith
  have hbase : Real.exp (-(Real.log 2)) = (1 / 2 : ℝ) := by
    rw [Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
    norm_num
  have hpow : (1 / 2 : ℝ) ^ (r / 4) =
      Real.exp (-(Real.log 2) * ((r / 4 : ℕ) : ℝ)) := by
    rw [← hbase, ← Real.exp_nat_mul]
    congr 1
    ring
  rw [hpow]
  apply Real.exp_le_exp.mpr
  have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by
    linarith [Real.log_two_gt_d9]
  have hprod : (r : ℝ) / 16 ≤ Real.log 2 * ((r / 4 : ℕ) : ℝ) := by
    calc
      (r : ℝ) / 16 ≤ (1 / 2 : ℝ) * ((r / 4 : ℕ) : ℝ) := by
        nlinarith [hM]
      _ ≤ Real.log 2 * ((r / 4 : ℕ) : ℝ) :=
        mul_le_mul_of_nonneg_right hlog2 (Nat.cast_nonneg _)
  linarith

/-- Any Taylor degree at least one quarter of the hidden rank has the same
exponential phase-tail decay used by the adapted determinant schedule. -/
theorem halfPow_of_quarterRank_le_exp_rank
    {r M : ℕ} (hr : 8 ≤ r) (hM : r / 4 ≤ M) :
    (1 / 2 : ℝ) ^ M ≤ Real.exp (-((r : ℝ) / 16)) := by
  calc
    (1 / 2 : ℝ) ^ M ≤ (1 / 2 : ℝ) ^ (r / 4) :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) hM
    _ ≤ Real.exp (-((r : ℝ) / 16)) := halfPow_rankDivFour_le_exp_rank hr

/-- At logarithmic rank, quarter-rank is enough Taylor degree even though the
earlier schedule selected a degree only by an unbounded convergence witness. -/
theorem eventually_scaledGaussianChordUniformError_quarterRank_small
    {R D : ℝ} (hR : 2 ≤ R) (hD : 0 ≤ D) :
    ∀ᶠ n : ℕ in atTop,
      initializationFrozenHiddenTaylorScaledGaussianChordUniformError n
        (logarithmicHiddenRank R n) (logarithmicHiddenRank R n / 4)
        (fullEntryGaussianTrainableThreshold n (logarithmicHiddenRank R n)
          (logarithmicTailTolerance n (D + 1)))
        (factorialCauchyAllOrderCalibrationAmplitude (logarithmicHiddenRank R n)
          (logarithmicTailTolerance n (D + 1) / 8)) <
        logarithmicTailTolerance n 1 := by
  have hH := eventually_fullEntryGaussianTrainableThreshold_logarithmicRank_le_two
    (R := R) (show 0 ≤ D + 1 by linarith)
  have hL := eventually_factorialCauchyCalibrationAmplitude_le_width hR hD
  have hRankLower := eventually_logarithmicHiddenRank_cast_ge_log_sq hR
  have hRankTop := tendsto_logarithmicHiddenRank_atTop (lt_of_lt_of_le (by norm_num) hR)
  have hdecay := eventually_natCast_pow_mul_exp_neg_logarithmicHiddenRank_lt_logarithmicTailTolerance
    hR 100 (1 / 16) 1 4 (by norm_num) (by norm_num) (by norm_num)
  filter_upwards [hH, hL, hRankLower, hRankTop.eventually (eventually_ge_atTop 8), hdecay,
    eventually_gt_atTop 1] with n hH hL hRankLower hRank8 hdecay hn
  let r := logarithmicHiddenRank R n
  let H := fullEntryGaussianTrainableThreshold n r
    (logarithmicTailTolerance n (D + 1))
  let L := factorialCauchyAllOrderCalibrationAmplitude r
    (logarithmicTailTolerance n (D + 1) / 8)
  have hnreal : 1 ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
  have hrpos : 0 < (r : ℝ) := by exact_mod_cast (show 0 < r by omega)
  have hHbounds : 0 ≤ H ∧ H ≤ 2 := ⟨Real.sqrt_nonneg _, by simpa only [H, r] using hH⟩
  have hLbounds : 0 ≤ L ∧ L ≤ (n : ℝ) := by
    constructor
    · exact Real.sqrt_nonneg _
    · simpa only [L, r] using hL
  have hMpow := halfPow_rankDivFour_le_exp_rank hRank8
  have hRankSquare : (Real.log (n : ℝ)) ^ 2 ≤ (r : ℝ) := by
    simpa only [r] using hRankLower
  have hrem : initializationFrozenHiddenTaylorScaledUniformRemainder
      n (r / 4) H L ≤ 4 * (n : ℝ) ^ 2 * Real.exp (-((r : ℝ) / 16)) := by
    unfold initializationFrozenHiddenTaylorScaledUniformRemainder
      initializationFrozenHiddenTaylorUniformRemainder
    rw [pow_succ]
    have hcoef : L * (((n : ℝ) + 1) * H) ≤ 4 * (n : ℝ) ^ 2 := by
      have hLH : L * H ≤ 2 * (n : ℝ) := by
        calc
          L * H ≤ (n : ℝ) * H := mul_le_mul_of_nonneg_right hLbounds.2 hHbounds.1
          _ ≤ (n : ℝ) * 2 := mul_le_mul_of_nonneg_left hHbounds.2 (Nat.cast_nonneg _)
          _ = 2 * (n : ℝ) := by ring
      calc
        L * (((n : ℝ) + 1) * H) = (L * H) * ((n : ℝ) + 1) := by ring
        _ ≤ (2 * (n : ℝ)) * ((n : ℝ) + 1) :=
          mul_le_mul_of_nonneg_right hLH (by positivity)
        _ ≤ 4 * (n : ℝ) ^ 2 := by nlinarith
    have hhalf : (1 / 2 : ℝ) ^ (r / 4) ≤ Real.exp (-((r : ℝ) / 16)) := hMpow
    calc
      L * (2 * (((n : ℝ) + 1) * H) * ((1 / 2 : ℝ) ^ (r / 4) * (1 / 2))) =
          (L * (((n : ℝ) + 1) * H)) * (1 / 2 : ℝ) ^ (r / 4) := by ring
      _ ≤ (4 * (n : ℝ) ^ 2) * Real.exp (-((r : ℝ) / 16)) :=
        mul_le_mul hcoef hhalf (by positivity) (by positivity)
  have hexp : 0 ≤ Real.exp (-((r : ℝ) / 16)) := Real.exp_nonneg _
  have hexp_le : Real.exp (-((r : ℝ) / 16)) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    exact neg_nonpos.mpr (div_nonneg (Nat.cast_nonneg r) (by norm_num))
  have hrem2 : 2 * initializationFrozenHiddenTaylorScaledUniformRemainder
      n (r / 4) H L ≤ 8 * (n : ℝ) ^ 2 * Real.exp (-((r : ℝ) / 16)) := by
    nlinarith [hrem]
  have hfactor2 :
      2 * initializationFrozenHiddenTaylorScaledUniformRemainder n (r / 4) H L +
          4 * (n : ℝ) * H ≤ 16 * (n : ℝ) ^ 2 := by
    have hremCoarse : initializationFrozenHiddenTaylorScaledUniformRemainder
        n (r / 4) H L ≤ 4 * (n : ℝ) ^ 2 := by
      calc
        _ ≤ 4 * (n : ℝ) ^ 2 * Real.exp (-((r : ℝ) / 16)) := hrem
        _ ≤ 4 * (n : ℝ) ^ 2 * 1 :=
          mul_le_mul_of_nonneg_left hexp_le (by positivity)
        _ = 4 * (n : ℝ) ^ 2 := by ring
    calc
      _ ≤ 8 * (n : ℝ) ^ 2 + 8 * (n : ℝ) := by nlinarith [hremCoarse]
      _ ≤ 16 * (n : ℝ) ^ 2 := by nlinarith
  have hvariance : (outerWeightVariance r : ℝ) / 2 * (r : ℝ) = 1 / 6 := by
    rw [outerWeightVariance_coe]
    have hrne : (r : ℝ) ≠ 0 := ne_of_gt hrpos
    field_simp
    ring
  have herror :
      initializationFrozenHiddenTaylorScaledGaussianChordUniformError n r (r / 4) H L ≤
        100 * (n : ℝ) ^ 4 * Real.exp (-((r : ℝ) / 16)) := by
    unfold initializationFrozenHiddenTaylorScaledGaussianChordUniformError
    rw [hvariance]
    have hRemNonneg : 0 ≤ initializationFrozenHiddenTaylorScaledUniformRemainder
        n (r / 4) H L := by
      unfold initializationFrozenHiddenTaylorScaledUniformRemainder
        initializationFrozenHiddenTaylorUniformRemainder
      positivity [hHbounds.1, hLbounds.1]
    have hSecondNonneg :
        0 ≤ 2 * initializationFrozenHiddenTaylorScaledUniformRemainder n (r / 4) H L +
          4 * (n : ℝ) * H := by
      exact add_nonneg (mul_nonneg (by norm_num) hRemNonneg)
        (mul_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg _)) hHbounds.1)
    have hCoefNonneg : 0 ≤ 8 * (n : ℝ) ^ 2 * Real.exp (-((r : ℝ) / 16)) := by
      positivity
    have hproduct :
        (2 * initializationFrozenHiddenTaylorScaledUniformRemainder n (r / 4) H L) *
            (2 * initializationFrozenHiddenTaylorScaledUniformRemainder n (r / 4) H L +
              4 * (n : ℝ) * H) ≤
          (8 * (n : ℝ) ^ 2 * Real.exp (-((r : ℝ) / 16))) *
            (16 * (n : ℝ) ^ 2) := by
      calc
        _ ≤ (8 * (n : ℝ) ^ 2 * Real.exp (-((r : ℝ) / 16))) *
            (2 * initializationFrozenHiddenTaylorScaledUniformRemainder n (r / 4) H L +
              4 * (n : ℝ) * H) :=
          mul_le_mul_of_nonneg_right hrem2 hSecondNonneg
        _ ≤ _ :=
          mul_le_mul_of_nonneg_left hfactor2 hCoefNonneg
    calc
      (1 / 6 : ℝ) * (2 * initializationFrozenHiddenTaylorScaledUniformRemainder
          n (r / 4) H L) *
        (2 * initializationFrozenHiddenTaylorScaledUniformRemainder n (r / 4) H L +
          4 * (n : ℝ) * H) ≤
      (1 / 6 : ℝ) *
          (8 * (n : ℝ) ^ 2 * Real.exp (-((r : ℝ) / 16))) *
          (16 * (n : ℝ) ^ 2) := by
        calc
          _ = (1 / 6 : ℝ) *
              ((2 * initializationFrozenHiddenTaylorScaledUniformRemainder n (r / 4) H L) *
                (2 * initializationFrozenHiddenTaylorScaledUniformRemainder n (r / 4) H L +
                  4 * (n : ℝ) * H)) := by ring
          _ ≤ (1 / 6 : ℝ) *
              ((8 * (n : ℝ) ^ 2 * Real.exp (-((r : ℝ) / 16))) *
                (16 * (n : ℝ) ^ 2)) :=
            mul_le_mul_of_nonneg_left hproduct (by norm_num)
          _ = _ := by ring
      _ = (64 / 3 : ℝ) * (n : ℝ) ^ 4 * Real.exp (-((r : ℝ) / 16)) := by ring
      _ ≤ 100 * (n : ℝ) ^ 4 * Real.exp (-((r : ℝ) / 16)) := by
        have hnum : (64 / 3 : ℝ) ≤ 100 := by norm_num
        calc
          (64 / 3 : ℝ) * (n : ℝ) ^ 4 * Real.exp (-((r : ℝ) / 16)) =
              (64 / 3 : ℝ) * ((n : ℝ) ^ 4 * Real.exp (-((r : ℝ) / 16))) := by ring
          _ ≤ 100 * ((n : ℝ) ^ 4 * Real.exp (-((r : ℝ) / 16))) :=
            mul_le_mul_of_nonneg_right hnum (by positivity)
          _ = 100 * (n : ℝ) ^ 4 * Real.exp (-((r : ℝ) / 16)) := by ring
  have hexpEq : -((r : ℝ) / 16) = -((1 / 16 : ℝ) * (r : ℝ)) := by ring
  have hrateAt :
      100 * (n : ℝ) ^ 4 * Real.exp (-((r : ℝ) / 16)) <
        logarithmicTailTolerance n 1 := by
    rw [hexpEq]
    simpa only [mul_assoc] using hdecay
  have h := herror.trans_lt hrateAt
  simpa only [r, H, L] using h

/-- The determinant-budget schedule can use the explicit quarter-rank Taylor
degree. This retains all previous scalar charges and now carries the width
inequality required by the five-dimensional normal frame. -/
theorem exists_eventually_scaledFactorialAdaptedDetBudget_logarithmicRank_quarterRank
    {R D d : ℝ} (hR : 2 ≤ R) (hD : 0 ≤ D) (hd : 0 < d) :
    ∃ delta rho : ℝ, 0 < delta ∧ delta < 1 ∧ 0 < rho ∧
      ∀ᶠ n : ℕ in atTop,
        2 / (9 * (logarithmicHiddenRank R n : ℝ) + 2) ≤ delta ∧
        ∃ M : ℕ,
          M = logarithmicHiddenRank R n / 4 ∧
          2 * (M + 3) < logarithmicHiddenRank R n ∧
          initializationFrozenHiddenTaylorScaledGaussianChordUniformError n
            (logarithmicHiddenRank R n) M
            (fullEntryGaussianTrainableThreshold n (logarithmicHiddenRank R n)
              (logarithmicTailTolerance n (D + 1)))
            (factorialCauchyAllOrderCalibrationAmplitude (logarithmicHiddenRank R n)
              (logarithmicTailTolerance n (D + 1) / 8)) ≤ 1 ∧
          (let a := min 1 (d / 10000000000)
           let sourceMesh := scaledFactorialAdaptedDetSourceMeshChoice a
           let kernelMesh :=
             initializationOuterFeatureMatrixFiberGaussianChordReferenceMeshResolutionChoice
               n (logarithmicHiddenRank R n) (n : ℝ) a
           let deviation :=
             initializationOuterFeatureMatrixFiberGaussianChordRelativeBandProfileMeshDeviation
               n delta (9 * rho * (n : ℝ))
           let rhoBudget :=
             2 * (a / 2 + 4 / (sourceMesh : ℝ)) / 3 +
               (2 * (a / 2 + 2 *
                   (initializationFrozenHiddenTaylorScaledGaussianChordUniformError
                     n (logarithmicHiddenRank R n) M
                     (fullEntryGaussianTrainableThreshold n (logarithmicHiddenRank R n)
                       (logarithmicTailTolerance n (D + 1)))
                     (factorialCauchyAllOrderCalibrationAmplitude
                       (logarithmicHiddenRank R n)
                       (logarithmicTailTolerance n (D + 1) / 8)) +
                     (deviation +
                       initializationOuterFeatureMatrixFiberGaussianChordReferenceAbsTailMeshExcess
                         n (logarithmicHiddenRank R n) kernelMesh (n : ℝ)))) +
                 (a / 2 +
                   (initializationFrozenHiddenTaylorScaledGaussianChordUniformError
                     n (logarithmicHiddenRank R n) M
                     (fullEntryGaussianTrainableThreshold n (logarithmicHiddenRank R n)
                       (logarithmicTailTolerance n (D + 1)))
                     (factorialCauchyAllOrderCalibrationAmplitude
                       (logarithmicHiddenRank R n)
                       (logarithmicTailTolerance n (D + 1) / 8)) +
                     (deviation +
                       initializationOuterFeatureMatrixFiberGaussianChordReferenceAbsTailMeshExcess
                         n (logarithmicHiddenRank R n) kernelMesh (n : ℝ))))) / 3
           600 * rhoBudget * (1 + rhoBudget) ^ 4 ≤ d / (2 * 3 ^ 5)) := by
  have hRpos : 0 < R := lt_of_lt_of_le (by norm_num) hR
  let a : ℝ := min 1 (d / 10000000000)
  have ha : 0 < a := by
    dsimp only [a]
    exact lt_min (by norm_num) (by positivity)
  have haOne : a ≤ 1 := min_le_left _ _
  have haD : a ≤ d / 10000000000 := min_le_right _ _
  obtain ⟨delta, rho, hdelta, hdeltaOne, hrho, hprofile⟩ :=
    exists_eventually_relativeBandProfileMeshDeviation_lt_logarithmicRank hRpos ha
  have henergy := eventually_logarithmicHiddenRank_widthEnergyCharge_lt_logarithmicTailTolerance
    R 1 (by norm_num)
  have herror := eventually_scaledGaussianChordUniformError_quarterRank_small hR hD
  have herrorTol := eventually_logarithmicTailTolerance_lt
    (by norm_num : (0 : ℝ) < 1) (by positivity : (0 : ℝ) < a / 4)
  have hRankTop := tendsto_logarithmicHiddenRank_atTop hRpos
  refine ⟨delta, rho, hdelta, hdeltaOne, hrho, ?_⟩
  filter_upwards [hprofile, henergy, herror, herrorTol,
    hRankTop.eventually (eventually_ge_atTop 13), eventually_gt_atTop 0,
    eventually_gt_atTop 1] with n hprofile henergy herror herrorTol hrank hn hn1
  let r := logarithmicHiddenRank R n
  let M := r / 4
  let sourceMesh := scaledFactorialAdaptedDetSourceMeshChoice a
  let kernelMesh :=
    initializationOuterFeatureMatrixFiberGaussianChordReferenceMeshResolutionChoice
      n r (n : ℝ) a
  let deviation :=
    initializationOuterFeatureMatrixFiberGaussianChordRelativeBandProfileMeshDeviation
      n delta (9 * rho * (n : ℝ))
  have hr : 0 < r := by omega
  have hwidth : 2 * (M + 3) < r := by
    dsimp only [M]
    omega
  have hT : 0 ≤ fullEntryGaussianTrainableThreshold n r
      (logarithmicTailTolerance n (D + 1)) := Real.sqrt_nonneg _
  have hL : 0 ≤ factorialCauchyAllOrderCalibrationAmplitude r
      (logarithmicTailTolerance n (D + 1) / 8) := Real.sqrt_nonneg _
  have hsmallError :
      initializationFrozenHiddenTaylorScaledGaussianChordUniformError n r M
        (fullEntryGaussianTrainableThreshold n r (logarithmicTailTolerance n (D + 1)))
        (factorialCauchyAllOrderCalibrationAmplitude r
          (logarithmicTailTolerance n (D + 1) / 8)) < a / 4 := by
    have herror' :
        initializationFrozenHiddenTaylorScaledGaussianChordUniformError n r M
          (fullEntryGaussianTrainableThreshold n r (logarithmicTailTolerance n (D + 1)))
          (factorialCauchyAllOrderCalibrationAmplitude r
            (logarithmicTailTolerance n (D + 1) / 8)) < logarithmicTailTolerance n 1 := by
      simpa only [r, M] using herror
    exact herror'.trans herrorTol
  have hsmall :
      initializationFrozenHiddenTaylorScaledGaussianChordUniformError n r M
        (fullEntryGaussianTrainableThreshold n r (logarithmicTailTolerance n (D + 1)))
        (factorialCauchyAllOrderCalibrationAmplitude r
          (logarithmicTailTolerance n (D + 1) / 8)) ≤ 1 := by
    have ha4 : a / 4 ≤ 1 := by linarith
    exact hsmallError.le.trans ha4
  have hsourceMesh : 0 < sourceMesh := scaledFactorialAdaptedDetSourceMeshChoice_pos a
  have hsourceReal : 0 < (sourceMesh : ℝ) := by exact_mod_cast hsourceMesh
  have hsourceBound : 4 / (sourceMesh : ℝ) ≤ a := by
    have hchoice : 8 / a ≤ (sourceMesh : ℝ) := by
      dsimp only [sourceMesh, scaledFactorialAdaptedDetSourceMeshChoice]
      calc
        8 / a ≤ (Nat.ceil (8 / a) : ℝ) := Nat.le_ceil _
        _ ≤ ((Nat.ceil (8 / a) + 1 : ℕ) : ℝ) := by norm_num
    have hscaled : 8 ≤ (sourceMesh : ℝ) * a := (div_le_iff₀ ha).mp hchoice
    exact (div_le_iff₀ hsourceReal).mpr (by linarith)
  have henergySmall : 2 * (r : ℝ) * (n : ℝ) * Real.exp (-(3 * (n : ℝ) / 2)) < a / 2 := by
    have hsmall : 2 * (r : ℝ) * (n : ℝ) * Real.exp (-(3 * (n : ℝ) / 2)) < a / 4 :=
      lt_trans (by simpa only [r] using henergy) herrorTol
    linarith
  have hmesh_lt :
      initializationOuterFeatureMatrixFiberGaussianChordReferenceAbsTailMeshExcess
        n r kernelMesh (n : ℝ) < a :=
    initializationOuterFeatureMatrixFiberGaussianChordReferenceAbsTailMeshExcess_lt_of_choice
      (by omega) (by omega) (Nat.cast_nonneg n) ha henergySmall
  have hmeshNonneg :
      0 ≤ initializationOuterFeatureMatrixFiberGaussianChordReferenceAbsTailMeshExcess
        n r kernelMesh (n : ℝ) := by
    unfold initializationOuterFeatureMatrixFiberGaussianChordReferenceAbsTailMeshExcess
    positivity
  have hprofileNonneg : 0 ≤ deviation := by
    dsimp only [deviation]
    unfold initializationOuterFeatureMatrixFiberGaussianChordRelativeBandProfileMeshDeviation
    positivity
  have hprofileLe : deviation ≤ a := by
    simpa only [deviation, r] using hprofile.2.le
  have herrorNonneg :
      0 ≤ initializationFrozenHiddenTaylorScaledGaussianChordUniformError n r M
        (fullEntryGaussianTrainableThreshold n r (logarithmicTailTolerance n (D + 1)))
        (factorialCauchyAllOrderCalibrationAmplitude r
          (logarithmicTailTolerance n (D + 1) / 8)) := by
    unfold initializationFrozenHiddenTaylorScaledGaussianChordUniformError
    rw [outerWeightVariance_coe]
    unfold initializationFrozenHiddenTaylorScaledUniformRemainder
      initializationFrozenHiddenTaylorUniformRemainder
    positivity
  have hcosineLe :
      a / 2 + 2 * initializationFrozenHiddenTaylorScaledGaussianChordUniformError n r M
        (fullEntryGaussianTrainableThreshold n r (logarithmicTailTolerance n (D + 1)))
        (factorialCauchyAllOrderCalibrationAmplitude r
          (logarithmicTailTolerance n (D + 1) / 8)) ≤ a := by
    linarith [hsmallError]
  have hsineLe :
      a / 2 + initializationFrozenHiddenTaylorScaledGaussianChordUniformError n r M
        (fullEntryGaussianTrainableThreshold n r (logarithmicTailTolerance n (D + 1)))
        (factorialCauchyAllOrderCalibrationAmplitude r
          (logarithmicTailTolerance n (D + 1) / 8)) ≤ a := by
    linarith [hsmallError]
  have hbudgetCore := scaledFactorialAdaptedDetBudget_of_small_errors
    (d := d) (a := a) (sectionError := a / 2)
    (sourceError := 4 / (sourceMesh : ℝ))
    (cosineError := a / 2 + 2 *
      initializationFrozenHiddenTaylorScaledGaussianChordUniformError n r M
        (fullEntryGaussianTrainableThreshold n r (logarithmicTailTolerance n (D + 1)))
        (factorialCauchyAllOrderCalibrationAmplitude r
          (logarithmicTailTolerance n (D + 1) / 8)))
    (sineError := a / 2 +
      initializationFrozenHiddenTaylorScaledGaussianChordUniformError n r M
        (fullEntryGaussianTrainableThreshold n r (logarithmicTailTolerance n (D + 1)))
        (factorialCauchyAllOrderCalibrationAmplitude r
          (logarithmicTailTolerance n (D + 1) / 8)))
    (deviation := deviation)
    (meshError := initializationOuterFeatureMatrixFiberGaussianChordReferenceAbsTailMeshExcess
      n r kernelMesh (n : ℝ))
    hd ha.le haOne haD
    ⟨by positivity, by linarith⟩
    ⟨by positivity, hsourceBound⟩
    ⟨by positivity, hcosineLe⟩
    ⟨by positivity, hsineLe⟩
    ⟨hprofileNonneg, hprofileLe⟩
    ⟨hmeshNonneg, hmesh_lt.le⟩
  refine ⟨hprofile.1, M, rfl, hwidth, hsmall, ?_⟩
  dsimp only [a, r, M, sourceMesh, kernelMesh, deviation]
  convert hbudgetCore.le using 1 <;> first | rfl | ring

/-- The determinant-budget schedule carries its width bound while keeping
the original existential-degree interface used by downstream modules. -/
theorem exists_eventually_scaledFactorialAdaptedDetBudget_logarithmicRank_with_width
    {R D d : ℝ} (hR : 2 ≤ R) (hD : 0 ≤ D) (hd : 0 < d) :
    ∃ delta rho : ℝ, 0 < delta ∧ delta < 1 ∧ 0 < rho ∧
      ∀ᶠ n : ℕ in atTop,
        2 / (9 * (logarithmicHiddenRank R n : ℝ) + 2) ≤ delta ∧
        ∃ M : ℕ,
          2 * (M + 3) < logarithmicHiddenRank R n ∧
          initializationFrozenHiddenTaylorScaledGaussianChordUniformError n
            (logarithmicHiddenRank R n) M
            (fullEntryGaussianTrainableThreshold n (logarithmicHiddenRank R n)
              (logarithmicTailTolerance n (D + 1)))
            (factorialCauchyAllOrderCalibrationAmplitude (logarithmicHiddenRank R n)
              (logarithmicTailTolerance n (D + 1) / 8)) ≤ 1 ∧
          (let a := min 1 (d / 10000000000)
           let sourceMesh := scaledFactorialAdaptedDetSourceMeshChoice a
           let kernelMesh :=
             initializationOuterFeatureMatrixFiberGaussianChordReferenceMeshResolutionChoice
               n (logarithmicHiddenRank R n) (n : ℝ) a
           let deviation :=
             initializationOuterFeatureMatrixFiberGaussianChordRelativeBandProfileMeshDeviation
               n delta (9 * rho * (n : ℝ))
           let rhoBudget :=
             2 * (a / 2 + 4 / (sourceMesh : ℝ)) / 3 +
               (2 * (a / 2 + 2 *
                   (initializationFrozenHiddenTaylorScaledGaussianChordUniformError
                     n (logarithmicHiddenRank R n) M
                     (fullEntryGaussianTrainableThreshold n (logarithmicHiddenRank R n)
                       (logarithmicTailTolerance n (D + 1)))
                     (factorialCauchyAllOrderCalibrationAmplitude
                       (logarithmicHiddenRank R n)
                       (logarithmicTailTolerance n (D + 1) / 8)) +
                     (deviation +
                       initializationOuterFeatureMatrixFiberGaussianChordReferenceAbsTailMeshExcess
                         n (logarithmicHiddenRank R n) kernelMesh (n : ℝ)))) +
                 (a / 2 +
                   (initializationFrozenHiddenTaylorScaledGaussianChordUniformError
                     n (logarithmicHiddenRank R n) M
                     (fullEntryGaussianTrainableThreshold n (logarithmicHiddenRank R n)
                       (logarithmicTailTolerance n (D + 1)))
                     (factorialCauchyAllOrderCalibrationAmplitude
                       (logarithmicHiddenRank R n)
                       (logarithmicTailTolerance n (D + 1) / 8)) +
                     (deviation +
                       initializationOuterFeatureMatrixFiberGaussianChordReferenceAbsTailMeshExcess
                         n (logarithmicHiddenRank R n) kernelMesh (n : ℝ))))) / 3
           600 * rhoBudget * (1 + rhoBudget) ^ 4 ≤ d / (2 * 3 ^ 5)) := by
  obtain ⟨delta, rho, hdelta, hdeltaOne, hrho, htail⟩ :=
    exists_eventually_scaledFactorialAdaptedDetBudget_logarithmicRank_quarterRank
      hR hD hd
  refine ⟨delta, rho, hdelta, hdeltaOne, hrho, ?_⟩
  filter_upwards [htail] with n hn
  obtain ⟨hdeltaRank, M, _hM, hwidth, hsmall, hbudget⟩ := hn
  exact ⟨hdeltaRank, M, hwidth, hsmall, hbudget⟩

#print axioms halfPow_of_quarterRank_le_exp_rank
#print axioms exists_eventually_scaledFactorialAdaptedDetBudget_logarithmicRank_quarterRank

end

end MMNNTrain
