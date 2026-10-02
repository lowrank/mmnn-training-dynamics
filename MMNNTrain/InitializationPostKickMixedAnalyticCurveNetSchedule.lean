import MMNNTrain.InitializationPostKickMixedAnalyticCurveNetRenewal
import MMNNTrain.InitializationFullEntryGaussianBudgetLogarithmicRank
import MMNNTrain.InitializationFullEntryGaussianTrainableUniformBound
import MMNNTrain.LogarithmicHiddenRankTailRate
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Decaying-accuracy schedule for mixed analytic renewal

The renewal event uses accuracy `n⁻²ᐟ⁵`, rather than the unit accuracy useful
for coarse covariance comparison.  Its Hoeffding exponent is `n¹ᐟ⁵`; this
still dominates the product Taylor-net entropy at logarithmic hidden rank.
-/

namespace MMNNTrain

open Filter Topology

noncomputable section

def postKickMixedRenewalHoeffdingAccuracy (n : ℕ) : ℝ :=
  (n : ℝ) ^ (-(2 : ℝ) / 5)

def MixedAnalyticCurveNetRenewalHoeffdingReadyAtRank
    (K M N₀ D r n : ℕ) : Prop :=
  Real.log 2 +
      (2 * r : ℝ) *
        (40 * (K + M + N₀ + D + 2 : ℕ) ^ 2 *
          (Real.log n) ^ 2 / Real.log (Real.log n)) +
      50 * Real.log n ≤
    (n : ℝ) ^ ((1 : ℝ) / 5) / 4

/-- A deliberately coarse bound sufficient for every later polynomial
ledger: both shared Gaussian quantiles are eventually at most `n²`. -/
theorem eventually_sharedGaussianQuantiles_le_width
    {R D : ℝ} (hD : 0 ≤ D) :
    ∀ᶠ n : ℕ in atTop,
      let r := logarithmicHiddenRank R n
      let δ := logarithmicTailTolerance n D
      fullEntryGaussianTrainableThreshold n r δ ≤ (n : ℝ) ∧
        fullEntryGaussianOuterThreshold n r δ ≤ (n : ℝ) := by
  have hsqrt : Tendsto (fun n : ℕ ↦ Real.sqrt (n : ℝ)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  have hDwidth : ∀ᶠ n : ℕ in atTop, D ≤ Real.sqrt (n : ℝ) :=
    hsqrt.eventually (eventually_ge_atTop D)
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
  filter_upwards [eventually_ge_atTop 25,
    eventually_logarithmicHiddenRank_cast_le_two_mul (R := R), hDwidth, hlogSqrt]
      with n hn hrank hDwidth hlogSqrt
  let r := logarithmicHiddenRank R n
  let δ := logarithmicTailTolerance n D
  let count := fullEntryGaussianCoordinateCount n r
  have hnreal : (4 : ℝ) ≤ n := by exact_mod_cast (show 4 ≤ n by omega)
  have hnpos : 0 < (n : ℝ) := by positivity
  have hlogpos : 0 < Real.log (n : ℝ) := Real.log_pos (by linarith)
  have hδ : 0 < δ := by
    dsimp only [δ]
    exact logarithmicTailTolerance_pos (by omega) D
  have hcountpos : 0 < (count : ℝ) := by
    dsimp only [count, fullEntryGaussianCoordinateCount]
    positivity
  have hcount : (count : ℝ) ≤ 10 * (n : ℝ) ^ 2 := by
    dsimp only [count, fullEntryGaussianCoordinateCount, r]
    push_cast
    have hmul : 0 ≤ (n : ℝ) * (logarithmicHiddenRank R n : ℝ) :=
      mul_nonneg (Nat.cast_nonneg n)
        (Nat.cast_nonneg (logarithmicHiddenRank R n))
    nlinarith
  have hloglog : Real.log (Real.log (n : ℝ)) ≤ Real.log (n : ℝ) :=
    Real.log_le_self hlogpos.le
  have hlogratio : Real.log (2 * (count : ℝ) / δ) ≤ 4 * (n : ℝ) := by
    have hnum : 0 < 2 * (count : ℝ) := by positivity
    have hlognum : Real.log (2 * (count : ℝ)) ≤ 3 * (n : ℝ) := by
      have harg : 2 * (count : ℝ) ≤ 20 * (n : ℝ) ^ 2 := by linarith
      calc
        Real.log (2 * (count : ℝ)) ≤ Real.log (20 * (n : ℝ) ^ 2) :=
          Real.log_le_log hnum harg
        _ = Real.log 20 + 2 * Real.log (n : ℝ) := by
          rw [Real.log_mul (by norm_num : (20 : ℝ) ≠ 0) (pow_ne_zero 2 hnpos.ne'),
            Real.log_pow]
          norm_num
        _ ≤ 3 * (n : ℝ) := by
          have : Real.log (20 : ℝ) ≤ (n : ℝ) := by
            calc Real.log (20 : ℝ) ≤ 20 := Real.log_le_self (by norm_num)
              _ ≤ (n : ℝ) := by exact_mod_cast (show 20 ≤ n by omega)
          nlinarith [Real.log_le_self hnpos.le]
    have hDlog : D * Real.log (Real.log (n : ℝ)) ≤ (n : ℝ) := by
      by_cases hll : 0 ≤ Real.log (Real.log (n : ℝ))
      · have hrootNonneg := Real.sqrt_nonneg (n : ℝ)
        have hllroot : Real.log (Real.log (n : ℝ)) ≤ Real.sqrt (n : ℝ) :=
          hloglog.trans hlogSqrt
        calc
          D * Real.log (Real.log (n : ℝ)) ≤
              Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) :=
            mul_le_mul hDwidth hllroot hll (Real.sqrt_nonneg _)
          _ = (n : ℝ) := Real.mul_self_sqrt (Nat.cast_nonneg n)
      · exact (mul_nonpos_of_nonneg_of_nonpos hD (le_of_not_ge hll)).trans
          (Nat.cast_nonneg n)
    have hlogδ : Real.log δ = -D * Real.log (Real.log (n : ℝ)) := by
      dsimp only [δ, logarithmicTailTolerance]
      rw [Real.log_rpow hlogpos]
    rw [Real.log_div hnum.ne' hδ.ne', hlogδ]
    linarith
  have htrainRad :
      2 * (trainableVariance n : ℝ) *
          Real.log (2 * (count : ℝ) / δ) ≤ (n : ℝ) ^ 2 := by
    rw [trainableVariance_coe]
    calc
      2 * (1 / (3 * (n : ℝ))) * Real.log (2 * (count : ℝ) / δ) ≤
          2 * (1 / (3 * (n : ℝ))) * (4 * (n : ℝ)) := by
            gcongr
      _ ≤ (n : ℝ) ^ 2 := by
        rw [one_div]
        field_simp
        nlinarith
  have hrpos : 0 < (r : ℝ) := by
    have : 1 ≤ r := by
      unfold r logarithmicHiddenRank
      exact Nat.ceil_pos.2 (Real.rpow_pos_of_pos hlogpos R)
    exact_mod_cast this
  have houterRad :
      2 * (outerWeightVariance r : ℝ) *
          Real.log (2 * (count : ℝ) / δ) ≤ (n : ℝ) ^ 2 := by
    rw [outerWeightVariance_coe]
    calc
      2 * (1 / (3 * (r : ℝ))) * Real.log (2 * (count : ℝ) / δ) ≤
          2 * (1 / (3 * (r : ℝ))) * (4 * (n : ℝ)) := by
            gcongr
      _ ≤ (n : ℝ) ^ 2 := by
        have hrone : (1 : ℝ) ≤ r := by
          have hrnat : 0 < r := by exact_mod_cast hrpos
          exact_mod_cast hrnat
        rw [one_div]
        field_simp
        nlinarith
  constructor
  · dsimp only [fullEntryGaussianTrainableThreshold, r, δ, count]
    apply Real.sqrt_le_iff.mpr
    refine ⟨Nat.cast_nonneg n, ?_⟩
    simpa only [r, δ, count] using htrainRad
  · dsimp only [fullEntryGaussianOuterThreshold, r, δ, count]
    apply Real.sqrt_le_iff.mpr
    refine ⟨Nat.cast_nonneg n, ?_⟩
    simpa only [r, δ, count] using houterRad

theorem eventually_abs_log_rpow_le_width (lambda : ℝ) :
    ∀ᶠ n : ℕ in atTop,
      |(Real.log (n : ℝ)) ^ lambda| ≤ (n : ℝ) := by
  have hsmall :=
    (isLittleO_log_rpow_rpow_atTop lambda (by norm_num : (0 : ℝ) < 1)).comp_tendsto
      tendsto_natCast_atTop_atTop
  filter_upwards [hsmall.eventuallyLE, eventually_ge_atTop 1] with n hn hn1
  have hnnonneg : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
  simpa only [Function.comp_apply, Real.norm_eq_abs, Real.rpow_one,
    abs_of_nonneg hnnonneg] using hn

theorem eventually_abs_log_rpow_le_sqrt_width_div_hundred (lambda : ℝ) :
    ∀ᶠ n : ℕ in atTop,
      |(Real.log (n : ℝ)) ^ lambda| ≤ Real.sqrt (n : ℝ) / 100 := by
  have hsmall :
      (fun x : ℝ ↦ 100 * (Real.log x) ^ lambda) =o[atTop]
        (fun x : ℝ ↦ x ^ ((1 : ℝ) / 2)) :=
    (isLittleO_log_rpow_rpow_atTop lambda (by norm_num : (0 : ℝ) < 1 / 2)).const_mul_left
      (100 : ℝ)
  have hsmall := hsmall.comp_tendsto tendsto_natCast_atTop_atTop
  filter_upwards [hsmall.eventuallyLE, eventually_ge_atTop (2 : ℕ)] with n hn hn2
  have hnreal : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
  have hnrealPos : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hlogNonneg : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ n by omega))
  have hlogPowNonneg : 0 ≤ (Real.log (n : ℝ)) ^ lambda :=
    Real.rpow_nonneg hlogNonneg _
  have hscaled :
      100 * |(Real.log (n : ℝ)) ^ lambda| ≤ Real.sqrt (n : ℝ) := by
    calc
      100 * |(Real.log (n : ℝ)) ^ lambda| =
          |100 * (Real.log (n : ℝ)) ^ lambda| := by
            rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 100)]
      _ ≤ |(n : ℝ) ^ ((1 : ℝ) / 2)| := by
        simpa only [Function.comp_apply, Real.norm_eq_abs] using hn
      _ = Real.sqrt (n : ℝ) := by
        rw [abs_of_nonneg (Real.rpow_nonneg hnreal _), Real.sqrt_eq_rpow]
  apply (le_div_iff₀ (by norm_num : (0 : ℝ) < 100)).2
  nlinarith [hscaled]

/-- The full-entry first-kick coordinate cap is at most `n^2` under the
selected logarithmic-rank Gaussian schedule.  This scalar bound makes the
trainable-ball analytic-class inclusion unconditional on a separate cap
premise. -/
theorem eventually_selected_postFirstKickHiddenWeightCoordinateUpper_le_sq_width
    (target : RealTrigPolynomial) {R D lambda : ℝ}
    (hR : 2 ≤ R) (hD : 0 < D) :
    ∀ᶠ n : ℕ in atTop,
      let r := logarithmicHiddenRank R n
      let δ := logarithmicTailTolerance n D
      let T := fullEntryGaussianTrainableThreshold n r δ
      let O := fullEntryGaussianOuterThreshold n r δ
      postFirstKickHiddenWeightCoordinateUpper n r T O T T target
        ((Real.log (n : ℝ)) ^ lambda) ≤ (n : ℝ) ^ 2 := by
  have hrank := eventually_logarithmicHiddenRank_cast_le_two_mul (R := R)
  have hT := eventually_fullEntryGaussianTrainableThreshold_logarithmicRank_le_two
    (R := R) (D := D) hD.le
  have hO := eventually_fullEntryGaussianOuterThreshold_logarithmicRank_le_two hR hD
  have htarget : ∀ᶠ n : ℕ in atTop, target.coefficientSum ≤ (n : ℝ) :=
    tendsto_natCast_atTop_atTop.eventually
      (eventually_ge_atTop target.coefficientSum)
  have hexpansion := eventually_abs_log_rpow_le_sqrt_width_div_hundred lambda
  filter_upwards [eventually_ge_atTop (40 : ℕ), hrank, hT, hO, htarget, hexpansion]
    with n hn hrank hT hO htarget hexpansion
  let r := logarithmicHiddenRank R n
  let δ := logarithmicTailTolerance n D
  let T := fullEntryGaussianTrainableThreshold n r δ
  let O := fullEntryGaussianOuterThreshold n r δ
  let expansion := (Real.log (n : ℝ)) ^ lambda
  have hnreal : (40 : ℝ) ≤ n := by exact_mod_cast hn
  have hnpos : 0 < (n : ℝ) := by positivity
  have hnsqrt : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
  have hT0 : 0 ≤ T := Real.sqrt_nonneg _
  have hO0 : 0 ≤ O := Real.sqrt_nonneg _
  have hTcap : T ≤ 2 := by simpa [T, r, δ] using hT
  have hOcap : O ≤ 2 := by simpa [O, r, δ] using hO
  have htarget' : target.coefficientSum ≤ (n : ℝ) := htarget
  have hexpansion' : |expansion| ≤ Real.sqrt (n : ℝ) / 100 := by
    simpa only [expansion] using hexpansion
  have hsqrtR : Real.sqrt (r : ℝ) ≤ 2 * Real.sqrt (n : ℝ) := by
    apply Real.sqrt_le_iff.mpr
    constructor
    · positivity
    · nlinarith [hrank, Real.sq_sqrt hnsqrt]
  have heta : |etaKick n r expansion| ≤ 1 / 50 := by
    unfold etaKick
    rw [abs_div, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _), abs_of_pos hnpos]
    apply (div_le_iff₀ hnpos).2
    calc
      Real.sqrt (r : ℝ) * |expansion| ≤
          (2 * Real.sqrt (n : ℝ)) * (Real.sqrt (n : ℝ) / 100) :=
        mul_le_mul hsqrtR hexpansion' (abs_nonneg _) (by positivity)
      _ = (n : ℝ) / 50 := by
        have hsquare : Real.sqrt (n : ℝ) ^ 2 = (n : ℝ) := Real.sq_sqrt hnsqrt
        nlinarith [hsquare]
      _ = (1 / 50) * (n : ℝ) := by ring
  have hAW : (n : ℝ) * T * O ≤ 4 * (n : ℝ) := by
    have hfirst : (n : ℝ) * T ≤ (n : ℝ) * 2 :=
      mul_le_mul_of_nonneg_left hTcap (Nat.cast_nonneg n)
    calc
      (n : ℝ) * T * O ≤ ((n : ℝ) * 2) * O :=
        mul_le_mul_of_nonneg_right hfirst hO0
      _ ≤ ((n : ℝ) * 2) * 2 :=
        mul_le_mul_of_nonneg_left hOcap (by positivity)
      _ = 4 * (n : ℝ) := by ring
  have hnO : (n : ℝ) * O ≤ (n : ℝ) * 2 :=
    mul_le_mul_of_nonneg_left hOcap (Nat.cast_nonneg n)
  have hbracket : T + (n : ℝ) * O + target.coefficientSum ≤ 4 * (n : ℝ) := by
    calc
      T + (n : ℝ) * O + target.coefficientSum ≤ 2 + 2 * n + n := by
        linarith [hTcap, hnO, htarget']
      _ ≤ 4 * (n : ℝ) := by linarith
  have hbracket0 : 0 ≤ T + (n : ℝ) * O + target.coefficientSum := by
    exact add_nonneg (add_nonneg hT0 (mul_nonneg (Nat.cast_nonneg n) hO0))
      target.coefficientSum_nonneg
  have hcap :
      postFirstKickHiddenWeightCoordinateUpper n r T O T T target expansion ≤
        (n : ℝ) ^ 2 := by
    have hproduct : |etaKick n r expansion| * ((n : ℝ) * T * O) *
        (T + (n : ℝ) * O + target.coefficientSum) ≤
        (1 / 50) * (4 * (n : ℝ)) * (4 * (n : ℝ)) := by
      have hAW0 : 0 ≤ (n : ℝ) * T * O :=
        mul_nonneg (mul_nonneg (Nat.cast_nonneg n) hT0) hO0
      have hfactor := mul_le_mul heta hAW hAW0 (by norm_num)
      calc
        |etaKick n r expansion| * ((n : ℝ) * T * O) *
            (T + (n : ℝ) * O + target.coefficientSum) ≤
          (1 / 50) * (4 * (n : ℝ)) *
            (T + (n : ℝ) * O + target.coefficientSum) :=
          mul_le_mul_of_nonneg_right hfactor hbracket0
        _ ≤ (1 / 50) * (4 * (n : ℝ)) * (4 * (n : ℝ)) := by
          gcongr
    have hproduct' : |etaKick n r expansion| * ((n : ℝ) * O * T) *
        (T + (n : ℝ) * O + target.coefficientSum) ≤
        (1 / 50) * (4 * (n : ℝ)) * (4 * (n : ℝ)) := by
      convert hproduct using 1 <;> ring
    unfold postFirstKickHiddenWeightCoordinateUpper
    calc
      T + |etaKick n r expansion| * ((n : ℝ) * O * T) *
          (T + (n : ℝ) * O + target.coefficientSum) ≤
        2 + (1 / 50) * (4 * (n : ℝ)) * (4 * (n : ℝ)) :=
          add_le_add hTcap hproduct'
      _ ≤ (n : ℝ) ^ 2 := by nlinarith [hnreal]
  simpa [r, δ, T, O, expansion] using hcap

theorem postFirstKickHiddenWeightCoordinateUpper_le_coarse
    (target : RealTrigPolynomial) {n r : ℕ} (hn : 2 ≤ n)
    {B A W H expansion : ℝ}
    (hB0 : 0 ≤ B) (hA0 : 0 ≤ A) (hW0 : 0 ≤ W)
    (hr : (r : ℝ) ≤ 2 * n)
    (hB : B ≤ n) (hA : A ≤ n) (hW : W ≤ n) (hH : H ≤ n)
    (hexpansion : |expansion| ≤ n)
    (htarget : target.coefficientSum ≤ n) :
    postFirstKickHiddenWeightCoordinateUpper n r B A W H target expansion ≤
      4 * (n : ℝ) ^ 6 := by
  have hnreal : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hnpos : 0 < (n : ℝ) := by positivity
  have hr0 : 0 ≤ (r : ℝ) := Nat.cast_nonneg r
  have hsqrtr : Real.sqrt (r : ℝ) ≤ (n : ℝ) := by
    rw [Real.sqrt_le_iff]
    constructor
    · positivity
    · nlinarith [sq_nonneg ((n : ℝ) - 1)]
  have heta : |etaKick n r expansion| ≤ (n : ℝ) := by
    unfold etaKick
    rw [abs_div, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _),
      abs_of_pos hnpos]
    apply (div_le_iff₀ hnpos).2
    calc
      Real.sqrt (r : ℝ) * |expansion| ≤ (n : ℝ) * (n : ℝ) :=
        mul_le_mul hsqrtr hexpansion (abs_nonneg _) hnpos.le
      _ = (n : ℝ) * (n : ℝ) := rfl
  have hnAW : (n : ℝ) * A * W ≤ (n : ℝ) ^ 3 := by
    calc
      (n : ℝ) * A * W ≤ (n : ℝ) * (n : ℝ) * (n : ℝ) := by gcongr
      _ = (n : ℝ) ^ 3 := by ring
  have hbracket : B + (n : ℝ) * A + target.coefficientSum ≤
      3 * (n : ℝ) ^ 2 := by
    have : (n : ℝ) * A ≤ (n : ℝ) ^ 2 := by
      simpa only [pow_two] using mul_le_mul_of_nonneg_left hA hnpos.le
    nlinarith [sq_nonneg ((n : ℝ) - 1)]
  unfold postFirstKickHiddenWeightCoordinateUpper
  calc
    H + |etaKick n r expansion| * ((n : ℝ) * A * W) *
        (B + (n : ℝ) * A + target.coefficientSum) ≤
      (n : ℝ) + (n : ℝ) * ((n : ℝ) ^ 3) * (3 * (n : ℝ) ^ 2) := by
        have hbracket0 : 0 ≤ B + (n : ℝ) * A + target.coefficientSum := by
          exact add_nonneg (add_nonneg hB0 (mul_nonneg (Nat.cast_nonneg n) hA0))
            target.coefficientSum_nonneg
        gcongr
    _ ≤ 4 * (n : ℝ) ^ 6 := by
      have hn1 : (1 : ℝ) ≤ n := by linarith
      nlinarith [one_le_pow₀ hn1 (n := 5)]

theorem mixedAnalyticTaylorCoefficientRadii_le_coarse
    (target : RealTrigPolynomial) {n r : ℕ} (hn : 2 ≤ n)
    {B A W H expansion : ℝ}
    (hB0 : 0 ≤ B) (hA0 : 0 ≤ A) (hW0 : 0 ≤ W) (hH0 : 0 ≤ H)
    (hr : (r : ℝ) ≤ 2 * n)
    (hB : B ≤ n) (hA : A ≤ n) (hW : W ≤ n) (hH : H ≤ n)
    (hexpansion : |expansion| ≤ n)
    (htarget : target.coefficientSum ≤ n) :
    initializationPostFirstKickAnalyticTaylorCoefficientRadius
        n r B A W H target expansion ≤ 16 * (n : ℝ) ^ 8 ∧
      initializationInitialAnalyticTaylorCoefficientRadius n r H ≤
        16 * (n : ℝ) ^ 8 := by
  let P := postFirstKickHiddenWeightCoordinateUpper n r B A W H target expansion
  have hnreal : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hnpos : 0 < (n : ℝ) := by positivity
  have hn1 : (1 : ℝ) ≤ n := by linarith
  have hP0 : 0 ≤ P := postFirstKickHiddenWeightCoordinateUpper_nonneg
    n r B A W H target expansion hB0 hA0 hW0 hH0
  have hP : P ≤ 4 * (n : ℝ) ^ 6 :=
    postFirstKickHiddenWeightCoordinateUpper_le_coarse target hn hB0 hA0 hW0
      hr hB hA hW hH hexpansion htarget
  have hsqrtn : Real.sqrt (n : ℝ) ≤ (n : ℝ) := by
    rw [Real.sqrt_le_iff]
    constructor
    · positivity
    · nlinarith [sq_nonneg ((n : ℝ) - 1)]
  have hsqrtNew : Real.sqrt ((n : ℝ) * (r : ℝ) * P ^ 2) ≤
      6 * (n : ℝ) ^ 7 := by
    rw [Real.sqrt_le_iff]
    constructor
    · positivity
    · have hP2 : P ^ 2 ≤ (4 * (n : ℝ) ^ 6) ^ 2 :=
        (sq_le_sq₀ hP0 (by positivity)).2 hP
      calc
        (n : ℝ) * (r : ℝ) * P ^ 2 ≤
            (n : ℝ) * (2 * (n : ℝ)) * (4 * (n : ℝ) ^ 6) ^ 2 := by
          gcongr
        _ ≤ (6 * (n : ℝ) ^ 7) ^ 2 := by
          nlinarith [one_le_pow₀ hn1 (n := 14)]
  have hsqrtOld : Real.sqrt ((n : ℝ) * (r : ℝ) * H ^ 2) ≤
      2 * (n : ℝ) ^ 2 := by
    rw [Real.sqrt_le_iff]
    constructor
    · positivity
    · have hH2 : H ^ 2 ≤ (n : ℝ) ^ 2 := (sq_le_sq₀ hH0 hnpos.le).2 hH
      calc
        (n : ℝ) * (r : ℝ) * H ^ 2 ≤
            (n : ℝ) * (2 * (n : ℝ)) * (n : ℝ) ^ 2 := by gcongr
        _ ≤ (2 * (n : ℝ) ^ 2) ^ 2 := by
          nlinarith [pow_nonneg (show (0 : ℝ) ≤ n by positivity) 4]
  constructor
  · unfold initializationPostFirstKickAnalyticTaylorCoefficientRadius
    apply max_le
    · calc
        ((n : ℝ) + 1) * P ≤ (2 * (n : ℝ)) * (4 * (n : ℝ) ^ 6) := by
          gcongr <;> linarith
        _ ≤ 16 * (n : ℝ) ^ 8 := by
          have hpow7 : 0 ≤ (n : ℝ) ^ 7 := pow_nonneg (Nat.cast_nonneg n) _
          have := mul_le_mul_of_nonneg_left hn1 hpow7
          nlinarith
    · calc
        Real.sqrt (n : ℝ) * Real.sqrt ((n : ℝ) * (r : ℝ) * P ^ 2) ≤
            (n : ℝ) * (6 * (n : ℝ) ^ 7) :=
          mul_le_mul hsqrtn hsqrtNew (Real.sqrt_nonneg _) hnpos.le
        _ ≤ 16 * (n : ℝ) ^ 8 := by
          nlinarith [pow_nonneg (show (0 : ℝ) ≤ n by positivity) 8]
  · unfold initializationInitialAnalyticTaylorCoefficientRadius
    apply max_le
    · calc
        ((n : ℝ) + 1) * H ≤ (2 * (n : ℝ)) * (n : ℝ) := by
          gcongr <;> linarith
        _ ≤ 16 * (n : ℝ) ^ 8 := by
          nlinarith [one_le_pow₀ hn1 (n := 6)]
    · calc
        Real.sqrt (n : ℝ) * Real.sqrt ((n : ℝ) * (r : ℝ) * H ^ 2) ≤
            (n : ℝ) * (2 * (n : ℝ) ^ 2) :=
          mul_le_mul hsqrtn hsqrtOld (Real.sqrt_nonneg _) hnpos.le
        _ ≤ 16 * (n : ℝ) ^ 8 := by
          nlinarith [one_le_pow₀ hn1 (n := 5)]

theorem analyticTaylorDerivativeSeries_eq (d : ℕ) :
    (∑ k ∈ Finset.range (d + 1),
        (k : ℝ) * (2 : ℝ) ^ (k - 1) / k.factorial) =
      ∑ j ∈ Finset.range d, (2 : ℝ) ^ j / j.factorial := by
  induction d with
  | zero => simp
  | succ d ih =>
      rw [show d + 1 + 1 = (d + 1) + 1 by omega,
        Finset.sum_range_succ, ih, Finset.sum_range_succ]
      rw [Nat.factorial_succ]
      push_cast
      field_simp

theorem analyticTaylorValueSeries_le_exp_two (d : ℕ) :
    (∑ k ∈ Finset.range (d + 1), (2 : ℝ) ^ k / k.factorial) ≤ Real.exp 2 :=
  Real.sum_le_exp_of_nonneg (by norm_num) (d + 1)

theorem analyticTaylorDerivativeSeries_le_two_exp_two (d : ℕ) :
    (∑ k ∈ Finset.range (d + 1),
        (k : ℝ) * (2 : ℝ) ^ (k - 1) / k.factorial) ≤ 2 * Real.exp 2 := by
  rw [analyticTaylorDerivativeSeries_eq]
  have h := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 2) d
  nlinarith [Real.exp_pos 2]

theorem analyticCurveNetTaylorDegree_two_pow_le
    (A n : ℕ) (hA : 1 ≤ A) (hn : 2 ≤ n)
    (hell : 20 * (A : ℝ) * Real.log 2 ≤ Real.log (Real.log n))
    (hlog : 4 * Real.log 2 ≤ Real.log n) :
    (2 : ℝ) ^ (analyticCurveNetTaylorDegree A n + 1) ≤ n := by
  let t : ℝ := 10 * (A : ℝ) * Real.log n / Real.log (Real.log n)
  let d := analyticCurveNetTaylorDegree A n
  have hlogn : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast hn)
  have hlogtwo : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hellpos : 0 < Real.log (Real.log (n : ℝ)) := by
    have hAreal : (1 : ℝ) ≤ A := by exact_mod_cast hA
    nlinarith [mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 20)
      (zero_le_one.trans hAreal))
      hlogtwo.le]
  have ht0 : 0 ≤ t := by dsimp only [t]; positivity
  have hd : (d : ℝ) ≤ t + 1 := Nat.ceil_lt_add_one ht0 |>.le
  have htlog : t * Real.log 2 ≤ Real.log n / 2 := by
    dsimp only [t]
    rw [div_mul_eq_mul_div]
    apply (div_le_iff₀ hellpos).2
    have := mul_le_mul_of_nonneg_right hell hlogn.le
    nlinarith
  have hdlog : ((d + 1 : ℕ) : ℝ) * Real.log 2 ≤ Real.log n := by
    push_cast
    nlinarith
  calc
    (2 : ℝ) ^ (d + 1) = Real.exp (((d + 1 : ℕ) : ℝ) * Real.log 2) := by
      rw [Real.exp_nat_mul, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
    _ ≤ Real.exp (Real.log n) := Real.exp_le_exp.mpr hdlog
    _ = n := Real.exp_log (by positivity)

theorem eventually_analyticCurveNetTaylorDegree_two_pow_le (A : ℕ) (hA : 1 ≤ A) :
    ∀ᶠ n : ℕ in atTop,
      (2 : ℝ) ^ (analyticCurveNetTaylorDegree A n + 1) ≤ n := by
  have hlog : Tendsto (fun n : ℕ ↦ Real.log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hloglog : Tendsto (fun n : ℕ ↦ Real.log (Real.log (n : ℝ)))
      atTop atTop := Real.tendsto_log_atTop.comp hlog
  filter_upwards [eventually_ge_atTop 2,
    hloglog.eventually (eventually_ge_atTop (20 * (A : ℝ) * Real.log 2)),
    hlog.eventually (eventually_ge_atTop (4 * Real.log 2))] with n hn hell hlogn
  exact analyticCurveNetTaylorDegree_two_pow_le A n hA hn hell hlogn

theorem eventually_analyticCurveNetCalibrationReady (A N₀ : ℕ) (hA : 1 ≤ A) :
    ∀ᶠ n : ℕ in atTop, AnalyticCurveNetCalibrationReady A N₀ n := by
  have hlog : Tendsto (fun n : ℕ ↦ Real.log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hloglog : Tendsto (fun n : ℕ ↦ Real.log (Real.log (n : ℝ)))
      atTop atTop := Real.tendsto_log_atTop.comp hlog
  have hsmall :=
    (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < (1 : ℝ) / 2)).comp_tendsto hlog
  filter_upwards [eventually_ge_atTop 2,
    hlog.eventually (eventually_ge_atTop 1),
    hloglog.eventually (eventually_ge_atTop (max 12 (N₀ + 1 : ℝ))),
    hsmall.eventuallyLE] with n hn hlogone hlarge hsmall
  have hll0 : 0 ≤ Real.log (Real.log (n : ℝ)) := by
    exact (by norm_num : (0 : ℝ) ≤ 12).trans
      ((le_max_left 12 (N₀ + 1 : ℝ)).trans hlarge)
  have hlog0 : 0 ≤ Real.log (n : ℝ) := zero_le_one.trans hlogone
  have hsqrt : Real.log (Real.log (n : ℝ)) ≤
      Real.sqrt (Real.log (n : ℝ)) := by
    calc
      Real.log (Real.log (n : ℝ)) = |Real.log (Real.log (n : ℝ))| :=
        (abs_of_nonneg hll0).symm
      _ ≤ |Real.log (n : ℝ) ^ ((1 : ℝ) / 2)| := by
        simpa only [Function.comp_apply, Real.norm_eq_abs] using hsmall
      _ = Real.sqrt (Real.log (n : ℝ)) := by
        rw [abs_of_nonneg (Real.rpow_nonneg hlog0 _), Real.sqrt_eq_rpow]
  have hsquare : (Real.log (Real.log (n : ℝ))) ^ 2 ≤ Real.log (n : ℝ) := by
    nlinarith [Real.sq_sqrt hlog0]
  apply analyticCurveNetCalibrationReady_of_explicit hA hn
  · exact (le_max_left 12 (N₀ + 1 : ℝ)).trans hlarge
  · exact hsquare
  · exact (le_max_right 12 (N₀ + 1 : ℝ)).trans hlarge

theorem postKickMixedAnalyticCurveCommonBounds_le_coarse
    (target : RealTrigPolynomial) {n r d L : ℕ} (hn : 2 ≤ n) (hL : 0 < L)
    {B A W H expansion : ℝ}
    (hB0 : 0 ≤ B) (hA0 : 0 ≤ A) (hW0 : 0 ≤ W) (hH0 : 0 ≤ H)
    (hr : (r : ℝ) ≤ 2 * n)
    (hB : B ≤ n) (hA : A ≤ n) (hW : W ≤ n) (hH : H ≤ n)
    (hexpansion : |expansion| ≤ n) (htarget : target.coefficientSum ≤ n)
    (hexp : Real.exp 2 ≤ n) (hlarge : 100 ≤ (n : ℝ) ^ 3) :
    let step := postKickMixedAnalyticCurveCanonicalStep
      target n r L B A W H expansion
    postKickMixedAnalyticCurveCommonEnvelope
        target n r d L B A W H step expansion ≤ (n : ℝ) ^ 12 ∧
      postKickMixedAnalyticCurveCommonLipschitz
        target n r d L B A W H step expansion ≤ (n : ℝ) ^ 12 := by
  dsimp only
  let P := postFirstKickHiddenWeightCoordinateUpper n r B A W H target expansion
  let Rnew := initializationPostFirstKickAnalyticTaylorCoefficientRadius
    n r B A W H target expansion
  let Rold := initializationInitialAnalyticTaylorCoefficientRadius n r H
  let Rmax := max Rnew Rold
  let step := postKickMixedAnalyticCurveCanonicalStep target n r L B A W H expansion
  have hn0 : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have hP0 : 0 ≤ P := postFirstKickHiddenWeightCoordinateUpper_nonneg
    n r B A W H target expansion hB0 hA0 hW0 hH0
  have hP : P ≤ 4 * (n : ℝ) ^ 6 :=
    postFirstKickHiddenWeightCoordinateUpper_le_coarse target hn hB0 hA0 hW0
      hr hB hA hW hH hexpansion htarget
  obtain ⟨hRnew, hRold⟩ := mixedAnalyticTaylorCoefficientRadii_le_coarse
    target hn hB0 hA0 hW0 hH0 hr hB hA hW hH hexpansion htarget
  have hRmax : Rmax ≤ 16 * (n : ℝ) ^ 8 := max_le hRnew hRold
  have hRnew0 : 0 ≤ Rnew := by
    unfold Rnew initializationPostFirstKickAnalyticTaylorCoefficientRadius
    exact le_max_of_le_left (mul_nonneg (by positivity) hP0)
  have hRold0 : 0 ≤ Rold := by
    unfold Rold initializationInitialAnalyticTaylorCoefficientRadius
    exact le_max_of_le_left (mul_nonneg (by positivity) hH0)
  have hRmax0 : 0 ≤ Rmax := le_max_of_le_left hRnew0
  have hstepL : step * L = 2 * Rmax + 1 := by
    have hLreal : (L : ℝ) ≠ 0 := by exact_mod_cast hL.ne'
    unfold step postKickMixedAnalyticCurveCanonicalStep Rmax Rnew Rold
    rw [div_mul_cancel₀ _ hLreal]
  have hn_le_n9 : (n : ℝ) ≤ (n : ℝ) ^ 9 := by
    calc
      (n : ℝ) = (n : ℝ) * 1 := by ring
      _ ≤ (n : ℝ) * (n : ℝ) ^ 8 := by
        gcongr
        exact one_le_pow₀ hn1
      _ = (n : ℝ) ^ 9 := by ring
  have h100n9 : 100 * (n : ℝ) ^ 9 ≤ (n : ℝ) ^ 12 := by
    calc
      100 * (n : ℝ) ^ 9 ≤ (n : ℝ) ^ 3 * (n : ℝ) ^ 9 := by gcongr
      _ = (n : ℝ) ^ 12 := by ring
  have hgrid (R : ℝ) (hR0 : 0 ≤ R) (hR : R ≤ Rmax) :
      postKickAnalyticCurveGridEnvelope r d L R step ≤ (n : ℝ) ^ 12 := by
    unfold postKickAnalyticCurveGridEnvelope
    have hsum := analyticTaylorValueSeries_le_exp_two d
    have harg : R + step * L ≤ 48 * (n : ℝ) ^ 8 + 1 := by
      rw [hstepL]
      nlinarith
    have harg0 : 0 ≤ R + step * L := by rw [hstepL]; nlinarith
    calc
      _ ≤ Real.exp 2 * (R + step * L) :=
        mul_le_mul hsum (le_refl _) harg0 (by positivity)
      _ ≤ (n : ℝ) * (48 * (n : ℝ) ^ 8 + 1) :=
        mul_le_mul hexp harg (by positivity) hn0
      _ ≤ 49 * (n : ℝ) ^ 9 := by
        nlinarith [mul_le_mul_of_nonneg_left hn_le_n9 hn0]
      _ ≤ (n : ℝ) ^ 12 := by linarith
  have hlip (R : ℝ) (hR0 : 0 ≤ R) (hR : R ≤ Rmax) :
      postKickAnalyticCurveGridLipschitz r d L R step ≤ (n : ℝ) ^ 12 := by
    unfold postKickAnalyticCurveGridLipschitz
    have hsum := analyticTaylorDerivativeSeries_le_two_exp_two d
    have harg : R + step * L ≤ 48 * (n : ℝ) ^ 8 + 1 := by
      rw [hstepL]
      nlinarith
    have harg0 : 0 ≤ R + step * L := by rw [hstepL]; nlinarith
    calc
      _ ≤ (2 * Real.exp 2) * (R + step * L) :=
        mul_le_mul hsum (le_refl _) harg0 (by positivity)
      _ ≤ (2 * (n : ℝ)) * (48 * (n : ℝ) ^ 8 + 1) := by
        apply mul_le_mul (mul_le_mul_of_nonneg_left hexp (by norm_num)) harg
          (by positivity) (by positivity)
      _ ≤ 98 * (n : ℝ) ^ 9 := by
        nlinarith [mul_le_mul_of_nonneg_left hn_le_n9 (by norm_num : (0 : ℝ) ≤ 2)]
      _ ≤ (n : ℝ) ^ 12 := by linarith
  constructor
  · unfold postKickMixedAnalyticCurveCommonEnvelope
    apply max_le
    · calc
        ((n : ℝ) + 1) * P ≤ (2 * (n : ℝ)) * (4 * (n : ℝ) ^ 6) := by
          gcongr <;> linarith
        _ ≤ (n : ℝ) ^ 12 := by
          have : 8 * (n : ℝ) ^ 7 ≤ 100 * (n : ℝ) ^ 9 := by
            nlinarith [one_le_pow₀ hn1 (n := 2), pow_nonneg hn0 7]
          nlinarith
    · apply max_le
      · have : ((n : ℝ) + 1) * H ≤ 2 * (n : ℝ) ^ 2 := by
          calc
            _ ≤ (2 * (n : ℝ)) * (n : ℝ) := by gcongr <;> linarith
            _ = _ := by ring
        nlinarith [one_le_pow₀ hn1 (n := 7), pow_nonneg hn0 2]
      · exact max_le (hgrid Rnew hRnew0 (le_max_left _ _))
          (hgrid Rold hRold0 (le_max_right _ _))
  · unfold postKickMixedAnalyticCurveCommonLipschitz
    exact max_le (hlip Rnew hRnew0 (le_max_left _ _))
      (hlip Rold hRold0 (le_max_right _ _))

/-- Final purely polynomial assembly used after the Taylor and coefficient
quantization estimates.  The `n²⁵` source mesh leaves thirteen powers after
the common Lipschitz bound, while the outer common factor spends twelve. -/
theorem mixedAnalyticCurvePassoff_le_renewalAccuracy_of_bounds
    {n : ℕ} (hn : 2 ≤ n) {rowEnvelope commonEnvelope commonLipschitz error : ℝ}
    (hrow : 0 ≤ rowEnvelope) (hcommon : 0 ≤ commonEnvelope)
    (hlip0 : 0 ≤ commonLipschitz) (herror0 : 0 ≤ error)
    (hfactor : rowEnvelope + commonEnvelope / 3 ≤ 2 * (n : ℝ) ^ 12)
    (hlip : commonLipschitz ≤ (n : ℝ) ^ 12)
    (herror : error ≤ 1 / (n : ℝ) ^ 25)
    (hwidth : 20 / (n : ℝ) ≤ postKickMixedRenewalHoeffdingAccuracy n) :
    (rowEnvelope + commonEnvelope / 3) *
        (2 * error + commonLipschitz * (4 / ((n ^ 25 - 1 : ℕ) : ℝ))) ≤
      postKickMixedRenewalHoeffdingAccuracy n := by
  have hnpos : 0 < (n : ℝ) := by positivity
  have hpowpos : 0 < (n : ℝ) ^ 25 := pow_pos hnpos _
  have hpowone : (1 : ℝ) ≤ (n : ℝ) ^ 25 := one_le_pow₀ (by
    exact_mod_cast (show 1 ≤ n by omega))
  have hcast : ((n ^ 25 - 1 : ℕ) : ℝ) = (n : ℝ) ^ 25 - 1 := by
    rw [Nat.cast_sub (by exact_mod_cast hpowone), Nat.cast_pow]
    norm_num
  have hNlower : (n : ℝ) ^ 25 / 2 ≤ ((n ^ 25 - 1 : ℕ) : ℝ) := by
    rw [hcast]
    have hpowtwo : (2 : ℝ) ≤ (n : ℝ) ^ 25 := by
      have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
      exact hn2.trans (le_self_pow₀ (by exact_mod_cast (show 1 ≤ n by omega)) (by omega))
    linarith
  have hNpos : 0 < ((n ^ 25 - 1 : ℕ) : ℝ) := by
    exact (div_pos hpowpos (by norm_num)).trans_le hNlower
  have hmesh : 4 / ((n ^ 25 - 1 : ℕ) : ℝ) ≤ 8 / (n : ℝ) ^ 25 := by
    apply (div_le_div_iff₀ hNpos hpowpos).2
    nlinarith
  have hinside :
      2 * error + commonLipschitz * (4 / ((n ^ 25 - 1 : ℕ) : ℝ)) ≤
        10 / (n : ℝ) ^ 13 := by
    have hsource : commonLipschitz * (4 / ((n ^ 25 - 1 : ℕ) : ℝ)) ≤
        8 / (n : ℝ) ^ 13 := by
      calc
        _ ≤ (n : ℝ) ^ 12 * (8 / (n : ℝ) ^ 25) :=
          mul_le_mul hlip hmesh (by positivity) (pow_nonneg (Nat.cast_nonneg n) _)
        _ = 8 / (n : ℝ) ^ 13 := by field_simp
    have htail : 2 * error ≤ 2 / (n : ℝ) ^ 13 := by
      have hp13pos : 0 < (n : ℝ) ^ 13 := pow_pos hnpos _
      have hp : (n : ℝ) ^ 13 ≤ (n : ℝ) ^ 25 := by
        rw [show (n : ℝ) ^ 25 = (n : ℝ) ^ 13 * (n : ℝ) ^ 12 by ring]
        exact le_mul_of_one_le_right (pow_nonneg hnpos.le _) (one_le_pow₀
          (by exact_mod_cast (show 1 ≤ n by omega)) (n := 12))
      have hinv : 1 / (n : ℝ) ^ 25 ≤ 1 / (n : ℝ) ^ 13 :=
        one_div_le_one_div_of_le hp13pos hp
      calc
        2 * error ≤ 2 * (1 / (n : ℝ) ^ 25) := by gcongr
        _ ≤ 2 * (1 / (n : ℝ) ^ 13) := mul_le_mul_of_nonneg_left hinv (by norm_num)
        _ = 2 / (n : ℝ) ^ 13 := by ring
    calc
      _ ≤ 2 / (n : ℝ) ^ 13 + 8 / (n : ℝ) ^ 13 := add_le_add htail hsource
      _ = 10 / (n : ℝ) ^ 13 := by ring
  have hinside0 :
      0 ≤ 2 * error + commonLipschitz * (4 / ((n ^ 25 - 1 : ℕ) : ℝ)) := by
    positivity
  calc
    _ ≤ (2 * (n : ℝ) ^ 12) * (10 / (n : ℝ) ^ 13) :=
      mul_le_mul hfactor hinside hinside0 (by positivity)
    _ = 20 / (n : ℝ) := by field_simp; norm_num
    _ ≤ _ := hwidth

theorem eventually_twenty_div_width_le_renewalAccuracy :
    ∀ᶠ n : ℕ in atTop,
      20 / (n : ℝ) ≤ postKickMixedRenewalHoeffdingAccuracy n := by
  have hgrow : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ ((3 : ℝ) / 5)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < (3 : ℝ) / 5)).comp
      tendsto_natCast_atTop_atTop
  filter_upwards [eventually_gt_atTop 0,
    hgrow.eventually (eventually_ge_atTop 20)] with n hn hgrow
  have hnpos : 0 < (n : ℝ) := by exact_mod_cast hn
  unfold postKickMixedRenewalHoeffdingAccuracy
  apply (div_le_iff₀ hnpos).2
  calc
    20 ≤ (n : ℝ) ^ ((3 : ℝ) / 5) := hgrow
    _ = (n : ℝ) ^ (-(2 : ℝ) / 5) * (n : ℝ) := by
      symm
      calc
        (n : ℝ) ^ (-(2 : ℝ) / 5) * (n : ℝ) =
            (n : ℝ) ^ (-(2 : ℝ) / 5) * (n : ℝ) ^ (1 : ℝ) := by
              rw [Real.rpow_one]
        _ = (n : ℝ) ^ (-(2 : ℝ) / 5 + 1) := by rw [Real.rpow_add hnpos]
        _ = (n : ℝ) ^ ((3 : ℝ) / 5) := by norm_num

/-- The deterministic Taylor and coefficient-grid errors fit inside the
`n⁻²⁵` pass-off radius.  The deliberately generous exponents isolate the
only asymptotic ingredients: factorial domination, `2^(d+1) ≤ n`, and the
canonical `n⁴⁰` coefficient grid. -/
theorem postKickMixedAnalyticCurveCommonApproximationError_le_meshRadius
    (target : RealTrigPolynomial) (Dnet : ℕ) {n r : ℕ} (hn : 2 ≤ n)
    {B A W H expansion : ℝ}
    (hB0 : 0 ≤ B) (hA0 : 0 ≤ A) (hW0 : 0 ≤ W) (hH0 : 0 ≤ H)
    (hr : (r : ℝ) ≤ 2 * n)
    (hB : B ≤ n) (hA : A ≤ n) (hW : W ≤ n) (hH : H ≤ n)
    (hexpansion : |expansion| ≤ n) (htarget : target.coefficientSum ≤ n)
    (hready : AnalyticCurveNetCalibrationReady (41 + Dnet) 1 n)
    (htwo : (2 : ℝ) ^ (analyticCurveNetTaylorDegree (41 + Dnet) n + 1) ≤ n)
    (hexptwo : Real.exp 2 ≤ n) (hlarge : 280 ≤ (n : ℝ) ^ 4) :
    let d := analyticCurveNetTaylorDegree (41 + Dnet) n
    let L := analyticCurveNetPolynomialGridParameter 40 n
    let step := postKickMixedAnalyticCurveCanonicalStep
      target n r L B A W H expansion
    postKickMixedAnalyticCurveCommonApproximationError
      target n r d B A W H step expansion ≤ 1 / (n : ℝ) ^ 25 := by
  dsimp only
  let d := analyticCurveNetTaylorDegree (41 + Dnet) n
  let L := analyticCurveNetPolynomialGridParameter 40 n
  let P := postFirstKickHiddenWeightCoordinateUpper n r B A W H target expansion
  let Rnew := initializationPostFirstKickAnalyticTaylorCoefficientRadius
    n r B A W H target expansion
  let Rold := initializationInitialAnalyticTaylorCoefficientRadius n r H
  let Rmax := max Rnew Rold
  let step := postKickMixedAnalyticCurveCanonicalStep target n r L B A W H expansion
  have hnpos : 0 < (n : ℝ) := by positivity
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have hP0 : 0 ≤ P := postFirstKickHiddenWeightCoordinateUpper_nonneg
    n r B A W H target expansion hB0 hA0 hW0 hH0
  obtain ⟨hRnew, hRold⟩ := mixedAnalyticTaylorCoefficientRadii_le_coarse
    target hn hB0 hA0 hW0 hH0 hr hB hA hW hH hexpansion htarget
  have hRnew0 : 0 ≤ Rnew := by
    unfold Rnew initializationPostFirstKickAnalyticTaylorCoefficientRadius
    exact le_max_of_le_left (mul_nonneg (by positivity) hP0)
  have hRold0 : 0 ≤ Rold := by
    unfold Rold initializationInitialAnalyticTaylorCoefficientRadius
    exact le_max_of_le_left (mul_nonneg (by positivity) hH0)
  have hRmax : Rmax ≤ 16 * (n : ℝ) ^ 8 := max_le hRnew hRold
  have hRmax0 : 0 ≤ Rmax := le_max_of_le_left hRnew0
  have hL : 0 < L := analyticCurveNetPolynomialGridParameter_pos (by norm_num) hn
  have hLcast : (L : ℝ) = (n : ℝ) ^ 40 - 1 := by
    have hone : 1 ≤ n ^ 40 := one_le_pow₀ (by omega)
    change ((n ^ 40 - 1 : ℕ) : ℝ) = (n : ℝ) ^ 40 - 1
    rw [Nat.cast_sub hone]
    norm_num
  have hLlower : (n : ℝ) ^ 40 / 2 ≤ L := by
    rw [hLcast]
    have hpowtwo : (2 : ℝ) ≤ (n : ℝ) ^ 40 := by
      have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
      exact hn2.trans (le_self_pow₀ hn1 (by omega))
    linarith
  have hLpos : 0 < (L : ℝ) := by exact_mod_cast hL
  have hstep : step ≤ 66 / (n : ℝ) ^ 32 := by
    change (2 * Rmax + 1) / (L : ℝ) ≤ 66 / (n : ℝ) ^ 32
    apply (div_le_iff₀ hLpos).2
    have hpowpos : 0 < (n : ℝ) ^ 40 := pow_pos hnpos _
    have hratio : (66 / (n : ℝ) ^ 32) * ((n : ℝ) ^ 40 / 2) =
        33 * (n : ℝ) ^ 8 := by field_simp; ring
    calc
      2 * max
          (initializationPostFirstKickAnalyticTaylorCoefficientRadius
            n r B A W H target expansion)
          (initializationInitialAnalyticTaylorCoefficientRadius n r H) + 1 ≤
          33 * (n : ℝ) ^ 8 := by
            change 2 * Rmax + 1 ≤ _
            nlinarith [one_le_pow₀ hn1 (n := 8)]
      _ = (66 / (n : ℝ) ^ 32) * ((n : ℝ) ^ 40 / 2) := hratio.symm
      _ ≤ (66 / (n : ℝ) ^ 32) * (L : ℝ) := by gcongr
  have hd1 : 1 ≤ d := by
    have hrdy : 2 * ((1 + 1 : ℕ) : ℝ) ≤
        10 * ((41 + Dnet : ℕ) : ℝ) * Real.log n /
          Real.log (Real.log n) := by
      simpa only [AnalyticCurveNetCalibrationReady, Nat.cast_add, Nat.cast_one] using hready.1
    have hceil := Nat.le_ceil
      (10 * ((41 + Dnet : ℕ) : ℝ) * Real.log n / Real.log (Real.log n))
    have hdreal : (1 : ℝ) ≤ (d : ℝ) := by
      calc
        (1 : ℝ) ≤ 10 * ((41 + Dnet : ℕ) : ℝ) * Real.log n /
            Real.log (Real.log n) := by linarith
        _ ≤ (d : ℝ) := by
          simpa only [d, analyticCurveNetTaylorDegree] using hceil
    exact_mod_cast hdreal
  have hfacRem : (2 * (n : ℝ) ^ 9) / (d.factorial : ℝ) ≤
      1 / (n : ℝ) ^ 32 := by
    have hready' : AnalyticCurveNetCalibrationReady
        (8 + 30 + 1 + Dnet + 2) 1 n := by
      simpa only [show 8 + 30 + 1 + Dnet + 2 = 41 + Dnet by omega] using hready
    have h := analyticCurveNetTaylorDegree_remainder_le 8 30 1 Dnet n hn hready'
    simpa only [show 8 + 30 + 1 + Dnet + 2 = 41 + Dnet by omega,
      show 8 + 1 = 9 by omega, show 30 + 2 = 32 by omega,
      Nat.sub_add_cancel hd1, d] using h
  have hTaylorRatio : (2 : ℝ) ^ (d + 1) / (d.factorial : ℝ) ≤
      1 / (2 * (n : ℝ) ^ 40) := by
    have hfacpos : 0 < (d.factorial : ℝ) := by positivity
    calc
      (2 : ℝ) ^ (d + 1) / (d.factorial : ℝ) ≤
          (n : ℝ) / (d.factorial : ℝ) :=
            div_le_div_of_nonneg_right htwo hfacpos.le
      _ = ((n : ℝ) / (2 * (n : ℝ) ^ 9)) *
          ((2 * (n : ℝ) ^ 9) / (d.factorial : ℝ)) := by
            field_simp [hnpos.ne', hfacpos.ne']
      _ ≤ ((n : ℝ) / (2 * (n : ℝ) ^ 9)) *
          (1 / (n : ℝ) ^ 32) := by gcongr
      _ = 1 / (2 * (n : ℝ) ^ 40) := by field_simp
  have hsqrtr : Real.sqrt (r : ℝ) ≤ n := by
    rw [Real.sqrt_le_iff]
    constructor
    · positivity
    · nlinarith [sq_nonneg ((n : ℝ) - 2)]
  have hdcast : ((d + 1 : ℕ) : ℝ) ≤ n := by
    have hnat : ∀ m : ℕ, m ≤ 2 ^ m := by
      intro m
      induction m with
      | zero => simp
      | succ m ih =>
          calc
            m + 1 ≤ 2 ^ m + 1 := Nat.add_le_add_right ih 1
            _ ≤ 2 ^ m + 2 ^ m := Nat.add_le_add_left Nat.one_le_two_pow _
            _ = 2 ^ (m + 1) := by rw [Nat.pow_succ]; omega
    have hdpow : ((d + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ (d + 1) := by
      exact_mod_cast hnat (d + 1)
    exact hdpow.trans htwo
  have hsqrtrd : Real.sqrt ((r * (d + 1) : ℕ) : ℝ) ≤ 2 * n := by
    rw [Real.sqrt_le_iff]
    constructor
    · positivity
    · push_cast
      calc
        (r : ℝ) * ((d : ℝ) + 1) ≤ (2 * (n : ℝ)) * (n : ℝ) := by
          exact mul_le_mul hr (by simpa using hdcast) (by positivity) (by positivity)
        _ ≤ (2 * (n : ℝ)) ^ 2 := by nlinarith
  have hsum : (∑ k ∈ Finset.range (d + 1),
      (2 : ℝ) ^ k / k.factorial) ≤ n :=
    (analyticTaylorValueSeries_le_exp_two d).trans hexptwo
  have herror (Q R : ℝ) (hQ0 : 0 ≤ Q)
      (hR : Real.sqrt (n : ℝ) * Real.sqrt ((n : ℝ) * (r : ℝ) * Q ^ 2) ≤ R)
      (hRbound : R ≤ 16 * (n : ℝ) ^ 8) :
      postKickAnalyticCurveGridApproximationError n r d Q step ≤
        8 / (n : ℝ) ^ 32 + 132 / (n : ℝ) ^ 29 := by
    unfold postKickAnalyticCurveGridApproximationError
    have hstep0 : 0 ≤ step := (postKickMixedAnalyticCurveCanonicalStep_pos
      target hB0 hA0 hW0 hH0 hL).le
    calc
      _ = (Real.sqrt (n : ℝ) * Real.sqrt ((n : ℝ) * (r : ℝ) * Q ^ 2)) *
          ((2 : ℝ) ^ (d + 1) / (d.factorial : ℝ)) +
          (∑ k ∈ Finset.range (d + 1), (2 : ℝ) ^ k / k.factorial) *
            (Real.sqrt r * (Real.sqrt (r * (d + 1) : ℕ) * step)) := by ring
      _ ≤ (16 * (n : ℝ) ^ 8) * (1 / (2 * (n : ℝ) ^ 40)) +
          (n : ℝ) * ((n : ℝ) * ((2 * (n : ℝ)) *
            (66 / (n : ℝ) ^ 32))) := by
              apply add_le_add
              · exact mul_le_mul (hR.trans hRbound) hTaylorRatio
                  (by positivity) (by positivity)
              · gcongr
      _ = 8 / (n : ℝ) ^ 32 + 132 / (n : ℝ) ^ 29 := by
        field_simp [hnpos.ne']
        ring
  have hnewError : postKickAnalyticCurveGridApproximationError n r d P step ≤
      8 / (n : ℝ) ^ 32 + 132 / (n : ℝ) ^ 29 := by
    exact herror P Rnew hP0 (by
      unfold Rnew initializationPostFirstKickAnalyticTaylorCoefficientRadius
      exact le_max_right _ _) hRnew
  have holdError : postKickAnalyticCurveGridApproximationError n r d H step ≤
      8 / (n : ℝ) ^ 32 + 132 / (n : ℝ) ^ 29 := by
    exact herror H Rold hH0 (by
      unfold Rold initializationInitialAnalyticTaylorCoefficientRadius
      exact le_max_right _ _) hRold
  unfold postKickMixedAnalyticCurveCommonApproximationError
  apply (max_le hnewError holdError).trans
  field_simp [hnpos.ne']
  nlinarith [hlarge, one_le_pow₀ hn1 (n := 3)]

/-- Final deterministic pass-off at the manuscript renewal accuracy.  This
packages the common envelope/Lipschitz ledger with the preceding `n⁻²⁵`
Taylor-grid radius. -/
theorem postKickMixedAnalyticCurvePassoff_le_renewalAccuracy
    (target : RealTrigPolynomial) (Dnet : ℕ) {n r : ℕ} (hn : 2 ≤ n)
    {B A W H expansion : ℝ}
    (hB0 : 0 ≤ B) (hA0 : 0 ≤ A) (hW0 : 0 ≤ W) (hH0 : 0 ≤ H)
    (hr : (r : ℝ) ≤ 2 * n)
    (hB : B ≤ n) (hA : A ≤ n) (hW : W ≤ n) (hH : H ≤ n)
    (hexpansion : |expansion| ≤ n) (htarget : target.coefficientSum ≤ n)
    (hready : AnalyticCurveNetCalibrationReady (41 + Dnet) 1 n)
    (htwo : (2 : ℝ) ^ (analyticCurveNetTaylorDegree (41 + Dnet) n + 1) ≤ n)
    (hexptwo : Real.exp 2 ≤ n) (hlarge : 280 ≤ (n : ℝ) ^ 4)
    (hwidth : 20 / (n : ℝ) ≤ postKickMixedRenewalHoeffdingAccuracy n) :
    let d := analyticCurveNetTaylorDegree (41 + Dnet) n
    let L := analyticCurveNetPolynomialGridParameter 40 n
    let step := postKickMixedAnalyticCurveCanonicalStep
      target n r L B A W H expansion
    ((r : ℝ) * W + postKickMixedAnalyticCurveCommonEnvelope
        target n r d L B A W H step expansion / 3) *
      (2 * postKickMixedAnalyticCurveCommonApproximationError
          target n r d B A W H step expansion +
        postKickMixedAnalyticCurveCommonLipschitz
          target n r d L B A W H step expansion *
            (4 / ((n ^ 25 - 1 : ℕ) : ℝ))) ≤
      postKickMixedRenewalHoeffdingAccuracy n := by
  dsimp only
  let d := analyticCurveNetTaylorDegree (41 + Dnet) n
  let L := analyticCurveNetPolynomialGridParameter 40 n
  let step := postKickMixedAnalyticCurveCanonicalStep target n r L B A W H expansion
  let C := postKickMixedAnalyticCurveCommonEnvelope
    target n r d L B A W H step expansion
  let K := postKickMixedAnalyticCurveCommonLipschitz
    target n r d L B A W H step expansion
  let E := postKickMixedAnalyticCurveCommonApproximationError
    target n r d B A W H step expansion
  have hL : 0 < L := analyticCurveNetPolynomialGridParameter_pos (by norm_num) hn
  have hn5 : 5 ≤ n := by
    by_contra h
    have hn4 : n ≤ 4 := by omega
    interval_cases n <;> norm_num at hlarge
  have h100 : 100 ≤ (n : ℝ) ^ 3 := by
    have : 5 ^ 3 ≤ n ^ 3 := Nat.pow_le_pow_left hn5 3
    exact_mod_cast (show 100 ≤ n ^ 3 by omega)
  obtain ⟨hC, hK⟩ := postKickMixedAnalyticCurveCommonBounds_le_coarse
    target (d := d) hn hL hB0 hA0 hW0 hH0 hr hB hA hW hH hexpansion htarget
      hexptwo h100
  change C ≤ (n : ℝ) ^ 12 at hC
  change K ≤ (n : ℝ) ^ 12 at hK
  have hE : E ≤ 1 / (n : ℝ) ^ 25 := by
    simpa only [E, d, L, step] using
      postKickMixedAnalyticCurveCommonApproximationError_le_meshRadius
        target Dnet hn hB0 hA0 hW0 hH0 hr hB hA hW hH hexpansion htarget
          hready htwo hexptwo hlarge
  have hn0 : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have hrow : (r : ℝ) * W ≤ (n : ℝ) ^ 12 := by
    calc
      (r : ℝ) * W ≤ (2 * (n : ℝ)) * (n : ℝ) :=
        mul_le_mul hr hW hW0 (by positivity)
      _ ≤ (n : ℝ) ^ 12 := by
        have h2 : (2 : ℝ) ≤ (n : ℝ) ^ 10 := by
          have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
          exact hn2.trans (le_self_pow₀ hn1 (by omega))
        nlinarith [mul_nonneg (pow_nonneg hn0 10) (pow_nonneg hn0 2)]
  have hfactor : (r : ℝ) * W + C / 3 ≤ 2 * (n : ℝ) ^ 12 := by
    nlinarith [pow_nonneg hn0 12]
  have hP0 := postFirstKickHiddenWeightCoordinateUpper_nonneg
    n r B A W H target expansion hB0 hA0 hW0 hH0
  have hRnew0 : 0 ≤ initializationPostFirstKickAnalyticTaylorCoefficientRadius
      n r B A W H target expansion := by
    unfold initializationPostFirstKickAnalyticTaylorCoefficientRadius
    exact le_max_of_le_left (mul_nonneg (by positivity) hP0)
  have hRold0 : 0 ≤ initializationInitialAnalyticTaylorCoefficientRadius n r H := by
    unfold initializationInitialAnalyticTaylorCoefficientRadius
    exact le_max_of_le_left (mul_nonneg (by positivity) hH0)
  have hstep0 : 0 ≤ step := (postKickMixedAnalyticCurveCanonicalStep_pos
    target hB0 hA0 hW0 hH0 hL).le
  have hC0 : 0 ≤ C := by
    dsimp only [C, postKickMixedAnalyticCurveCommonEnvelope]
    exact (mul_nonneg (by positivity) hP0).trans (le_max_left _ _)
  have hK0 : 0 ≤ K := by
    dsimp only [K, postKickMixedAnalyticCurveCommonLipschitz,
      postKickAnalyticCurveGridLipschitz]
    positivity
  have hE0 : 0 ≤ E := by
    dsimp only [E, postKickMixedAnalyticCurveCommonApproximationError,
      postKickAnalyticCurveGridApproximationError]
    positivity
  exact mixedAnalyticCurvePassoff_le_renewalAccuracy_of_bounds hn
    (mul_nonneg (Nat.cast_nonneg r) hW0) hC0 hK0 hE0 hfactor hK hE hwidth

/-- The literal logarithmic-rank/shared-quantile schedule satisfies the full
deterministic pass-off eventually.  The only input retained is the harmless
polynomial bound on the externally chosen kick expansion. -/
theorem eventually_postKickMixedAnalyticCurvePassoff_le_renewalAccuracy
    (target : RealTrigPolynomial) (Dnet : ℕ) {R Dtail : ℝ}
    (hDtail : 0 ≤ Dtail) (expansion : ℕ → ℝ)
    (hexpansion : ∀ᶠ n : ℕ in atTop, |expansion n| ≤ (n : ℝ)) :
    ∀ᶠ n : ℕ in atTop,
      let r := logarithmicHiddenRank R n
      let δ := logarithmicTailTolerance n Dtail
      let B := fullEntryGaussianTrainableThreshold n r δ
      let W := fullEntryGaussianOuterThreshold n r δ
      let d := analyticCurveNetTaylorDegree (41 + Dnet) n
      let L := analyticCurveNetPolynomialGridParameter 40 n
      let step := postKickMixedAnalyticCurveCanonicalStep
        target n r L B B W B (expansion n)
      ((r : ℝ) * W + postKickMixedAnalyticCurveCommonEnvelope
          target n r d L B B W B step (expansion n) / 3) *
        (2 * postKickMixedAnalyticCurveCommonApproximationError
            target n r d B B W B step (expansion n) +
          postKickMixedAnalyticCurveCommonLipschitz
            target n r d L B B W B step (expansion n) *
              (4 / ((n ^ 25 - 1 : ℕ) : ℝ))) ≤
        postKickMixedRenewalHoeffdingAccuracy n := by
  have hquant := eventually_sharedGaussianQuantiles_le_width (R := R) hDtail
  have hrank := eventually_logarithmicHiddenRank_cast_le_two_mul (R := R)
  have hready := eventually_analyticCurveNetCalibrationReady (41 + Dnet) 1 (by omega)
  have htwo := eventually_analyticCurveNetTaylorDegree_two_pow_le
    (41 + Dnet) (by omega)
  have hwidth := eventually_twenty_div_width_le_renewalAccuracy
  have htarget : ∀ᶠ n : ℕ in atTop, target.coefficientSum ≤ (n : ℝ) :=
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop target.coefficientSum)
  have hexptwo : ∀ᶠ n : ℕ in atTop, Real.exp 2 ≤ (n : ℝ) :=
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (Real.exp 2))
  filter_upwards [eventually_ge_atTop 5, hquant, hrank, hready, htwo, hwidth,
    htarget, hexptwo, hexpansion] with n hn hquant hrank hready htwo hwidth
      htarget hexptwo hexpansion
  dsimp only at hquant ⊢
  let r := logarithmicHiddenRank R n
  let δ := logarithmicTailTolerance n Dtail
  let B := fullEntryGaussianTrainableThreshold n r δ
  let W := fullEntryGaussianOuterThreshold n r δ
  have hB0 : 0 ≤ B := by
    dsimp only [B, fullEntryGaussianTrainableThreshold]
    positivity
  have hW0 : 0 ≤ W := by
    dsimp only [W, fullEntryGaussianOuterThreshold]
    positivity
  have hlarge : 280 ≤ (n : ℝ) ^ 4 := by
    have hp : 5 ^ 4 ≤ n ^ 4 := Nat.pow_le_pow_left hn 4
    exact_mod_cast (show 280 ≤ n ^ 4 by omega)
  exact postKickMixedAnalyticCurvePassoff_le_renewalAccuracy
    target Dnet (show 2 ≤ n by omega) hB0 hB0 hW0 hB0 hrank
      hquant.1 hquant.1 hquant.2 hquant.1 hexpansion htarget hready htwo
        hexptwo hlarge hwidth

private theorem renewal_accuracy_exponent
    {n : ℕ} (hn : 0 < n) :
    postKickMixedRenewalHoeffdingAccuracy n ^ 2 * (n : ℝ) / 2 =
      (n : ℝ) ^ ((1 : ℝ) / 5) / 2 := by
  have hnreal : 0 < (n : ℝ) := by exact_mod_cast hn
  unfold postKickMixedRenewalHoeffdingAccuracy
  rw [← Real.rpow_natCast]
  rw [← Real.rpow_mul hnreal.le]
  rw [show (-(2 : ℝ) / 5) * ((2 : ℕ) : ℝ) = -(4 : ℝ) / 5 by norm_num]
  calc
    (n : ℝ) ^ (-(4 : ℝ) / 5) * (n : ℝ) / 2 =
        ((n : ℝ) ^ (-(4 : ℝ) / 5) * (n : ℝ) ^ (1 : ℝ)) / 2 := by
          rw [Real.rpow_one]
    _ = (n : ℝ) ^ (-(4 : ℝ) / 5 + 1) / 2 := by
      rw [Real.rpow_add hnreal]
    _ = (n : ℝ) ^ ((1 : ℝ) / 5) / 2 := by norm_num

/-- The product-net entropy is exponentially negligible at the renewal
accuracy once its explicit rank-weighted scalar inequality holds. -/
theorem postKickMixedAnalyticCurveNetFailureBudget_renewalSchedule_le_atRank
    (K M N₀ D r n : ℕ) (hn : 2 ≤ n)
    (hell : 0 < Real.log (Real.log n))
    (hready : MixedAnalyticCurveNetRenewalHoeffdingReadyAtRank
      K M N₀ D r n) :
    postKickMixedAnalyticCurveNetFailureBudget n r
        (analyticCurveNetTaylorDegree (K + M + N₀ + D + 2) n)
        (analyticCurveNetPolynomialGridParameter (K + M + 2) n)
        (n ^ 25 - 1) (postKickMixedRenewalHoeffdingAccuracy n) ≤
      Real.exp (-((n : ℝ) ^ ((1 : ℝ) / 5) / 4)) := by
  let A : ℕ := K + M + N₀ + D + 2
  let P : ℕ := K + M + 2
  let d : ℕ := analyticCurveNetTaylorDegree A n
  let L : ℕ := analyticCurveNetPolynomialGridParameter P n
  let S : ℝ := 40 * (A : ℝ) ^ 2 * (Real.log n) ^ 2 /
    Real.log (Real.log n)
  let T : ℝ := (n : ℝ) ^ ((1 : ℝ) / 5)
  have hn1 : 1 ≤ n := by omega
  have hnpos : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hL : L + 1 = n ^ P :=
    analyticCurveNetPolynomialGridParameter_add_one P n hn1
  have hN : n ^ 25 - 1 + 1 = n ^ 25 := by
    have : 1 ≤ n ^ 25 := one_le_pow₀ (by omega)
    omega
  have hentropy : ((d + 1 : ℕ) : ℝ) * (P : ℝ) * Real.log n ≤ S := by
    simpa only [A, P, d, S] using
      analyticCurveNetTaylorDegree_entropy_scale K M N₀ D n hn hell
  have hentropyRank :
      (2 * r : ℝ) * (((d + 1 : ℕ) : ℝ) * (P : ℝ) * Real.log n) ≤
        (2 * r : ℝ) * S :=
    mul_le_mul_of_nonneg_left hentropy (by positivity)
  have hscalar : Real.log 2 + (2 * r : ℝ) * S + 50 * Real.log n ≤ T / 4 := by
    simpa only [MixedAnalyticCurveNetRenewalHoeffdingReadyAtRank, A, S, T] using hready
  have hexponent :
      Real.log 2 +
          (2 * r : ℝ) * (((d + 1 : ℕ) : ℝ) * (P : ℝ) * Real.log n) +
          50 * Real.log n - T / 2 ≤ -T / 4 := by
    linarith
  have hpowCurve :
      (((n : ℝ) ^ P) ^ ((2 * r) * (d + 1))) =
        Real.exp ((2 * r : ℝ) *
          (((d + 1 : ℕ) : ℝ) * (P : ℝ) * Real.log n)) := by
    calc
      (((n : ℝ) ^ P) ^ ((2 * r) * (d + 1))) =
          (n : ℝ) ^ (P * ((2 * r) * (d + 1))) := by rw [← pow_mul]
      _ = Real.exp (((P * ((2 * r) * (d + 1)) : ℕ) : ℝ) * Real.log n) := by
        rw [Real.exp_nat_mul, Real.exp_log hnpos]
      _ = _ := by
        congr 1
        push_cast
        ring
  have hpowGrid : (n : ℝ) ^ 50 = Real.exp (50 * Real.log n) := by
    calc
      (n : ℝ) ^ 50 = Real.exp (Real.log n) ^ 50 := by rw [Real.exp_log hnpos]
      _ = Real.exp ((50 : ℕ) * Real.log n) :=
        (Real.exp_nat_mul (Real.log n) 50).symm
      _ = Real.exp (50 * Real.log n) := by norm_num
  have haccuracy : postKickMixedRenewalHoeffdingAccuracy n ^ 2 * (n : ℝ) / 2 =
      T / 2 := by
    simpa only [T] using renewal_accuracy_exponent (show 0 < n by omega)
  rw [postKickMixedAnalyticCurveNetFailureBudget_eq_doubledRank]
  change postKickAnalyticCurveNetFailureBudget n (2 * r) d L (n ^ 25 - 1)
    (postKickMixedRenewalHoeffdingAccuracy n) ≤ _
  unfold postKickAnalyticCurveNetFailureBudget
  simp only [hL, hN, Nat.cast_pow]
  rw [hpowCurve, ← pow_mul, hpowGrid, haccuracy]
  rw [show 2 * Real.exp (-(T / 2)) =
      Real.exp (Real.log 2 + (-(T / 2))) by
    rw [Real.exp_add, Real.exp_log (by norm_num : (0 : ℝ) < 2)]]
  rw [← Real.exp_add, ← Real.exp_add]
  apply Real.exp_le_exp.mpr
  dsimp only [T] at hexponent ⊢
  convert hexponent using 1 <;> ring

theorem eventually_mixedAnalyticCurveNetRenewalHoeffdingReady_logarithmicRank
    (K M N₀ D : ℕ) {R : ℝ} (hR : 0 ≤ R) :
    ∀ᶠ n : ℕ in atTop,
      MixedAnalyticCurveNetRenewalHoeffdingReadyAtRank K M N₀ D
        (logarithmicHiddenRank R n) n := by
  let C : ℝ := 40 * (K + M + N₀ + D + 2 : ℕ) ^ 2
  let Q : ℝ := 4 * C + Real.log 2 + 50
  let L : ℕ → ℝ := fun n ↦ Real.log (n : ℝ)
  have hC : 0 ≤ C := by dsimp only [C]; positivity
  have hQ : 0 ≤ Q := by
    dsimp only [Q]
    positivity
  have hsmallBase : (fun n : ℕ ↦ (L n) ^ (R + 2)) =o[atTop]
      fun n : ℕ ↦ (n : ℝ) ^ ((1 : ℝ) / 5) := by
    simpa [L, Function.comp_def] using
      (isLittleO_log_rpow_rpow_atTop (R + 2)
        (by norm_num : (0 : ℝ) < (1 : ℝ) / 5)).comp_tendsto
          tendsto_natCast_atTop_atTop
  have hsmall : (fun n : ℕ ↦ (4 * Q) * (L n) ^ (R + 2)) =o[atTop]
      fun n : ℕ ↦ (n : ℝ) ^ ((1 : ℝ) / 5) := by
    simpa only [L, Function.comp_apply] using hsmallBase.const_mul_left (4 * Q)
  have hL : Tendsto L atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [hsmall.eventuallyLE,
    hL.eventually (eventually_ge_atTop (Real.exp 1))] with n hsmall hLlarge
  have hnnonneg : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
  have hnPowNonneg : 0 ≤ (n : ℝ) ^ ((1 : ℝ) / 5) :=
    Real.rpow_nonneg hnnonneg _
  have hLpos : 0 < L n := (Real.exp_pos 1).trans_le hLlarge
  have hLone : 1 ≤ L n := (Real.one_le_exp (by norm_num)).trans hLlarge
  have hellone : 1 ≤ Real.log (L n) :=
    (Real.le_log_iff_exp_le hLpos).2 hLlarge
  have hpowNonneg : 0 ≤ (L n) ^ (R + 2) := Real.rpow_nonneg hLpos.le _
  have hQpow : Q * (L n) ^ (R + 2) ≤
      (n : ℝ) ^ ((1 : ℝ) / 5) / 4 := by
    have habs : |(4 * Q) * (L n) ^ (R + 2)| ≤
        |(n : ℝ) ^ ((1 : ℝ) / 5)| := by
      simpa only [Real.norm_eq_abs] using hsmall
    rw [abs_of_nonneg hnPowNonneg] at habs
    rw [abs_of_nonneg
      (mul_nonneg (mul_nonneg (by norm_num) hQ) hpowNonneg)] at habs
    linarith
  have hRank : (2 * logarithmicHiddenRank R n : ℝ) ≤ 4 * (L n) ^ R := by
    have hceil : (logarithmicHiddenRank R n : ℝ) < (L n) ^ R + 1 := by
      unfold logarithmicHiddenRank
      exact Nat.ceil_lt_add_one (Real.rpow_nonneg hLpos.le _)
    have hpone : 1 ≤ (L n) ^ R := Real.one_le_rpow hLone hR
    linarith
  have hS : C * (L n) ^ 2 / Real.log (L n) ≤ C * (L n) ^ 2 :=
    div_le_self (mul_nonneg hC (sq_nonneg _)) hellone
  have hRankEntropy :
      (2 * logarithmicHiddenRank R n : ℝ) *
          (C * (L n) ^ 2 / Real.log (L n)) ≤
        4 * C * (L n) ^ (R + 2) := by
    calc
      _ ≤ (4 * (L n) ^ R) * (C * (L n) ^ 2) := by
        exact mul_le_mul hRank hS
          (div_nonneg (mul_nonneg hC (sq_nonneg _)) (by positivity))
          (mul_nonneg (by positivity) (Real.rpow_nonneg hLpos.le _))
      _ = 4 * C * ((L n) ^ R * (L n) ^ 2) := by ring
      _ = 4 * C * (L n) ^ (R + 2) := by
        rw [show (L n) ^ 2 = (L n) ^ (2 : ℝ) by
          exact (Real.rpow_two _).symm, ← Real.rpow_add hLpos]
  have hLlePow : L n ≤ (L n) ^ (R + 2) := by
    calc
      L n = (L n) ^ (1 : ℝ) := (Real.rpow_one _).symm
      _ ≤ (L n) ^ (R + 2) :=
        Real.rpow_le_rpow_of_exponent_le hLone (by linarith)
  have honelePow : 1 ≤ (L n) ^ (R + 2) :=
    Real.one_le_rpow hLone (by linarith)
  unfold MixedAnalyticCurveNetRenewalHoeffdingReadyAtRank
  change Real.log 2 + (2 * logarithmicHiddenRank R n : ℝ) *
      (C * (L n) ^ 2 / Real.log (L n)) + 50 * L n ≤
        (n : ℝ) ^ ((1 : ℝ) / 5) / 4
  calc
    _ ≤ Q * (L n) ^ (R + 2) := by
      dsimp only [Q]
      nlinarith [Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2)]
    _ ≤ _ := hQpow

/-- Fully closed product-net probability calibration at the manuscript
logarithmic rank and the decaying renewal accuracy. -/
theorem eventually_postKickMixedAnalyticCurveNetFailureBudget_renewalSchedule_le
    (K M N₀ D : ℕ) {R : ℝ} (hR : 0 ≤ R) :
    ∀ᶠ n : ℕ in atTop,
      postKickMixedAnalyticCurveNetFailureBudget n (logarithmicHiddenRank R n)
          (analyticCurveNetTaylorDegree (K + M + N₀ + D + 2) n)
          (analyticCurveNetPolynomialGridParameter (K + M + 2) n)
          (n ^ 25 - 1) (postKickMixedRenewalHoeffdingAccuracy n) ≤
        Real.exp (-((n : ℝ) ^ ((1 : ℝ) / 5) / 4)) := by
  have hlog : Tendsto (fun n : ℕ ↦ Real.log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hloglog : Tendsto (fun n : ℕ ↦ Real.log (Real.log (n : ℝ)))
      atTop atTop := Real.tendsto_log_atTop.comp hlog
  filter_upwards [eventually_ge_atTop 2,
    hloglog.eventually (eventually_gt_atTop 0),
    eventually_mixedAnalyticCurveNetRenewalHoeffdingReady_logarithmicRank
      K M N₀ D hR] with n hn hell hready
  exact postKickMixedAnalyticCurveNetFailureBudget_renewalSchedule_le_atRank
    K M N₀ D (logarithmicHiddenRank R n) n hn hell hready

/-- The literal mixed-net event with shared full-entry quantiles, canonical
coefficient step, manuscript Taylor degree, and `n`-point source mesh has the
complete eventual probability lower bound. -/
theorem eventually_measureReal_mixedAnalyticCurveNetGoodEvent_renewalSchedule_lower
    (target : RealTrigPolynomial) (K M N₀ Dnet : ℕ)
    {R Dtail : ℝ} (hR : 0 < R) (hDtail : 0 < Dtail) (expansion : ℕ → ℝ) :
    ∀ᶠ n : ℕ in atTop,
      let r := logarithmicHiddenRank R n
      let δ := logarithmicTailTolerance n Dtail
      let B := fullEntryGaussianTrainableThreshold n r δ
      let W := fullEntryGaussianOuterThreshold n r δ
      let d := analyticCurveNetTaylorDegree (K + M + N₀ + Dnet + 2) n
      let L := analyticCurveNetPolynomialGridParameter (K + M + 2) n
      let step := postKickMixedAnalyticCurveCanonicalStep
        target n r L B B W B (expansion n)
      1 - (δ + Real.exp (-((n : ℝ) ^ ((1 : ℝ) / 5) / 4))) ≤
        (initializationProbabilitySpace n r :
          MeasureTheory.Measure (InitializationCoordinate n r → ℝ)).real
          (initializationPostKickMixedAnalyticCurveNetGoodEvent target n r d L
            (n ^ 25 - 1) B B W B step
            (postKickMixedRenewalHoeffdingAccuracy n) (expansion n)) := by
  have hfull :=
    eventually_fullEntryGaussianFailureBudget_sharedQuantile_logarithmicRank_le hR hDtail
  have hnet := eventually_postKickMixedAnalyticCurveNetFailureBudget_renewalSchedule_le
    K M N₀ Dnet hR.le
  have hrank : ∀ᶠ n : ℕ in atTop, 1 ≤ logarithmicHiddenRank R n :=
    (tendsto_logarithmicHiddenRank_atTop hR).eventually (eventually_ge_atTop 1)
  filter_upwards [eventually_ge_atTop 2, hfull, hnet, hrank] with n hn hfull hnet hrank
  dsimp only at hfull hnet ⊢
  let r := logarithmicHiddenRank R n
  let δ := logarithmicTailTolerance n Dtail
  let B := fullEntryGaussianTrainableThreshold n r δ
  let W := fullEntryGaussianOuterThreshold n r δ
  let d := analyticCurveNetTaylorDegree (K + M + N₀ + Dnet + 2) n
  let L := analyticCurveNetPolynomialGridParameter (K + M + 2) n
  let step := postKickMixedAnalyticCurveCanonicalStep
    target n r L B B W B (expansion n)
  have hr : r ≠ 0 := by dsimp only [r]; omega
  have hN : 0 < n ^ 25 - 1 := by
    have : 1 < n ^ 25 := Nat.one_lt_pow (by omega) (by omega)
    omega
  have hB : 0 ≤ B := by
    dsimp only [B, fullEntryGaussianTrainableThreshold]
    positivity
  have hW : 0 ≤ W := by
    dsimp only [W, fullEntryGaussianOuterThreshold]
    positivity
  have hepsilon : 0 ≤ postKickMixedRenewalHoeffdingAccuracy n := by
    unfold postKickMixedRenewalHoeffdingAccuracy
    positivity
  have hbase := measureReal_initializationPostKickMixedAnalyticCurveNetGoodEvent_lower
    target (show n ≠ 0 by omega) hr hN hB hB hW hB hepsilon
      (d := d) (L := L) (step := step) (expansion := expansion n)
  have hfull' : fullEntryGaussianFailureBudget n r B B W B ≤ δ := by
    simpa only [r, δ, B, W] using hfull
  have hnet' : postKickMixedAnalyticCurveNetFailureBudget n r d L (n ^ 25 - 1)
      (postKickMixedRenewalHoeffdingAccuracy n) ≤
        Real.exp (-((n : ℝ) ^ ((1 : ℝ) / 5) / 4)) := by
    simpa only [r, d, L] using hnet
  calc
    1 - (δ + Real.exp (-((n : ℝ) ^ ((1 : ℝ) / 5) / 4))) ≤
        1 - (fullEntryGaussianFailureBudget n r B B W B +
          postKickMixedAnalyticCurveNetFailureBudget n r d L (n ^ 25 - 1)
            (postKickMixedRenewalHoeffdingAccuracy n)) := by linarith
    _ ≤ _ := hbase

end

end MMNNTrain
