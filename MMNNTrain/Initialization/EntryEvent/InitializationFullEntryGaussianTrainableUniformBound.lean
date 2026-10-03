import MMNNTrain.Initialization.EntryEvent.InitializationFullEntryGaussianBudgetCalibration
import MMNNTrain.Initialization.EntryEvent.InitializationFullEntryTailRate
import MMNNTrain.Dynamics.Schedules.LogarithmicHiddenRankTailRate
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Uniform trainable Gaussian quantile at logarithmic rank

The trainable variance is inverse linear in the width.  The logarithm of the
shared Gaussian union-bound ratio is eventually at most four times the width,
so its quantile is eventually bounded by two.
-/

namespace MMNNTrain

open Filter Topology

noncomputable section

/-- The full-entry trainable Gaussian threshold is eventually bounded by two
at logarithmic hidden rank and any fixed nonnegative inverse-log exponent. -/
theorem eventually_fullEntryGaussianTrainableThreshold_logarithmicRank_le_two
    {R D : ℝ} (hD : 0 ≤ D) :
    ∀ᶠ n : ℕ in atTop,
      fullEntryGaussianTrainableThreshold n (logarithmicHiddenRank R n)
        (logarithmicTailTolerance n D) ≤ 2 := by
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
      · have hllroot : Real.log (Real.log (n : ℝ)) ≤ Real.sqrt (n : ℝ) :=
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
  have hrad :
      2 * (trainableVariance n : ℝ) *
        Real.log (2 * (count : ℝ) / δ) ≤ 4 := by
    rw [trainableVariance_coe]
    calc
      2 * (1 / (3 * (n : ℝ))) * Real.log (2 * (count : ℝ) / δ) ≤
          2 * (1 / (3 * (n : ℝ))) * (4 * (n : ℝ)) := by
        gcongr
      _ ≤ 4 := by
        rw [one_div]
        field_simp
        nlinarith
  dsimp only [fullEntryGaussianTrainableThreshold, r, δ, count]
  apply Real.sqrt_le_iff.mpr
  constructor
  · norm_num
  · simpa only [r, δ, count] using (show
      2 * (trainableVariance n : ℝ) *
        Real.log (2 * (count : ℝ) / δ) ≤ (2 : ℝ) ^ 2 by
          norm_num at hrad ⊢
          exact hrad)

/-- At rank exponent at least two, the outer Gaussian quantile also fits the
unit full-entry cap needed by the manuscript's gradient-radius ledger. -/
theorem eventually_fullEntryGaussianOuterThreshold_logarithmicRank_le_two
    {R D : ℝ} (hR : 2 ≤ R) (hD : 0 < D) :
    ∀ᶠ n : ℕ in atTop,
      fullEntryGaussianOuterThreshold n (logarithmicHiddenRank R n)
        (logarithmicTailTolerance n D) ≤ 2 := by
  have hlog : Tendsto (fun n : ℕ ↦ Real.log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hsqrt : Tendsto (fun n : ℕ ↦ Real.sqrt (Real.log (n : ℝ))) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp hlog
  have hDroot : ∀ᶠ n : ℕ in atTop, D ≤ Real.sqrt (Real.log (n : ℝ)) :=
    hsqrt.eventually (eventually_ge_atTop D)
  have hlogSmall :=
    (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp_tendsto hlog
  have hloglogRoot : ∀ᶠ n : ℕ in atTop,
      Real.log (Real.log (n : ℝ)) ≤ Real.sqrt (Real.log (n : ℝ)) := by
    filter_upwards [hlogSmall.eventuallyLE, hlog.eventually (eventually_ge_atTop 1)] with
      n hsmall hn
    have hlogNonneg : 0 ≤ Real.log (n : ℝ) := by linarith
    have hloglogNonneg : 0 ≤ Real.log (Real.log (n : ℝ)) := Real.log_nonneg hn
    calc
      Real.log (Real.log (n : ℝ)) = |Real.log (Real.log (n : ℝ))| :=
        (abs_of_nonneg hloglogNonneg).symm
      _ ≤ |(Real.log (n : ℝ)) ^ ((1 : ℝ) / 2)| := by
        simpa only [Function.comp_apply, Real.norm_eq_abs] using hsmall
      _ = Real.sqrt (Real.log (n : ℝ)) := by
        rw [abs_of_nonneg (Real.rpow_nonneg hlogNonneg _), Real.sqrt_eq_rpow]
  have hrankLower := eventually_logarithmicHiddenRank_cast_ge_log_sq hR
  have hrankUpper := eventually_logarithmicHiddenRank_cast_le_two_mul (R := R)
  have hdeltaSmall : ∀ᶠ n : ℕ in atTop, logarithmicTailTolerance n D < 1 :=
    eventually_logarithmicTailTolerance_lt hD zero_lt_one
  filter_upwards [eventually_ge_atTop 25, hlog.eventually (eventually_ge_atTop 1),
    hDroot, hloglogRoot, hrankLower, hrankUpper, hdeltaSmall] with
    n hn hlogn hDroot hloglogRoot hrankLower hrankUpper hdeltaSmall
  let r := logarithmicHiddenRank R n
  let δ := logarithmicTailTolerance n D
  let count := fullEntryGaussianCoordinateCount n r
  have hrankBound : (r : ℝ) ≤ 2 * (n : ℝ) := by simpa only [r] using hrankUpper
  have hnReal : 0 < (n : ℝ) := by positivity
  have hlogPos : 0 < Real.log (n : ℝ) := by linarith
  have hδ : 0 < δ := by
    dsimp only [δ]
    exact logarithmicTailTolerance_pos (by omega) D
  have hcount : (count : ℝ) ≤ 10 * (n : ℝ) ^ 2 := by
    have hn25 : 25 ≤ (n : ℝ) := by exact_mod_cast hn
    have hnr : (n : ℝ) * (r : ℝ) ≤ 2 * (n : ℝ) ^ 2 :=
      calc
        (n : ℝ) * (r : ℝ) ≤ (n : ℝ) * (2 * (n : ℝ)) :=
          mul_le_mul_of_nonneg_left hrankBound (Nat.cast_nonneg n)
        _ = 2 * (n : ℝ) ^ 2 := by ring
    have hrn : (r : ℝ) * (n : ℝ) ≤ 2 * (n : ℝ) ^ 2 :=
      calc
        (r : ℝ) * (n : ℝ) ≤ (2 * (n : ℝ)) * (n : ℝ) :=
          mul_le_mul_of_nonneg_right hrankBound (Nat.cast_nonneg n)
        _ = 2 * (n : ℝ) ^ 2 := by ring
    dsimp only [count, fullEntryGaussianCoordinateCount]
    push_cast
    nlinarith [hn25, hrankBound, mul_nonneg (Nat.cast_nonneg n : (0 : ℝ) ≤ n)
      (Nat.cast_nonneg r : (0 : ℝ) ≤ r), hnr, hrn]
  have hnum : 0 < 2 * (count : ℝ) := by
    dsimp only [count, fullEntryGaussianCoordinateCount]
    positivity
  have hlogNum : Real.log (2 * (count : ℝ)) ≤ 3 * Real.log (n : ℝ) := by
    have harg : 2 * (count : ℝ) ≤ 20 * (n : ℝ) ^ 2 := by nlinarith [hcount]
    calc
      Real.log (2 * (count : ℝ)) ≤ Real.log (20 * (n : ℝ) ^ 2) :=
        Real.log_le_log hnum harg
      _ = Real.log 20 + 2 * Real.log (n : ℝ) := by
        rw [Real.log_mul (by norm_num : (20 : ℝ) ≠ 0) (pow_ne_zero 2 hnReal.ne'),
          Real.log_pow]
        ring
      _ ≤ 3 * Real.log (n : ℝ) := by
        have hlog20 : Real.log (20 : ℝ) ≤ Real.log (n : ℝ) :=
          Real.log_le_log (by norm_num) (by exact_mod_cast (show 20 ≤ n by omega))
        linarith
  have hDlog : D * Real.log (Real.log (n : ℝ)) ≤ Real.log (n : ℝ) := by
    by_cases hll : 0 ≤ Real.log (Real.log (n : ℝ))
    · calc
        D * Real.log (Real.log (n : ℝ)) ≤
            Real.sqrt (Real.log (n : ℝ)) * Real.sqrt (Real.log (n : ℝ)) :=
          mul_le_mul hDroot hloglogRoot hll (Real.sqrt_nonneg _)
        _ = Real.log (n : ℝ) :=
          Real.mul_self_sqrt (le_trans (by norm_num) hlogn)
    · exact (mul_nonpos_of_nonneg_of_nonpos (le_of_lt hD) (le_of_not_ge hll)).trans
        (le_trans (by norm_num) hlogn)
  have hlogδ : Real.log δ = -D * Real.log (Real.log (n : ℝ)) := by
    dsimp only [δ, logarithmicTailTolerance]
    rw [Real.log_rpow hlogPos]
  have hlogRatio : Real.log (2 * (count : ℝ) / δ) ≤ 4 * Real.log (n : ℝ) := by
    rw [Real.log_div hnum.ne' hδ.ne', hlogδ]
    linarith
  have hrankLog : Real.log (n : ℝ) ≤ (r : ℝ) := by
    have hpow : Real.log (n : ℝ) ≤ Real.log (n : ℝ) ^ 2 := by nlinarith
    exact hpow.trans (by simpa only [r] using hrankLower)
  have hlogRatioR : Real.log (2 * (count : ℝ) / δ) ≤ 4 * (r : ℝ) :=
    hlogRatio.trans (mul_le_mul_of_nonneg_left hrankLog (by norm_num))
  have hratioOne : 1 ≤ 2 * (count : ℝ) / δ := by
    apply (le_div_iff₀ hδ).2
    have hcountTwo : 2 ≤ (count : ℝ) := by
      dsimp only [count]
      exact_mod_cast (show 2 ≤ fullEntryGaussianCoordinateCount n r by
        unfold fullEntryGaussianCoordinateCount
        omega)
    nlinarith [hdeltaSmall]
  have hlogRatio0 : 0 ≤ Real.log (2 * (count : ℝ) / δ) := Real.log_nonneg hratioOne
  have hrad : 2 * (outerWeightVariance r : ℝ) *
      Real.log (2 * (count : ℝ) / δ) ≤ 4 := by
    rw [outerWeightVariance_coe]
    calc
      2 * (1 / (3 * (r : ℝ))) * Real.log (2 * (count : ℝ) / δ) ≤
          2 * (1 / (3 * (r : ℝ))) * (4 * (r : ℝ)) := by gcongr
      _ ≤ 4 := by
        have hrpos : 0 < (r : ℝ) := by linarith [hrankLog]
        field_simp [hrpos.ne']
        norm_num
  dsimp only [fullEntryGaussianOuterThreshold, r, δ, count]
  apply Real.sqrt_le_iff.mpr
  constructor
  · norm_num
  · simpa only [r, δ, count] using (show
      2 * (outerWeightVariance r : ℝ) *
        Real.log (2 * (count : ℝ) / δ) ≤ (2 : ℝ) ^ 2 by nlinarith [hrad])

#print axioms eventually_fullEntryGaussianOuterThreshold_logarithmicRank_le_two

end

end MMNNTrain
