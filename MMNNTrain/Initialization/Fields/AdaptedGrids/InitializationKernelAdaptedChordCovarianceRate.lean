import MMNNTrain.Initialization.Fields.AdaptedGrids.InitializationKernelAdaptedChordExactEnergyGlobalTail
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Covariance Markov charge at a quarter-power radius

A radius of order `n⁻¹ᐟ⁴` makes the global covariance failure charge of
order `n⁻¹ᐟ²`, which beats every fixed inverse-logarithmic tolerance.
-/

namespace MMNNTrain

open Filter
open scoped ENNReal Real

noncomputable section

/-- Any fixed logarithmic power, with any fixed coefficient, is eventually
dominated by the quarter-power width scale. -/
theorem eventually_const_mul_log_rpow_lt_width_quarter
    (K P : ℝ) :
    ∀ᶠ n : ℕ in atTop,
      K * (Real.log (n : ℝ)) ^ P < (n : ℝ) ^ ((1 : ℝ) / 4) := by
  have hsmallBase :
      (fun n : ℕ ↦ (Real.log (n : ℝ)) ^ P) =o[atTop]
        (fun n : ℕ ↦ (n : ℝ) ^ ((1 : ℝ) / 4)) :=
    (isLittleO_log_rpow_rpow_atTop P (by norm_num : (0 : ℝ) < 1 / 4)).comp_tendsto
      tendsto_natCast_atTop_atTop
  have hsmall := hsmallBase.const_mul_left (K + 1)
  filter_upwards [hsmall.eventuallyLE, eventually_gt_atTop 1] with n hsmall hn
  have hnReal : 0 < (n : ℝ) := by exact_mod_cast (Nat.zero_lt_of_lt hn)
  have hlog : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast hn)
  have hpow : 0 < (Real.log (n : ℝ)) ^ P := Real.rpow_pos_of_pos hlog P
  have hquarter : 0 < (n : ℝ) ^ ((1 : ℝ) / 4) :=
    Real.rpow_pos_of_pos hnReal _
  have hbound :
      (K + 1) * (Real.log (n : ℝ)) ^ P ≤ (n : ℝ) ^ ((1 : ℝ) / 4) := by
    calc
      (K + 1) * (Real.log (n : ℝ)) ^ P ≤
          |(K + 1) * (Real.log (n : ℝ)) ^ P| := le_abs_self _
      _ ≤ |(n : ℝ) ^ ((1 : ℝ) / 4)| := by
        simpa only [Real.norm_eq_abs] using hsmall
      _ = (n : ℝ) ^ ((1 : ℝ) / 4) := abs_of_pos hquarter
  nlinarith

/-- Every fixed multiple of inverse square-root width beats a prescribed
inverse-logarithmic tolerance. -/
theorem eventually_const_div_sqrt_width_lt_logarithmicTailTolerance
    (K D : ℝ) :
    ∀ᶠ n : ℕ in atTop,
      K / Real.sqrt (n : ℝ) < logarithmicTailTolerance n D := by
  have hsmallBase :
      (fun n : ℕ ↦ (Real.log (n : ℝ)) ^ D) =o[atTop]
        (fun n : ℕ ↦ (n : ℝ) ^ ((1 : ℝ) / 2)) :=
    (isLittleO_log_rpow_rpow_atTop D (by norm_num : (0 : ℝ) < 1 / 2)).comp_tendsto
      tendsto_natCast_atTop_atTop
  have hsmall :
      (fun n : ℕ ↦ (K + 1) * (Real.log (n : ℝ)) ^ D) =o[atTop]
        (fun n : ℕ ↦ Real.sqrt (n : ℝ)) := by
    simpa only [Real.sqrt_eq_rpow] using hsmallBase.const_mul_left (K + 1)
  filter_upwards [hsmall.eventuallyLE, eventually_gt_atTop 1] with n hsmall hn
  have hnReal : 0 < (n : ℝ) := by exact_mod_cast (Nat.zero_lt_of_lt hn)
  have hlog : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast hn)
  have hpow : 0 < (Real.log (n : ℝ)) ^ D := Real.rpow_pos_of_pos hlog D
  have hsqrt : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.2 hnReal
  have hbound : (K + 1) * (Real.log (n : ℝ)) ^ D ≤ Real.sqrt (n : ℝ) := by
    calc
      (K + 1) * (Real.log (n : ℝ)) ^ D ≤
          |(K + 1) * (Real.log (n : ℝ)) ^ D| := le_abs_self _
      _ ≤ |Real.sqrt (n : ℝ)| := by
        simpa only [Real.norm_eq_abs] using hsmall
      _ = Real.sqrt (n : ℝ) := abs_of_pos hsqrt
  have hstrict : K * (Real.log (n : ℝ)) ^ D < Real.sqrt (n : ℝ) := by
    nlinarith
  unfold logarithmicTailTolerance
  rw [Real.rpow_neg hlog.le, ← one_div]
  exact (div_lt_div_iff₀ hsqrt hpow).mpr (by nlinarith [hstrict])

/-- The exact global covariance charge at radius `n⁻¹ᐟ⁴` is eventually
smaller than every fixed inverse-logarithmic tolerance. -/
theorem eventually_quarterPower_covarianceCharge_lt_logarithmicTailTolerance
    (D : ℝ) :
    ∀ᶠ n : ℕ in atTop,
      ENNReal.ofReal
          (((2 / 9 : ℝ) * (n : ℝ)⁻¹) /
            ((n : ℝ) ^ (-(1 : ℝ) / 4)) ^ 2) <
        ENNReal.ofReal (logarithmicTailTolerance n D) := by
  have hrate := eventually_const_div_sqrt_width_lt_logarithmicTailTolerance
    (2 / 9) D
  filter_upwards [hrate, eventually_gt_atTop 1] with n hrate hn
  have hnReal : 0 < (n : ℝ) := by exact_mod_cast (Nat.zero_lt_of_lt hn)
  have heq :
      ((2 / 9 : ℝ) * (n : ℝ)⁻¹) /
          ((n : ℝ) ^ (-(1 : ℝ) / 4)) ^ 2 =
        (2 / 9 : ℝ) / Real.sqrt (n : ℝ) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast]
    rw [← Real.rpow_mul hnReal.le]
    norm_num only [Nat.cast_ofNat]
    rw [Real.rpow_neg hnReal.le, ← Real.sqrt_eq_rpow]
    have hsqrt : Real.sqrt (n : ℝ) ≠ 0 := (Real.sqrt_pos.2 hnReal).ne'
    field_simp
    nlinarith [Real.sq_sqrt hnReal.le]
  rw [heq]
  exact (ENNReal.ofReal_lt_ofReal_iff (logarithmicTailTolerance_pos hn D)).mpr hrate

/-- The scalar budget needed to absorb a quarter-power covariance radius
into half of the squared reference-field threshold. -/
theorem quarterPowerRadius_energyCompatibility_of_budget
    {n : ℕ} (hn : 0 < n) {L q : ℝ} (hL : 0 ≤ L)
    (hbudget :
      384 * L ^ 2 * (1 + L) ^ 2 ≤ (n : ℝ) ^ ((1 : ℝ) / 4) * q ^ 2) :
    let u := q / (8 * (1 + L))
    3 * (u ^ 2 / 6 + (n : ℝ) ^ (-(1 : ℝ) / 4) * L ^ 2) ≤ u ^ 2 := by
  have hnReal : 0 < (n : ℝ) := by exact_mod_cast hn
  have hquarter : 0 < (n : ℝ) ^ ((1 : ℝ) / 4) :=
    Real.rpow_pos_of_pos hnReal _
  have hden : 0 < 1 + L := by linarith
  dsimp only
  rw [show -(1 : ℝ) / 4 = -(1 / 4 : ℝ) by ring, Real.rpow_neg hnReal.le]
  field_simp
  nlinarith [hbudget, sq_nonneg q, sq_nonneg L]

/-- A logarithmic bound on the residual radius supplies the scalar budget
needed by the quarter-power covariance perturbation. -/
theorem eventually_quarterPower_energyBudget_of_logBound
    {C D : ℝ} (hC : 0 ≤ C) :
    ∀ᶠ n : ℕ in atTop, ∀ L : ℝ,
      0 ≤ L → L ≤ C * Real.log (n : ℝ) →
        384 * L ^ 2 * (1 + L) ^ 2 ≤
          (n : ℝ) ^ ((1 : ℝ) / 4) *
            (logarithmicTailTolerance n D) ^ 2 := by
  have hrate := eventually_const_mul_log_rpow_lt_width_quarter
    (384 * C ^ 2 * (1 + C) ^ 2) (2 * D + 4)
  have hlogAtTop : Tendsto (fun n : ℕ ↦ Real.log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hlog := hlogAtTop.eventually (eventually_ge_atTop 1)
  filter_upwards [hrate, hlog, eventually_gt_atTop 1] with n hrate hlog hn
  intro L hL hLbound
  let A := Real.log (n : ℝ)
  let q := logarithmicTailTolerance n D
  have hA : 0 < A := by dsimp only [A]; linarith
  have hq : 0 < q := logarithmicTailTolerance_pos hn D
  have hCA : 0 ≤ C * A := mul_nonneg hC hA.le
  have hOneCA : 1 + L ≤ (1 + C) * A := by
    have : 1 ≤ A := hlog
    nlinarith
  have hsqL : L ^ 2 ≤ (C * A) ^ 2 :=
    (sq_le_sq₀ hL hCA).mpr hLbound
  have hsqOne : (1 + L) ^ 2 ≤ ((1 + C) * A) ^ 2 :=
    (sq_le_sq₀ (by linarith) (by positivity)).mpr hOneCA
  have hfour :
      384 * L ^ 2 * (1 + L) ^ 2 ≤
        (384 * C ^ 2 * (1 + C) ^ 2) * A ^ 4 := by
    calc
      384 * L ^ 2 * (1 + L) ^ 2 ≤
          384 * (C * A) ^ 2 * ((1 + C) * A) ^ 2 := by gcongr
      _ = (384 * C ^ 2 * (1 + C) ^ 2) * A ^ 4 := by ring
  have hqpow : A ^ (2 * D) * q ^ 2 = 1 := by
    dsimp only [q, logarithmicTailTolerance, A]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hA.le, ← Real.rpow_add hA]
    norm_num only [Nat.cast_ofNat]
    rw [show 2 * D + -D * 2 = (0 : ℝ) by ring]
    simp
  have hpowAdd : A ^ (2 * D + 4) = A ^ (2 * D) * A ^ 4 := by
    rw [Real.rpow_add hA]
    exact congrArg (fun x : ℝ ↦ A ^ (2 * D) * x) (Real.rpow_natCast A 4)
  have hscaled :
      (384 * C ^ 2 * (1 + C) ^ 2) * A ^ 4 <
        (n : ℝ) ^ ((1 : ℝ) / 4) * q ^ 2 := by
    have hrate' :
        (384 * C ^ 2 * (1 + C) ^ 2) * A ^ (2 * D + 4) <
          (n : ℝ) ^ ((1 : ℝ) / 4) := by simpa only [A] using hrate
    have hmul := mul_lt_mul_of_pos_right hrate' (sq_pos_of_pos hq)
    calc
      (384 * C ^ 2 * (1 + C) ^ 2) * A ^ 4 =
          ((384 * C ^ 2 * (1 + C) ^ 2) * A ^ (2 * D + 4)) * q ^ 2 := by
        calc
          (384 * C ^ 2 * (1 + C) ^ 2) * A ^ 4 =
              (384 * C ^ 2 * (1 + C) ^ 2) * A ^ 4 * 1 := by ring
          _ = ((384 * C ^ 2 * (1 + C) ^ 2) * (A ^ (2 * D) * A ^ 4)) * q ^ 2 := by
            rw [← hqpow]
            ring
          _ = ((384 * C ^ 2 * (1 + C) ^ 2) * A ^ (2 * D + 4)) * q ^ 2 := by
            rw [hpowAdd]
      _ < (n : ℝ) ^ ((1 : ℝ) / 4) * q ^ 2 := hmul
  exact hfour.trans hscaled.le

end

end MMNNTrain
