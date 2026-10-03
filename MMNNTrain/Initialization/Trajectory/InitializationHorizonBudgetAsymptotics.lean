import MMNNTrain.Dynamics.Schedules.HorizonComparison
import MMNNTrain.Initialization.EntryEvent.InitializationFullEntryTailRate
import MMNNTrain.Dynamics.Schedules.ScheduleParameters
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
The eventual scalar horizon ledger from Step 5 of `MMNN_GD.tex`.

This file treats only the standard large-width logarithmic comparison.  It
does not assume a trajectory estimate or an initialization probability bound.
-/

namespace MMNNTrain

open Filter Topology

noncomputable section

private theorem eventually_const_add_mul_log_log_le_rpow
    (C zeta delta : ℝ) (hdelta : 0 < delta) :
    ∀ᶠ n : ℕ in atTop,
      C + zeta * Real.log (Real.log (n : ℝ)) + 2 ≤ (Real.log (n : ℝ)) ^ delta := by
  let L : ℕ → ℝ := fun n ↦ Real.log (n : ℝ)
  have hL : Tendsto L atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hsmallBase : (fun n : ℕ ↦ Real.log (L n) ^ (1 : ℝ)) =o[atTop]
      fun n ↦ (L n) ^ (delta / 2) :=
    (isLittleO_log_rpow_rpow_atTop (s := delta / 2) 1 (by linarith)).comp_tendsto hL
  have hsmall : (fun n : ℕ ↦ zeta * Real.log (L n)) =o[atTop]
      fun n ↦ (L n) ^ (delta / 2) := by
    simpa only [L, Function.comp_apply, Real.rpow_one] using
      hsmallBase.const_mul_left zeta
  have hpow : Tendsto (fun n : ℕ ↦ (L n) ^ (delta / 2)) atTop atTop :=
    (tendsto_rpow_atTop (by linarith)).comp hL
  have hconst : ∀ᶠ n : ℕ in atTop, C + 2 ≤ (L n) ^ (delta / 2) :=
    hpow.eventually (eventually_ge_atTop _)
  have hlarge : ∀ᶠ n : ℕ in atTop, 2 ≤ (L n) ^ (delta / 2) :=
    hpow.eventually (eventually_ge_atTop _)
  filter_upwards [hsmall.eventuallyLE, hconst, hlarge,
    hL.eventually (eventually_gt_atTop 0)] with n hsmall hconst hlarge hLpos
  have hhalfNonneg : 0 ≤ (L n) ^ (delta / 2) := Real.rpow_nonneg hLpos.le _
  have hterm : zeta * Real.log (L n) ≤ (L n) ^ (delta / 2) := by
    calc
      zeta * Real.log (L n) ≤ |zeta * Real.log (L n)| := le_abs_self _
      _ ≤ |(L n) ^ (delta / 2)| := by
        simpa only [Real.norm_eq_abs] using hsmall
      _ = (L n) ^ (delta / 2) := abs_of_nonneg hhalfNonneg
  have hsum : C + zeta * Real.log (L n) + 2 ≤ 2 * (L n) ^ (delta / 2) := by
    linarith
  have hpower : 2 * (L n) ^ (delta / 2) ≤ (L n) ^ delta := by
    have hdelta : (L n) ^ delta = (L n) ^ (delta / 2) * (L n) ^ (delta / 2) := by
      calc
        (L n) ^ delta = (L n) ^ (delta / 2 + delta / 2) := by
          congr 1
          ring
        _ = (L n) ^ (delta / 2) * (L n) ^ (delta / 2) := Real.rpow_add hLpos _ _
    rw [hdelta]
    nlinarith
  exact hsum.trans hpower

private theorem eventually_logarithmic_rate_horizon_budget
    (C a zeta delta : ℝ) (hC : 0 < C) (ha : 0 ≤ a) (hdelta : 0 < delta) :
    ∀ᶠ n : ℕ in atTop,
      (2 / ((1 / 2 : ℝ) * (Real.log (n : ℝ)) ^ (-a))) *
          Real.log (C / (Real.log (n : ℝ)) ^ (-zeta)) + 2 ≤
        (Real.log (n : ℝ)) ^ (a + delta) := by
  let L : ℕ → ℝ := fun n ↦ Real.log (n : ℝ)
  have hL : Tendsto L atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hinner := eventually_const_add_mul_log_log_le_rpow
    (Real.log C) zeta (delta / 2) (by linarith)
  have hhalf : Tendsto (fun n : ℕ ↦ (L n) ^ (delta / 2)) atTop atTop :=
    (tendsto_rpow_atTop (by linarith)).comp hL
  have hlarge : ∀ᶠ n : ℕ in atTop, 5 ≤ (L n) ^ (delta / 2) :=
    hhalf.eventually (eventually_ge_atTop _)
  filter_upwards [hinner, hlarge, hL.eventually (eventually_ge_atTop 1)]
    with n hinner hlarge hLone
  have hLpos : 0 < L n := zero_lt_one.trans_le hLone
  have hLa : 1 ≤ (L n) ^ a := by
    calc
      1 = (1 : ℝ) ^ a := by simp
      _ ≤ (L n) ^ a := Real.rpow_le_rpow (by norm_num) hLone ha
  have hlog : Real.log (C / (L n) ^ (-zeta)) =
      Real.log C + zeta * Real.log (L n) := by
    rw [Real.log_div hC.ne' (Real.rpow_pos_of_pos hLpos _).ne', Real.log_rpow hLpos]
    ring
  have hratio : 2 / ((1 / 2 : ℝ) * (L n) ^ (-a)) = 4 * (L n) ^ a := by
    rw [Real.rpow_neg hLpos.le]
    field_simp
    ring
  have hinner' : Real.log C + zeta * Real.log (L n) ≤ (L n) ^ (delta / 2) := by
    linarith
  have hproduct : 4 * (L n) ^ a *
      (Real.log C + zeta * Real.log (L n)) ≤ 4 * (L n) ^ a * (L n) ^ (delta / 2) := by
    gcongr
  have hpower : (L n) ^ (a + delta) =
      (L n) ^ a * ((L n) ^ (delta / 2) * (L n) ^ (delta / 2)) := by
    calc
      (L n) ^ (a + delta) = (L n) ^ a * (L n) ^ delta := Real.rpow_add hLpos _ _
      _ = (L n) ^ a * ((L n) ^ (delta / 2) * (L n) ^ (delta / 2)) := by
        congr 1
        calc
          (L n) ^ delta = (L n) ^ (delta / 2 + delta / 2) := by
            congr 1
            ring
          _ = (L n) ^ (delta / 2) * (L n) ^ (delta / 2) := Real.rpow_add hLpos _ _
  have hLaNonneg : 0 ≤ (L n) ^ a := le_trans zero_le_one hLa
  have hhalfNonneg : 0 ≤ (L n) ^ (delta / 2) := Real.rpow_nonneg hLpos.le _
  have hLaHalf : 5 ≤ (L n) ^ a * (L n) ^ (delta / 2) := by
    calc
      5 = 1 * 5 := by norm_num
      _ ≤ (L n) ^ a * 5 := mul_le_mul_of_nonneg_right hLa (by norm_num)
      _ ≤ (L n) ^ a * (L n) ^ (delta / 2) :=
        mul_le_mul_of_nonneg_left hlarge hLaNonneg
  have hhalfMinus : 1 ≤ (L n) ^ (delta / 2) - 4 := by linarith
  have hquadratic : 2 ≤ (L n) ^ a * (L n) ^ (delta / 2) *
      ((L n) ^ (delta / 2) - 4) := by
    calc
      2 ≤ 5 * 1 := by norm_num
      _ ≤ 5 * ((L n) ^ (delta / 2) - 4) :=
        mul_le_mul_of_nonneg_left hhalfMinus (by norm_num)
      _ ≤ (L n) ^ a * (L n) ^ (delta / 2) * ((L n) ^ (delta / 2) - 4) :=
        mul_le_mul_of_nonneg_right hLaHalf (by linarith)
  have hmargin : 4 * (L n) ^ a * (L n) ^ (delta / 2) + 2 ≤
      (L n) ^ a * ((L n) ^ (delta / 2) * (L n) ^ (delta / 2)) := by
    have hfactor : (L n) ^ a * (L n) ^ (delta / 2) * ((L n) ^ (delta / 2) - 4) =
        (L n) ^ a * ((L n) ^ (delta / 2) * (L n) ^ (delta / 2)) -
          4 * (L n) ^ a * (L n) ^ (delta / 2) := by ring
    have : 2 ≤ (L n) ^ a * ((L n) ^ (delta / 2) * (L n) ^ (delta / 2)) -
        4 * (L n) ^ a * (L n) ^ (delta / 2) := by
      rw [← hfactor]
      exact hquadratic
    linarith
  calc
    (2 / ((1 / 2 : ℝ) * (L n) ^ (-a))) * Real.log (C / (L n) ^ (-zeta)) + 2 =
        4 * (L n) ^ a * (Real.log C + zeta * Real.log (L n)) + 2 := by rw [hratio, hlog]
    _ ≤ 4 * (L n) ^ a * (L n) ^ (delta / 2) + 2 := by
      simpa only [add_comm] using add_le_add_right hproduct 2
    _ ≤ (L n) ^ (a + delta) := by simpa only [hpower] using hmargin

/-- The paper's post-entry learning-rate and spectral-scale choices satisfy
the scalar logarithmic-horizon budget eventually. This is Step 5 of the
parameter ledger; all probabilistic and stopped-region inputs remain separate. -/
theorem eventually_selected_horizon_budget_parameters
    (Kanc Q lambda deltaExp zeta energyCap : ℝ)
    (hKanc : 0 ≤ Kanc) (hQ : 0 < Q) (hlambda : 0 < lambda)
    (hdelta : 0 < deltaExp) (henergyCap : 0 < energyCap) :
    ∀ᶠ n : ℕ in atTop,
      (2 / (etaInfinity n (selectedStepExponent Kanc deltaExp) *
          ((n : ℝ) * (Real.log (n : ℝ)) ^ (-(Q + lambda))) / 2)) *
          Real.log (2 * energyCap / logarithmicTailTolerance n zeta) + 2 ≤
        (Real.log (n : ℝ)) ^ selectedTimeExponent Kanc Q lambda deltaExp := by
  let stepExponent : ℝ := selectedStepExponent Kanc deltaExp
  let rateExponent : ℝ := stepExponent + Q + lambda
  have hrateExponent : 0 ≤ rateExponent := by
    dsimp only [rateExponent, stepExponent, selectedStepExponent]
    linarith
  have hcore := eventually_logarithmic_rate_horizon_budget
    (2 * energyCap) rateExponent zeta deltaExp (by positivity) hrateExponent hdelta
  filter_upwards [eventually_gt_atTop 1, hcore] with n hn hcore
  let L : ℝ := Real.log (n : ℝ)
  have hn0 : n ≠ 0 := Nat.ne_of_gt (Nat.zero_lt_of_lt hn)
  have hLpos : 0 < L := by
    dsimp only [L]
    exact Real.log_pos (by exact_mod_cast hn)
  have hrateCore :
      (1 / ((n : ℝ) * L ^ stepExponent)) * ((n : ℝ) * L ^ (-(Q + lambda))) / 2 =
        (1 / 2 : ℝ) * L ^ (-(stepExponent + (Q + lambda))) := by
    have hnReal : (n : ℝ) ≠ 0 := by exact_mod_cast hn0
    rw [show -(stepExponent + (Q + lambda)) = -stepExponent + -(Q + lambda) by ring,
      Real.rpow_add hLpos, Real.rpow_neg hLpos.le stepExponent]
    field_simp
  have hrate : etaInfinity n stepExponent * ((n : ℝ) * L ^ (-(Q + lambda))) / 2 =
      (1 / 2 : ℝ) * L ^ (-rateExponent) := by
    calc
      etaInfinity n stepExponent * ((n : ℝ) * L ^ (-(Q + lambda))) / 2 =
          (1 / ((n : ℝ) * L ^ stepExponent)) * ((n : ℝ) * L ^ (-(Q + lambda))) / 2 := by
            rfl
      _ = (1 / 2 : ℝ) * L ^ (-(stepExponent + (Q + lambda))) := hrateCore
      _ = (1 / 2 : ℝ) * L ^ (-rateExponent) := by
        have hexponent : -(stepExponent + (Q + lambda)) = -rateExponent := by
          dsimp only [rateExponent]
          ring
        rw [hexponent]
  have htime : rateExponent + deltaExp = selectedTimeExponent Kanc Q lambda deltaExp := by
    dsimp only [rateExponent, stepExponent, selectedTimeExponent, selectedStepExponent]
  have hfinal :
      (2 / (etaInfinity n stepExponent *
          ((n : ℝ) * L ^ (-(Q + lambda))) / 2)) *
          Real.log (2 * energyCap / L ^ (-zeta)) + 2 ≤
        L ^ selectedTimeExponent Kanc Q lambda deltaExp := by
    calc
      (2 / (etaInfinity n stepExponent *
          ((n : ℝ) * L ^ (-(Q + lambda))) / 2)) *
          Real.log (2 * energyCap / L ^ (-zeta)) + 2 =
          (2 / ((1 / 2 : ℝ) * L ^ (-rateExponent))) *
            Real.log (2 * energyCap / L ^ (-zeta)) + 2 := by rw [hrate]
      _ ≤ L ^ (rateExponent + deltaExp) := hcore
      _ = L ^ selectedTimeExponent Kanc Q lambda deltaExp := by rw [htime]
  simpa only [stepExponent, L, logarithmicTailTolerance] using hfinal

/-- The stopped-region selector needs one rather than two units of additive
slack, so it follows directly from the source-indexed horizon budget. -/
theorem eventually_selected_stopped_horizon_budget_parameters
    (Kanc Q lambda deltaExp zeta energyCap : ℝ)
    (hKanc : 0 ≤ Kanc) (hQ : 0 < Q) (hlambda : 0 < lambda)
    (hdelta : 0 < deltaExp) (henergyCap : 0 < energyCap) :
    ∀ᶠ n : ℕ in atTop,
      (2 / (etaInfinity n (selectedStepExponent Kanc deltaExp) *
          ((n : ℝ) * (Real.log (n : ℝ)) ^ (-(Q + lambda))) / 2)) *
          Real.log (2 * energyCap / logarithmicTailTolerance n zeta) + 1 ≤
        (Real.log (n : ℝ)) ^ selectedTimeExponent Kanc Q lambda deltaExp := by
  filter_upwards [eventually_selected_horizon_budget_parameters
    Kanc Q lambda deltaExp zeta energyCap hKanc hQ hlambda hdelta henergyCap] with n hn
  linarith

end

end MMNNTrain
