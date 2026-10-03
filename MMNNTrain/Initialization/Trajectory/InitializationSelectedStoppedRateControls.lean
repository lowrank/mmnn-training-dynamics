import MMNNTrain.Dynamics.Schedules.ExponentLedger
import MMNNTrain.Dynamics.Schedules.ScheduleParameters

/-!
The selected schedule's scalar stopped-dynamics controls.

This module only handles the explicit width/rate algebra: the limiting rate
is eventually below the first kick, the spectral scale is positive, and the
two small-product controls required by the stopped certificate hold.  It
does not assert candidate-ball containment or any analytic event estimate.
-/

namespace MMNNTrain

open Filter Topology

noncomputable section

/-- The concrete selected `etaInfinity` and `nmu` eventually satisfy every
scalar rate premise of the stopped-region certificate. -/
theorem eventually_selected_stopped_rate_controls
    {r : ℕ} (expansion Kanc Q lambda deltaExp : ℝ)
    (hr : 0 < r) (hexpansion : 0 < expansion)
    (hKanc : 0 ≤ Kanc) (hQ : 0 < Q) (hlambda : 0 < lambda)
    (hdelta : 0 < deltaExp) :
    ∀ᶠ n : ℕ in atTop,
      1 < n ∧
      0 < etaInfinity n (selectedStepExponent Kanc deltaExp) ∧
      etaInfinity n (selectedStepExponent Kanc deltaExp) < etaKick n r expansion ∧
      0 < (n : ℝ) * (Real.log (n : ℝ)) ^ (-(Q + lambda)) ∧
      etaInfinity n (selectedStepExponent Kanc deltaExp) *
          ((n : ℝ) * (Real.log (n : ℝ)) ^ (-(Q + lambda))) / 2 ≤ 1 ∧
      etaInfinity n (selectedStepExponent Kanc deltaExp) *
          ((n : ℝ) * (Real.log (n : ℝ)) ^ (-(Q + lambda))) ≤ 1 / 4 := by
  let stepExponent : ℝ := selectedStepExponent Kanc deltaExp
  let rateExponent : ℝ := stepExponent + Q + lambda
  have hstepExponent : 0 < stepExponent := by
    dsimp only [stepExponent, selectedStepExponent]
    linarith
  have hrateExponent : 0 < rateExponent := by
    dsimp only [rateExponent]
    linarith
  have hkick := eventually_etaInfinity_lt_etaKick hr hexpansion hstepExponent
  have hlog : Tendsto (fun n : ℕ ↦ Real.log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hproduct_zero : Tendsto
      (fun n : ℕ ↦ (Real.log (n : ℝ)) ^ (-rateExponent)) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop hrateExponent).comp hlog
  have hproduct_small : ∀ᶠ n : ℕ in atTop,
      (Real.log (n : ℝ)) ^ (-rateExponent) < 1 / 4 :=
    hproduct_zero.eventually (Iio_mem_nhds (by norm_num))
  filter_upwards [hkick, hproduct_small] with n ⟨hn, heta, hlt⟩ hsmall
  have hn0 : n ≠ 0 := Nat.ne_of_gt (Nat.zero_lt_of_lt hn)
  have hnReal : (n : ℝ) ≠ 0 := by exact_mod_cast hn0
  have hnRealPos : 0 < (n : ℝ) := by exact_mod_cast (Nat.zero_lt_of_lt hn)
  have hlogPos : 0 < Real.log (n : ℝ) :=
    Real.log_pos (by exact_mod_cast hn)
  have hproduct :
      etaInfinity n stepExponent * ((n : ℝ) * (Real.log (n : ℝ)) ^ (-(Q + lambda))) =
        (Real.log (n : ℝ)) ^ (-rateExponent) := by
    unfold etaInfinity
    rw [show -rateExponent = -stepExponent + -(Q + lambda) by
      dsimp only [rateExponent]
      ring, Real.rpow_add hlogPos,
      Real.rpow_neg hlogPos.le stepExponent]
    field_simp [hnReal]
  have hproduct_le :
      etaInfinity n stepExponent * ((n : ℝ) * (Real.log (n : ℝ)) ^ (-(Q + lambda))) ≤
        1 / 4 := by
    rw [hproduct]
    exact hsmall.le
  have hnmu : 0 < (n : ℝ) * (Real.log (n : ℝ)) ^ (-(Q + lambda)) := by
    exact mul_pos hnRealPos (Real.rpow_pos_of_pos hlogPos _)
  have hrate :
      etaInfinity n stepExponent *
          ((n : ℝ) * (Real.log (n : ℝ)) ^ (-(Q + lambda))) / 2 ≤ 1 := by
    nlinarith [hproduct_le]
  exact ⟨hn, heta, hlt, hnmu, hrate, hproduct_le⟩

end

end MMNNTrain
