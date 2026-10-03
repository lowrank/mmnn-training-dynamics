import MMNNTrain.Dynamics.Schedules.ManuscriptExponentLedger
import MMNNTrain.Initialization.EntryEvent.InitializationFullEntryTailRate

/-!
# Polylogarithmic room between the kick and the score threshold

At the manuscript exponent choices, the kick times the inverse-log score
radius eventually dominates any fixed multiple of `(log n)^2`. This is the
scalar room needed for the initial hidden disk envelope; its explicit bound
by such a power is a separate calibration step.
-/

namespace MMNNTrain

open Filter Topology

noncomputable section

/-- A strict exponent surplus lets kick times score dominate any fixed
quadratic-logarithmic envelope. -/
theorem eventually_const_mul_log_sq_le_kick_mul_score
    {zeta lambda : ℝ} (hslack : zeta + 2 < lambda) (K : ℝ) :
    ∀ᶠ n : ℕ in atTop,
      K * (Real.log (n : ℝ)) ^ 2 ≤
        (Real.log (n : ℝ)) ^ lambda * logarithmicTailTolerance n zeta := by
  have hexp : 0 < lambda - zeta - 2 := by linarith
  have hlog : Tendsto (fun n : ℕ ↦ Real.log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hpow : Tendsto
      (fun n : ℕ ↦ (Real.log (n : ℝ)) ^ (lambda - zeta - 2)) atTop atTop :=
    (tendsto_rpow_atTop hexp).comp hlog
  filter_upwards [hlog.eventually (eventually_gt_atTop 0),
    hpow.eventually (eventually_ge_atTop K)] with n hlogpos hK
  have hidentity :
      (Real.log (n : ℝ)) ^ (lambda - zeta - 2) *
          (Real.log (n : ℝ)) ^ 2 =
        (Real.log (n : ℝ)) ^ lambda * logarithmicTailTolerance n zeta := by
    unfold logarithmicTailTolerance
    calc
      (Real.log (n : ℝ)) ^ (lambda - zeta - 2) *
          (Real.log (n : ℝ)) ^ 2 =
        (Real.log (n : ℝ)) ^ (lambda - zeta - 2) *
          (Real.log (n : ℝ)) ^ (2 : ℝ) := by rw [Real.rpow_two]
      _ = (Real.log (n : ℝ)) ^ ((lambda - zeta - 2) + 2) := by
        rw [Real.rpow_add hlogpos]
      _ = (Real.log (n : ℝ)) ^ (lambda + -zeta) := by congr 1; ring
      _ = (Real.log (n : ℝ)) ^ lambda *
          (Real.log (n : ℝ)) ^ (-zeta) := by rw [Real.rpow_add hlogpos]
  calc
    K * (Real.log (n : ℝ)) ^ 2 ≤
        (Real.log (n : ℝ)) ^ (lambda - zeta - 2) *
          (Real.log (n : ℝ)) ^ 2 :=
      mul_le_mul_of_nonneg_right hK (sq_nonneg _)
    _ = _ := hidentity

/-- The manuscript exponent ledger has more than two powers of logarithm
between kick expansion and inverse-log score radius when `D ≥ 1`. -/
theorem eventually_const_mul_log_sq_le_manuscriptKickScore
    (zeta D delta K : ℝ) (hD : 1 ≤ D) (hdelta : 0 < delta) :
    ∀ᶠ n : ℕ in atTop,
      K * (Real.log (n : ℝ)) ^ 2 ≤
        (Real.log (n : ℝ)) ^ (manuscriptLambdaExponent zeta D delta) *
          logarithmicTailTolerance n zeta := by
  have htarget : 2 < manuscriptTargetExponent D delta := by
    unfold manuscriptTargetExponent manuscriptShellExponent
    linarith
  have hslack : zeta + 2 < manuscriptLambdaExponent zeta D delta := by
    have hle := manuscriptLambdaExponent_ge_target zeta D delta
    linarith
  exact eventually_const_mul_log_sq_le_kick_mul_score hslack K

end

end MMNNTrain
