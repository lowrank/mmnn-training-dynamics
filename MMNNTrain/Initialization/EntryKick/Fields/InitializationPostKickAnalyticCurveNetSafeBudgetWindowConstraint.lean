import MMNNTrain.Initialization.EntryKick.Fields.InitializationPostKickAnalyticCurveNetSafeBudgetSchedule
import MMNNTrain.Dynamics.Schedules.ExponentLedger

/-!
# Necessary window constraints for the safe population parametrix

The local Taylor calibration and the Gaussian-tail truncation use the same
normalized window `U / scale`.  This file records the resulting necessary
scalar compatibility condition.  It is useful when auditing a proposed
logarithmic schedule: a tail exponent tending to infinity cannot be asserted
independently of the coarse Taylor curvature envelope.
-/

namespace MMNNTrain

noncomputable section

/-- The local Taylor calibration forces an upper bound on the normalized
window after discarding its nonnegative quadratic contribution. -/
theorem four_mul_normalizedWindow_le_of_localCalibration
    {M upper q lower : ℝ}
    (hM : 0 ≤ M) (hupper : 0 ≤ upper) (hq : 0 ≤ q)
    (hcalibration :
      M * (2 * q * upper + M * q ^ 2) ≤ lower / 2) :
    4 * M * upper * q ≤ lower := by
  have hquadratic : 0 ≤ M * q ^ 2 := mul_nonneg hM (sq_nonneg q)
  have hlinear : 2 * M * q * upper ≤ lower / 2 := by
    calc
      2 * M * q * upper ≤ M * (2 * q * upper + M * q ^ 2) := by
        nlinarith
      _ ≤ lower / 2 := hcalibration
  nlinarith

/-- Any requested lower bound `T` on the Gaussian-tail exponent must obey
this division-free cubic compatibility inequality. -/
theorem gaussianTailExponent_compatibility_of_localCalibration
    {r : ℕ} {M upper q lower T : ℝ}
    (hr : r ≠ 0) (hM : 0 ≤ M) (hupper : 0 ≤ upper)
    (hq : 0 ≤ q) (hlower : 0 ≤ lower) (hT : 0 ≤ T)
    (hcalibration :
      M * (2 * q * upper + M * q ^ 2) ≤ lower / 2)
    (htail : T ≤ lower * q ^ 2 / (12 * (r : ℝ))) :
    192 * (r : ℝ) * M ^ 2 * upper ^ 2 * T ≤ lower ^ 3 := by
  have hrpos : 0 < (r : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hr
  have hwindow := four_mul_normalizedWindow_le_of_localCalibration
    hM hupper hq hcalibration
  have hleft : 0 ≤ 4 * M * upper * q := by positivity
  have hsquare : (4 * M * upper * q) ^ 2 ≤ lower ^ 2 :=
    (sq_le_sq₀ hleft hlower).2 hwindow
  have htail' : 12 * (r : ℝ) * T ≤ lower * q ^ 2 := by
    simpa only [mul_comm] using
      (le_div_iff₀ (show 0 < 12 * (r : ℝ) by positivity)).mp htail
  nlinarith [mul_nonneg (sq_nonneg M) (sq_nonneg upper)]

/-- Scalar margin for the cubic window constraint under the proposed power
scales. If `r ~ (log n)^R`, the chord lower scale has exponent
`R + 2λ - 2D - 8`, the curvature/remainder scale has exponent
`R/2 + λ + Ksh`, and the chord upper scale has exponent
`R/2 + λ + Kupper`, then the available Gaussian-tail exponent has margin
`2λ - 6D - 2Kupper - 2Ksh - 24`. This checks only that exponent arithmetic;
the analytic scale bounds still have to be proved separately. -/
theorem selectedLambdaExponent_positive_safeWindowPowerMargin
    {zeta Ktgt Ksh deltaExp D Kupper : ℝ}
    (hdeltaExp : 0 < deltaExp)
    (hKsh : 3 * D + Kupper + 12 ≤ Ksh) :
    0 < 2 * selectedLambdaExponent zeta Ktgt Ksh deltaExp -
      6 * D - 2 * Kupper - 2 * Ksh - 24 := by
  have hlambda : 2 * Ksh + 1 / 2 + deltaExp ≤
      selectedLambdaExponent zeta Ktgt Ksh deltaExp := by
    unfold selectedLambdaExponent
    exact le_max_right _ _
  nlinarith

namespace RealTrigPolynomial

/-- Specialization to the exact full-entry curvature envelope used by the
concrete post-kick population parametrix. -/
theorem initializationPostFirstKick_normalizedWindow_le_of_calibration
    {n r : ℕ} (hr : r ≠ 0)
    (B A W H : ℝ) (hB : 0 ≤ B) (hA : 0 ≤ A)
    (hW : 0 ≤ W) (hH : 0 ≤ H)
    (target : RealTrigPolynomial) (expansion : ℝ)
    {lower upper scale U : ℝ}
    (hupper : 0 ≤ upper) (hscale : 0 < scale) (hU : 0 ≤ U)
    (hcalibration :
      let M := 2 * Real.sqrt (r : ℝ) * ((n : ℝ) *
        postFirstKickHiddenWeightCoordinateUpper n r B A W H target expansion)
      M * (2 * (U / scale) * upper + M * (U / scale) ^ 2) ≤
        (Real.sqrt lower) ^ 2 / 2) :
    let M := 2 * Real.sqrt (r : ℝ) * ((n : ℝ) *
      postFirstKickHiddenWeightCoordinateUpper n r B A W H target expansion)
    4 * M * upper * (U / scale) ≤ (Real.sqrt lower) ^ 2 := by
  let M := 2 * Real.sqrt (r : ℝ) * ((n : ℝ) *
    postFirstKickHiddenWeightCoordinateUpper n r B A W H target expansion)
  have hP : 0 ≤
      postFirstKickHiddenWeightCoordinateUpper n r B A W H target expansion :=
    postFirstKickHiddenWeightCoordinateUpper_nonneg
      n r B A W H target expansion hB hA hW hH
  have hM : 0 ≤ M := by
    dsimp only [M]
    positivity
  have hq : 0 ≤ U / scale := div_nonneg hU hscale.le
  exact four_mul_normalizedWindow_le_of_localCalibration
    hM hupper hq hcalibration

/-- Consequently, achieving a Gaussian exponent `T` with the exact local
calibration requires the displayed cubic inequality.  This is the condition
that a logarithmic parameter ledger must actually verify. -/
theorem initializationPostFirstKick_gaussianTailExponent_compatibility
    {n r : ℕ} (hr : r ≠ 0)
    (B A W H : ℝ) (hB : 0 ≤ B) (hA : 0 ≤ A)
    (hW : 0 ≤ W) (hH : 0 ≤ H)
    (target : RealTrigPolynomial) (expansion : ℝ)
    {lower upper scale U T : ℝ}
    (hlower : 0 ≤ lower) (hupper : 0 ≤ upper)
    (hscale : 0 < scale) (hU : 0 ≤ U) (hT : 0 ≤ T)
    (hcalibration :
      let M := 2 * Real.sqrt (r : ℝ) * ((n : ℝ) *
        postFirstKickHiddenWeightCoordinateUpper n r B A W H target expansion)
      M * (2 * (U / scale) * upper + M * (U / scale) ^ 2) ≤
        (Real.sqrt lower) ^ 2 / 2)
    (htail : T ≤ lower * (U / scale) ^ 2 / (12 * (r : ℝ))) :
    let M := 2 * Real.sqrt (r : ℝ) * ((n : ℝ) *
      postFirstKickHiddenWeightCoordinateUpper n r B A W H target expansion)
    192 * (r : ℝ) * M ^ 2 * upper ^ 2 * T ≤ lower ^ 3 := by
  let M := 2 * Real.sqrt (r : ℝ) * ((n : ℝ) *
    postFirstKickHiddenWeightCoordinateUpper n r B A W H target expansion)
  have hP : 0 ≤
      postFirstKickHiddenWeightCoordinateUpper n r B A W H target expansion :=
    postFirstKickHiddenWeightCoordinateUpper_nonneg
      n r B A W H target expansion hB hA hW hH
  have hM : 0 ≤ M := by
    dsimp only [M]
    positivity
  have hq : 0 ≤ U / scale := div_nonneg hU hscale.le
  have hcalibration' :
      M * (2 * (U / scale) * upper + M * (U / scale) ^ 2) ≤ lower / 2 := by
    simpa only [Real.sq_sqrt hlower] using hcalibration
  exact gaussianTailExponent_compatibility_of_localCalibration
    hr hM hupper hq hlower hT hcalibration' htail

end RealTrigPolynomial

end

end MMNNTrain
