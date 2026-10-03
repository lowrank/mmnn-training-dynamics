import MMNNTrain.Dynamics.Schedules.ExponentLedger
import MMNNTrain.Dynamics.Descent.ManuscriptScalarCandidate

/-!
The selected logarithmic exponents instantiate the scalar post-entry schedule.
This module keeps the exponent positivity assumptions explicit and delegates
the eventual rate bounds to the generic manuscript-scale lemma.
-/

namespace MMNNTrain

open Filter Topology

/-- The selected `Q` exponent is positive under nonnegative base exponents
and positive slack. -/
theorem selectedQExponent_pos
    {zeta Keff deltaExp : ℝ}
    (hzeta : 0 ≤ zeta) (hKeff : 0 ≤ Keff) (hdelta : 0 < deltaExp) :
    0 < selectedQExponent zeta Keff deltaExp := by
  simp only [selectedQExponent]
  linarith

/-- The selected `lambda` exponent is positive when all ledger base exponents
are nonnegative and the slack is positive. -/
theorem selectedLambdaExponent_pos
    {zeta Ktgt Ksh deltaExp : ℝ}
    (hzeta : 0 ≤ zeta) (hKtgt : 0 ≤ Ktgt) (hKsh : 0 ≤ Ksh)
    (hdelta : 0 < deltaExp) :
    0 < selectedLambdaExponent zeta Ktgt Ksh deltaExp := by
  have hleft : 0 < zeta + Ktgt + deltaExp := by
    linarith
  have hright : 0 < 2 * Ksh + (1 / 2) + deltaExp := by
    linarith
  rw [selectedLambdaExponent]
  rcases le_total (zeta + Ktgt + deltaExp) (2 * Ksh + (1 / 2) + deltaExp) with h | h
  · rw [max_eq_right h]
    exact hright
  · rw [max_eq_left h]
    exact hleft

/-- The selected post-entry step exponent is nonnegative under a nonnegative
anchor exponent and positive slack. -/
theorem selectedStepExponent_nonneg
    {Kanc deltaExp : ℝ} (hKanc : 0 ≤ Kanc) (hdelta : 0 < deltaExp) :
    0 ≤ selectedStepExponent Kanc deltaExp := by
  simp only [selectedStepExponent]
  linarith

/-- The generic eventual ridge-scale schedule bound instantiated with the
selected `Q`, `lambda`, and post-entry step exponents. -/
theorem eventually_selectedManuscriptRidgeScale_schedule_bounds
    {zeta Keff Ktgt Ksh Kanc deltaExp : ℝ}
    (hzeta : 0 ≤ zeta) (hKeff : 0 ≤ Keff)
    (hKtgt : 0 ≤ Ktgt) (hKsh : 0 ≤ Ksh) (hKanc : 0 ≤ Kanc)
    (hdelta : 0 < deltaExp) :
    ∀ᶠ n : ℕ in atTop,
      1 < n ∧
        etaInfinity n (selectedStepExponent Kanc deltaExp) *
            ((n : ℝ) * manuscriptRidgeScale n
              (selectedQExponent zeta Keff deltaExp)
              (selectedLambdaExponent zeta Ktgt Ksh deltaExp)) ≤ 1 / 4 ∧
        etaInfinity n (selectedStepExponent Kanc deltaExp) *
            ((n : ℝ) * manuscriptRidgeScale n
              (selectedQExponent zeta Keff deltaExp)
              (selectedLambdaExponent zeta Ktgt Ksh deltaExp)) / 2 ≤ 1 := by
  apply eventually_manuscriptRidgeScale_schedule_bounds
  · exact add_pos
      (selectedQExponent_pos hzeta hKeff hdelta)
      (selectedLambdaExponent_pos hzeta hKtgt hKsh hdelta)
  · exact selectedStepExponent_nonneg hKanc hdelta

end MMNNTrain
