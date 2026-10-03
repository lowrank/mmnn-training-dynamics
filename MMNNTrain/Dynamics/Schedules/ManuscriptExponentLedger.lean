import MMNNTrain.Initialization.Trajectory.InitializationSelectedStoppedRateControls
import Mathlib.Tactic

/-!
# Explicit exponent ledger from the manuscript

This file records the dependency-ordered logarithmic exponents used in the
final scalar compatibility check.  Keeping these as definitions prevents the
eventual endgame from repeatedly unfolding an informal choice of exponents.
-/

namespace MMNNTrain

noncomputable section

def manuscriptShellExponent (D delta : ℝ) : ℝ := D / 3 + delta

def manuscriptEffectiveExponent (D delta : ℝ) : ℝ :=
  2 * manuscriptShellExponent D delta

def manuscriptTargetExponent (D delta : ℝ) : ℝ :=
  10 * manuscriptShellExponent D delta

def manuscriptQExponent (zeta D delta : ℝ) : ℝ :=
  (3 / 2 : ℝ) * (zeta + manuscriptEffectiveExponent D delta) + delta

def manuscriptLambdaExponent (zeta D delta : ℝ) : ℝ :=
  max (zeta + manuscriptTargetExponent D delta + delta)
    (2 * manuscriptShellExponent D delta + 1 / 2 + delta)

def manuscriptAnchorExponent (zeta D delta : ℝ) : ℝ :=
  max 1 (manuscriptLambdaExponent zeta D delta)

def manuscriptRankExponent (zeta D delta : ℝ) : ℝ :=
  4 * manuscriptAnchorExponent zeta D delta +
    3 * manuscriptQExponent zeta D delta +
    3 * manuscriptLambdaExponent zeta D delta + zeta + delta

def manuscriptStepExponent (zeta D delta : ℝ) : ℝ :=
  2 * manuscriptAnchorExponent zeta D delta + delta

def manuscriptTimeExponent (zeta D delta : ℝ) : ℝ :=
  manuscriptStepExponent zeta D delta +
    manuscriptQExponent zeta D delta +
    manuscriptLambdaExponent zeta D delta + delta

theorem manuscriptShellExponent_pos {D delta : ℝ}
    (hD : 0 < D) (hdelta : 0 < delta) :
    0 < manuscriptShellExponent D delta := by
  unfold manuscriptShellExponent
  positivity

theorem manuscriptEffectiveExponent_pos {D delta : ℝ}
    (hD : 0 < D) (hdelta : 0 < delta) :
    0 < manuscriptEffectiveExponent D delta := by
  unfold manuscriptEffectiveExponent
  exact mul_pos (by norm_num) (manuscriptShellExponent_pos hD hdelta)

theorem manuscriptTargetExponent_pos {D delta : ℝ}
    (hD : 0 < D) (hdelta : 0 < delta) :
    0 < manuscriptTargetExponent D delta := by
  unfold manuscriptTargetExponent
  exact mul_pos (by norm_num) (manuscriptShellExponent_pos hD hdelta)

theorem manuscriptQExponent_pos {zeta D delta : ℝ}
    (hzeta : 0 < zeta) (hD : 0 < D) (hdelta : 0 < delta) :
    0 < manuscriptQExponent zeta D delta := by
  unfold manuscriptQExponent
  have := manuscriptEffectiveExponent_pos hD hdelta
  positivity

theorem manuscriptLambdaExponent_ge_target (zeta D delta : ℝ) :
    zeta + manuscriptTargetExponent D delta + delta ≤
      manuscriptLambdaExponent zeta D delta := by
  exact le_max_left _ _

theorem manuscriptLambdaExponent_ge_shell (zeta D delta : ℝ) :
    2 * manuscriptShellExponent D delta + 1 / 2 + delta ≤
      manuscriptLambdaExponent zeta D delta := by
  exact le_max_right _ _

theorem manuscriptLambdaExponent_pos {zeta D delta : ℝ}
    (hzeta : 0 < zeta) (hD : 0 < D) (hdelta : 0 < delta) :
    0 < manuscriptLambdaExponent zeta D delta := by
  have ht := manuscriptTargetExponent_pos hD hdelta
  have hle := manuscriptLambdaExponent_ge_target zeta D delta
  linarith

theorem one_le_manuscriptAnchorExponent (zeta D delta : ℝ) :
    1 ≤ manuscriptAnchorExponent zeta D delta :=
  le_max_left _ _

theorem manuscriptLambdaExponent_le_anchor (zeta D delta : ℝ) :
    manuscriptLambdaExponent zeta D delta ≤
      manuscriptAnchorExponent zeta D delta :=
  le_max_right _ _

theorem manuscriptRankExponent_pos {zeta D delta : ℝ}
    (hzeta : 0 < zeta) (hD : 0 < D) (hdelta : 0 < delta) :
    0 < manuscriptRankExponent zeta D delta := by
  unfold manuscriptRankExponent
  have hanchor := one_le_manuscriptAnchorExponent zeta D delta
  have hQ := manuscriptQExponent_pos hzeta hD hdelta
  have hlambda := manuscriptLambdaExponent_pos hzeta hD hdelta
  positivity

theorem manuscriptRankExponent_strict_margin {zeta D delta : ℝ}
    (hdelta : 0 < delta) :
    4 * manuscriptAnchorExponent zeta D delta +
        3 * manuscriptQExponent zeta D delta +
        3 * manuscriptLambdaExponent zeta D delta + zeta <
      manuscriptRankExponent zeta D delta := by
  unfold manuscriptRankExponent
  linarith

theorem manuscriptStepExponent_eq_selectedStepExponent (zeta D delta : ℝ) :
    manuscriptStepExponent zeta D delta =
      selectedStepExponent (manuscriptAnchorExponent zeta D delta) delta := rfl

theorem two_anchor_lt_manuscriptStepExponent {zeta D delta : ℝ}
    (hdelta : 0 < delta) :
    2 * manuscriptAnchorExponent zeta D delta <
      manuscriptStepExponent zeta D delta := by
  unfold manuscriptStepExponent
  linarith

theorem manuscriptStepExponent_pos {zeta D delta : ℝ}
    (hdelta : 0 < delta) :
    0 < manuscriptStepExponent zeta D delta := by
  unfold manuscriptStepExponent
  have hanchor := one_le_manuscriptAnchorExponent zeta D delta
  linarith

theorem manuscriptTimeExponent_strict_horizon_margin {zeta D delta : ℝ}
    (hdelta : 0 < delta) :
    manuscriptStepExponent zeta D delta +
        manuscriptQExponent zeta D delta +
        manuscriptLambdaExponent zeta D delta <
      manuscriptTimeExponent zeta D delta := by
  unfold manuscriptTimeExponent
  linarith

/-- The numerical example displayed after the final scalar lemma in the
manuscript. -/
theorem manuscriptExponentLedger_unit_example :
    manuscriptShellExponent 1 (1 / 4) = 7 / 12 ∧
    manuscriptQExponent 1 1 (1 / 4) = 7 / 2 ∧
    manuscriptLambdaExponent 1 1 (1 / 4) = 85 / 12 ∧
    manuscriptRankExponent 1 1 (1 / 4) = 184 / 3 ∧
    manuscriptStepExponent 1 1 (1 / 4) = 173 / 12 ∧
    manuscriptTimeExponent 1 1 (1 / 4) = 101 / 4 := by
  norm_num [manuscriptShellExponent, manuscriptEffectiveExponent,
    manuscriptTargetExponent, manuscriptQExponent, manuscriptLambdaExponent,
    manuscriptAnchorExponent, manuscriptRankExponent, manuscriptStepExponent,
    manuscriptTimeExponent, max_eq_left, max_eq_right]

end

end MMNNTrain
