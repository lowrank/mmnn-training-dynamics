import Mathlib.Tactic

/-!
The ordered scalar choices in Lemma `lem: final scalar check` of
`MMNN_GD.tex`.  This module deliberately proves only algebraic consequences
of the displayed ledger; analytic constants such as `K_tgt` remain inputs
until their source lemmas are formalized.
-/

namespace MMNNTrain

/-- The shell exponent chosen before all entry and trajectory parameters. -/
noncomputable def selectedShellExponent (D deltaExp : ℝ) : ℝ :=
  D / 3 + deltaExp

/-- The effective-dimension/profile exponent from the shell exponent. -/
def selectedEffectiveExponent (Ksh : ℝ) : ℝ := 2 * Ksh

/-- The target-parametrix exponent from the shell exponent. -/
def selectedTargetExponent (Ksh : ℝ) : ℝ := 10 * Ksh

/-- The `Q` choice in `final entry checklist`. -/
noncomputable def selectedQExponent (zeta Keff deltaExp : ℝ) : ℝ :=
  (3 / 2) * (zeta + Keff) + deltaExp

/-- The `lambda` choice in `final entry checklist`. -/
noncomputable def selectedLambdaExponent (zeta Ktgt Ksh deltaExp : ℝ) : ℝ :=
  max (zeta + Ktgt + deltaExp) (2 * Ksh + (1 / 2) + deltaExp)

/-- The anchor exponent used by the terminal radius estimates. -/
def selectedAnchorExponent (lambda : ℝ) : ℝ := max 1 lambda

/-- Equation `final R inequality`. -/
def selectedRankExponent
    (Kanc Q lambda zeta deltaExp : ℝ) : ℝ :=
  4 * Kanc + 3 * Q + 3 * lambda + zeta + deltaExp

/-- Equation `final Meta inequality`. -/
def selectedStepExponent (Kanc deltaExp : ℝ) : ℝ :=
  2 * Kanc + deltaExp

/-- Equation `final time inequality`. -/
def selectedTimeExponent
    (Kanc Q lambda deltaExp : ℝ) : ℝ :=
  selectedStepExponent Kanc deltaExp + Q + lambda + deltaExp

/-- `Q` has the strict entry margin required by the effective-dimension
estimate. -/
theorem selectedQExponent_strict_margin
    {zeta Keff deltaExp : ℝ} (hdelta : 0 < deltaExp) :
    (3 / 2) * (zeta + Keff) < selectedQExponent zeta Keff deltaExp := by
  simp only [selectedQExponent]
  linarith

/-- `lambda` covers the target-parametrix entry requirement. -/
theorem selectedLambdaExponent_target_margin
    {zeta Ktgt Ksh deltaExp : ℝ} (hdelta : 0 < deltaExp) :
    zeta + Ktgt < selectedLambdaExponent zeta Ktgt Ksh deltaExp := by
  apply lt_of_lt_of_le
    (by linarith : zeta + Ktgt < zeta + Ktgt + deltaExp)
  exact le_max_left _ _

/-- `lambda` also covers the shell-coordinate entry requirement. -/
theorem selectedLambdaExponent_shell_margin
    {zeta Ktgt Ksh deltaExp : ℝ} (hdelta : 0 < deltaExp) :
    2 * Ksh + (1 / 2) < selectedLambdaExponent zeta Ktgt Ksh deltaExp := by
  apply lt_of_lt_of_le
    (by linarith : 2 * Ksh + (1 / 2) < 2 * Ksh + (1 / 2) + deltaExp)
  exact le_max_right _ _

/-- The anchor dominates the selected scale. -/
theorem lambda_le_selectedAnchorExponent (lambda : ℝ) :
    lambda ≤ selectedAnchorExponent lambda :=
  le_max_right _ _

/-- The explicit ledger printed in the manuscript's worked example. -/
theorem explicit_ledger_example :
    selectedShellExponent 1 (1 / 4) = 7 / 12 ∧
    selectedQExponent 1 (selectedEffectiveExponent
      (selectedShellExponent 1 (1 / 4))) (1 / 4) = 7 / 2 ∧
    selectedLambdaExponent 1
      (selectedTargetExponent (selectedShellExponent 1 (1 / 4)))
      (selectedShellExponent 1 (1 / 4)) (1 / 4) = 85 / 12 ∧
    selectedRankExponent
      (selectedAnchorExponent (selectedLambdaExponent 1
        (selectedTargetExponent (selectedShellExponent 1 (1 / 4)))
        (selectedShellExponent 1 (1 / 4)) (1 / 4)))
      (selectedQExponent 1 (selectedEffectiveExponent
        (selectedShellExponent 1 (1 / 4))) (1 / 4))
      (selectedLambdaExponent 1
        (selectedTargetExponent (selectedShellExponent 1 (1 / 4)))
        (selectedShellExponent 1 (1 / 4)) (1 / 4))
      1 (1 / 4) = 184 / 3 ∧
    selectedStepExponent
      (selectedAnchorExponent (selectedLambdaExponent 1
        (selectedTargetExponent (selectedShellExponent 1 (1 / 4)))
        (selectedShellExponent 1 (1 / 4)) (1 / 4)))
      (1 / 4) = 173 / 12 ∧
    selectedTimeExponent
      (selectedAnchorExponent (selectedLambdaExponent 1
        (selectedTargetExponent (selectedShellExponent 1 (1 / 4)))
        (selectedShellExponent 1 (1 / 4)) (1 / 4)))
      (selectedQExponent 1 (selectedEffectiveExponent
        (selectedShellExponent 1 (1 / 4))) (1 / 4))
      (selectedLambdaExponent 1
        (selectedTargetExponent (selectedShellExponent 1 (1 / 4)))
        (selectedShellExponent 1 (1 / 4)) (1 / 4))
      (1 / 4) = 101 / 4 := by
  norm_num [selectedShellExponent, selectedEffectiveExponent,
    selectedTargetExponent, selectedQExponent, selectedLambdaExponent,
    selectedAnchorExponent, selectedRankExponent, selectedStepExponent,
    selectedTimeExponent]

/-- The selected rank has exactly the strict margin required in the scalar
rank test. -/
theorem selectedRankExponent_strict_margin
    {Kanc Q lambda zeta deltaExp : ℝ} (hdelta : 0 < deltaExp) :
    4 * Kanc + 3 * Q + 3 * lambda + zeta
      < selectedRankExponent Kanc Q lambda zeta deltaExp := by
  simp only [selectedRankExponent]
  linarith

/-- The selected step exponent is strictly above the stability threshold. -/
theorem selectedStepExponent_strict_margin
    {Kanc deltaExp : ℝ} (hdelta : 0 < deltaExp) :
    2 * Kanc < selectedStepExponent Kanc deltaExp := by
  simp only [selectedStepExponent]
  linarith

/-- Once the entry quantities and slack are positive, the chosen time
exponent is positive. -/
theorem selectedTimeExponent_pos
    {Kanc Q lambda deltaExp : ℝ}
    (hKanc : 0 ≤ Kanc) (hQ : 0 < Q) (hlambda : 0 < lambda)
    (hdelta : 0 < deltaExp) :
    0 < selectedTimeExponent Kanc Q lambda deltaExp := by
  simp only [selectedTimeExponent, selectedStepExponent]
  linarith

end MMNNTrain
