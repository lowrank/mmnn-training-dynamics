import Mathlib.Tactic

/-!
## Mathematical correspondence

Role: Hyperparameter compatibility scaffold.
Mathematical content: The selected logarithmic exponents satisfy positivity and the explicit scalar
margin inequalities used downstream.
Lean entry: `selectedTimeExponent_pos`.
Manuscript references (secondary): `lem: final scalar check`.
A supporting module is not by itself a proof of the full referenced paper statement.
-/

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

/-- The manuscript's exact-kick exponents satisfy the local-calibration,
Gaussian-tail, and cubic-window margins. Here `Kkick = D/3 + deltaExp/2` is
the lower-score exponent, `Ksh = D/3 + deltaExp` controls curvature and the
upper shell, and the target-parametrix exponent is `10 * Ksh`. These are only
scalar margins; the analytic bounds at these scales remain to be proved from
the scheduled events. -/
theorem selectedLambdaExponent_exactKickWindowPowerMargins
    {zeta D deltaExp : ℝ} (hzeta : 0 ≤ zeta) (hD : 0 < D)
    (hdeltaExp : 0 < deltaExp) :
    let Ksh := selectedShellExponent D deltaExp
    let Kkick := D / 3 + deltaExp / 2
    let lambda := selectedLambdaExponent zeta (selectedTargetExponent Ksh) Ksh deltaExp
    0 < lambda - (4 * Ksh + 2 * Kkick) ∧
      0 < 4 * Ksh - 2 * Kkick ∧
      0 < 2 * lambda - 4 * Ksh - 6 * Kkick := by
  dsimp only [selectedShellExponent, selectedTargetExponent, selectedLambdaExponent]
  have hlambda : zeta + 10 * (D / 3 + deltaExp) + deltaExp ≤
      max (zeta + 10 * (D / 3 + deltaExp) + deltaExp)
        (2 * (D / 3 + deltaExp) + 1 / 2 + deltaExp) := le_max_left _ _
  constructor
  · nlinarith [hlambda, hzeta, hD, hdeltaExp]
  constructor
  · nlinarith [hD, hdeltaExp]
  · nlinarith [hlambda, hzeta, hD, hdeltaExp]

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

/-- An already calibrated entry tolerance can use the existing capture ledger
by reparameterizing its effective-profile exponent. -/
theorem selectedQExponent_encode (zeta Q deltaExp : ℝ) :
    selectedQExponent zeta ((2 / 3) * (Q - deltaExp) - zeta) deltaExp = Q := by
  unfold selectedQExponent
  ring

/-- A calibrated kick above the shell baseline is exactly representable by
the existing capture ledger; no second kick schedule is needed. -/
theorem selectedLambdaExponent_encode (zeta lambda Ksh deltaExp : ℝ)
    (hbaseline : 2 * Ksh + 1 / 2 + deltaExp ≤ lambda) :
    selectedLambdaExponent zeta (lambda - zeta - deltaExp) Ksh deltaExp = lambda := by
  unfold selectedLambdaExponent
  rw [show zeta + (lambda - zeta - deltaExp) + deltaExp = lambda by ring]
  exact max_eq_left hbaseline

/-- The proved actual-entry exponents are compatible with the manuscript's
existing stopped-capture ledger, with nonnegative profile/target parameters. -/
theorem actualSmoothEntryExponents_selectedCaptureLedger
    {D zeta : ℝ} (hD : 0 < D) (hzeta : 0 < zeta) :
    let K := (D + 1) + 2
    let lambda := 20 * K + 6 * zeta + 10 * (D + 1) + 100
    let Q := lambda + 4 * K + 1
    let Keff := (2 / 3 : ℝ) * (Q - 1 / 4) - zeta
    let Ktgt := lambda - zeta - 1 / 4
    0 ≤ K ∧ 0 ≤ Keff ∧ 0 ≤ Ktgt ∧
      selectedQExponent zeta Keff (1 / 4) = Q ∧
      selectedLambdaExponent zeta Ktgt K (1 / 4) = lambda ∧
      selectedAnchorExponent lambda = lambda ∧
      2 ≤ selectedRankExponent lambda Q lambda zeta (1 / 4) ∧
      selectedStepExponent lambda (1 / 4) = 2 * lambda + 1 / 4 ∧
      selectedTimeExponent lambda Q lambda (1 / 4) = 3 * lambda + Q + 1 / 2 := by
  dsimp only
  refine ⟨by linarith, ?_, ?_, selectedQExponent_encode _ _ _, ?_, ?_, ?_, rfl, ?_⟩
  · linarith
  · linarith
  · exact selectedLambdaExponent_encode _ _ _ _ (by linarith)
  · exact max_eq_right (by linarith)
  · unfold selectedRankExponent
    linarith
  · unfold selectedTimeExponent selectedStepExponent
    ring

#print axioms selectedQExponent_encode
#print axioms selectedLambdaExponent_encode
#print axioms actualSmoothEntryExponents_selectedCaptureLedger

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
