import Mathlib.Tactic

/-!
The ordered scalar choices in Lemma `lem: final scalar check` of
`MMNN_GD.tex`.  This module deliberately proves only algebraic consequences
of the displayed ledger; analytic constants such as `K_tgt` remain inputs
until their source lemmas are formalized.
-/

namespace MMNNTrain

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
