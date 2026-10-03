import MMNNTrain.Initialization.EntryEvent.InitializationAllHiddenWeightRowEnergyTail
import MMNNTrain.Initialization.Conditioning.OuterWeights.InitializationOuterWeightRowEnergyTailCalibration

/-!
Logarithmic calibration of the finite all-hidden-row energy tail.

This reuses the scalar threshold already proved for outer rows.  The only
difference is the order of the finite row and coordinate factors in the
all-hidden union bound.
-/

namespace MMNNTrain

open MeasureTheory

noncomputable section

/-- The all-hidden-row threshold which assigns half of a failure budget to
the scalar hidden row-energy union bound. -/
abbrev initializationAllHiddenWeightRowEnergyThreshold
    (n r : ℕ) (δ : ℝ) : ℝ :=
  initializationAllOuterWeightRowEnergyThreshold n r δ

theorem initializationAllHiddenWeight_rowEnergyThreshold_nonneg
    (n r : ℕ) (hn : n ≠ 0) (hr : r ≠ 0) {δ : ℝ} (hδ : 0 < δ)
    (hδle : δ ≤ 4 * (n : ℝ) * (r : ℝ)) :
    0 ≤ initializationAllHiddenWeightRowEnergyThreshold n r δ := by
  exact initializationAllOuterWeight_rowEnergyThreshold_nonneg n r hn hr hδ hδle

theorem initializationAllHiddenWeight_rowEnergyTail_charge_eq_half_failureBudget
    (n r : ℕ) (hn : n ≠ 0) (hr : r ≠ 0) {δ : ℝ} (hδ : 0 < δ) :
    2 * (r : ℝ) * (n : ℝ) * Real.exp
        (-(3 * initializationAllHiddenWeightRowEnergyThreshold n r δ / 2)) =
      δ / 2 := by
  calc
    2 * (r : ℝ) * (n : ℝ) * Real.exp
        (-(3 * initializationAllHiddenWeightRowEnergyThreshold n r δ / 2)) =
        2 * (n : ℝ) * (r : ℝ) * Real.exp
          (-(3 * initializationAllHiddenWeightRowEnergyThreshold n r δ / 2)) := by ring
    _ = δ / 2 :=
      initializationAllOuterWeight_rowEnergyTail_charge_eq_half_failureBudget n r hn hr hδ

/-- The all-hidden-row squared-energy event has at most half the requested
failure budget at the calibrated threshold. -/
theorem initialization_allHiddenWeight_row_energy_tail_measureReal_le_half_failureBudget
    (n r : ℕ) (hn : n ≠ 0) (hr : r ≠ 0) {δ : ℝ} (hδ : 0 < δ)
    (hδle : δ ≤ 4 * (n : ℝ) * (r : ℝ)) :
    (initializationProbabilitySpace n r :
      Measure (InitializationCoordinate n r → ℝ)).real
      (allHiddenWeightRowEnergyTailEvent n r
        (initializationAllHiddenWeightRowEnergyThreshold n r δ)) ≤
      δ / 2 := by
  calc
    (initializationProbabilitySpace n r :
        Measure (InitializationCoordinate n r → ℝ)).real
        (allHiddenWeightRowEnergyTailEvent n r
          (initializationAllHiddenWeightRowEnergyThreshold n r δ)) ≤
        2 * (r : ℝ) * (n : ℝ) * Real.exp
          (-(3 * initializationAllHiddenWeightRowEnergyThreshold n r δ / 2)) :=
      initialization_allHiddenWeight_row_energy_tail_measureReal_le_two_mul_r_mul_n_mul_exp
        n r hn (initializationAllHiddenWeight_rowEnergyThreshold_nonneg
          n r hn hr hδ hδle)
    _ = δ / 2 :=
      initializationAllHiddenWeight_rowEnergyTail_charge_eq_half_failureBudget
        n r hn hr hδ

end

end MMNNTrain
