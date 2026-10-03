import MMNNTrain.Initialization.Conditioning.OuterWeights.InitializationOuterWeightRowEnergyTail

/-!
Logarithmic calibration of the finite all-outer-row energy tail.

This is only the scalar finite-union charge associated with
`allOuterWeightRowEnergyTailEvent`.  In particular, it does not select a disk
mesh, identify an analytic field event, or make a training-dynamics claim.
-/

namespace MMNNTrain

open MeasureTheory

noncomputable section

/-- The all-outer-row energy threshold which assigns half of a failure budget
to the scalar row-energy union bound. -/
def initializationAllOuterWeightRowEnergyThreshold
    (n r : ℕ) (δ : ℝ) : ℝ :=
  (2 / 3 : ℝ) * Real.log (4 * (n : ℝ) * (r : ℝ) / δ)

/-- The calibrated threshold is nonnegative precisely under the natural
finite-union logarithm-domain condition needed to invoke the row-energy tail
bound. -/
theorem initializationAllOuterWeight_rowEnergyThreshold_nonneg
    (n r : ℕ) (hn : n ≠ 0) (hr : r ≠ 0) {δ : ℝ} (hδ : 0 < δ)
    (hδle : δ ≤ 4 * (n : ℝ) * (r : ℝ)) :
    0 ≤ initializationAllOuterWeightRowEnergyThreshold n r δ := by
  have hnPos : 0 < (n : ℝ) := by
    exact_mod_cast Nat.pos_of_ne_zero hn
  have hrPos : 0 < (r : ℝ) := by
    exact_mod_cast Nat.pos_of_ne_zero hr
  have hratioOne : 1 ≤ 4 * (n : ℝ) * (r : ℝ) / δ := by
    apply (le_div_iff₀ hδ).mpr
    simpa only [one_mul] using hδle
  unfold initializationAllOuterWeightRowEnergyThreshold
  exact mul_nonneg (by norm_num) (Real.log_nonneg hratioOne)

/-- At the calibrated logarithmic threshold, the finite all-outer-row energy
tail charge is exactly half of the failure budget.  Positivity of `n`, `r`,
and `δ` is the full domain required by the logarithm identity. -/
theorem initializationAllOuterWeight_rowEnergyTail_charge_eq_half_failureBudget
    (n r : ℕ) (hn : n ≠ 0) (hr : r ≠ 0) {δ : ℝ} (hδ : 0 < δ) :
    2 * (n : ℝ) * (r : ℝ) * Real.exp
        (-(3 * initializationAllOuterWeightRowEnergyThreshold n r δ / 2)) =
      δ / 2 := by
  have hnReal : 0 < (n : ℝ) := by
    exact_mod_cast Nat.pos_of_ne_zero hn
  have hrReal : 0 < (r : ℝ) := by
    exact_mod_cast Nat.pos_of_ne_zero hr
  have hratioPos : 0 < 4 * (n : ℝ) * (r : ℝ) / δ := by
    positivity
  rw [initializationAllOuterWeightRowEnergyThreshold]
  rw [show -(3 * ((2 / 3 : ℝ) * Real.log (4 * (n : ℝ) * (r : ℝ) / δ)) / 2) =
      -Real.log (4 * (n : ℝ) * (r : ℝ) / δ) by ring]
  rw [Real.exp_neg, Real.exp_log hratioPos]
  field_simp
  norm_num

/-- The all-outer-row squared-energy event has at most half the requested
failure budget at the calibrated threshold. -/
theorem initialization_allOuterWeight_row_energy_tail_measureReal_le_half_failureBudget
    (n r : ℕ) (hn : n ≠ 0) (hr : r ≠ 0) {δ : ℝ} (hδ : 0 < δ)
    (hδle : δ ≤ 4 * (n : ℝ) * (r : ℝ)) :
    (initializationProbabilitySpace n r :
      Measure (InitializationCoordinate n r → ℝ)).real
      (allOuterWeightRowEnergyTailEvent n r
        (initializationAllOuterWeightRowEnergyThreshold n r δ)) ≤
      δ / 2 := by
  calc
    (initializationProbabilitySpace n r :
        Measure (InitializationCoordinate n r → ℝ)).real
        (allOuterWeightRowEnergyTailEvent n r
          (initializationAllOuterWeightRowEnergyThreshold n r δ)) ≤
        2 * (n : ℝ) * (r : ℝ) * Real.exp
          (-(3 * initializationAllOuterWeightRowEnergyThreshold n r δ / 2)) :=
      initialization_allOuterWeight_row_energy_tail_measureReal_le_two_mul_n_mul_r_mul_exp
        n r hr (initializationAllOuterWeight_rowEnergyThreshold_nonneg
          n r hn hr hδ hδle)
    _ = δ / 2 :=
      initializationAllOuterWeight_rowEnergyTail_charge_eq_half_failureBudget
        n r hn hr hδ

end

end MMNNTrain
