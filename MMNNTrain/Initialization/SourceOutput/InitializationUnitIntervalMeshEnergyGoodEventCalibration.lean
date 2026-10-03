import MMNNTrain.Initialization.SourceOutput.InitializationUnitIntervalMeshEnergyCalibration
import MMNNTrain.Initialization.Fields.Uniform.InitializationUniformFixedBlockUnitIntervalMeshEnergyGoodEvent

/-!
Probability calibration for the concrete real unit-interval mesh good event.

This file only identifies the ENNReal failure ledger of the actual event with
the real finite ledger calibrated in `InitializationUnitIntervalMeshEnergyCalibration`.
It does not choose an order cutoff, mesh size, or target failure probability.
-/

namespace MMNNTrain

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

noncomputable section

/-- Converting the actual finite ENNReal failure ledger to real numbers gives
exactly the scalar ledger used by the calibration lemma. -/
theorem initializationUnitIntervalMeshEnergyFailureBudget_toReal
    (n r N : ℕ) (orders : Finset ℕ) (nodeBound energyBound : ℝ) :
    (initializationUnitIntervalMeshEnergyFailureBudget
      n r N orders nodeBound energyBound).toReal =
      ((N + 1 : ℕ) : ℝ) * (r : ℝ) *
          (∑ m : {m // m ∈ orders},
            2 * Real.exp (-nodeBound ^ 2 /
              (2 * ((4 : ℝ) ^ (m : ℕ) / 3)))) +
        2 * (r : ℝ) * (n : ℝ) *
          Real.exp (-(3 * energyBound / 2)) := by
  have hnodefinite :
      (∑ m : {m // m ∈ orders}, ENNReal.ofReal
        (2 * Real.exp (-nodeBound ^ 2 /
          (2 * ((4 : ℝ) ^ (m : ℕ) / 3))))) ≠ ∞ := by
    apply ENNReal.sum_ne_top.mpr
    intro m _
    exact ENNReal.ofReal_ne_top
  have hleftfinite : ((N + 1 : ℕ) : ENNReal) * (r : ENNReal) *
      (∑ m : {m // m ∈ orders}, ENNReal.ofReal
        (2 * Real.exp (-nodeBound ^ 2 /
          (2 * ((4 : ℝ) ^ (m : ℕ) / 3))))) ≠ ∞ := by
    apply ENNReal.mul_ne_top
    · exact ENNReal.mul_ne_top ENNReal.coe_ne_top ENNReal.coe_ne_top
    · exact hnodefinite
  have henergy_nonneg : 0 ≤
      2 * (r : ℝ) * (n : ℝ) * Real.exp (-(3 * energyBound / 2)) := by
    positivity
  unfold initializationUnitIntervalMeshEnergyFailureBudget
  rw [ENNReal.toReal_add hleftfinite ENNReal.ofReal_ne_top]
  rw [ENNReal.toReal_mul, ENNReal.toReal_mul,
    ENNReal.toReal_sum (fun _ _ => ENNReal.ofReal_ne_top)]
  simp only [ENNReal.toReal_natCast]
  rw [ENNReal.toReal_ofReal henergy_nonneg]
  congr 3
  funext m
  apply ENNReal.toReal_ofReal
  positivity

/-- The explicitly calibrated node and row thresholds make the actual
unit-interval mesh good event have real probability at least `1 - δ`.
The strict node-budget condition is used only to meet the positive-threshold
input of the finite Gaussian node-tail theorem. -/
theorem initializationUnitIntervalMeshEnergyGoodEvent_measureReal_lower_calibrated
    (n r N M : ℕ) (orders : Finset ℕ)
    (hn : n ≠ 0) (hr : r ≠ 0) (hN : 0 < N)
    (hordersNonempty : orders.Nonempty) (horders : ∀ m ∈ orders, 0 < m)
    {δ : ℝ} (hδ : 0 < δ)
    (hnodeδlt : δ < 4 * ((N + 1 : ℕ) : ℝ) * (r : ℝ) * (orders.card : ℝ))
    (hrowδle : δ ≤ 4 * (r : ℝ) * (n : ℝ))
    (hcutoff : ∀ m ∈ orders, m ≤ M) :
    1 - δ ≤
      (initializationProbabilitySpace n r :
        Measure (InitializationCoordinate n r → ℝ)).real
        (initializationUnitIntervalMeshEnergyGoodEvent n r N orders
          (initializationUnitIntervalMeshEnergyNodeThreshold N r orders.card M δ)
          (initializationUnitIntervalMeshEnergyRowThreshold n r δ)) := by
  have hnodeBound : 0 <
      initializationUnitIntervalMeshEnergyNodeThreshold N r orders.card M δ :=
    initializationUnitIntervalMeshEnergy_nodeThreshold_pos
      N r orders.card M hr
      (Finset.card_ne_zero.mpr hordersNonempty) hδ hnodeδlt
  have henergyBound : 0 ≤ initializationUnitIntervalMeshEnergyRowThreshold n r δ :=
    initializationUnitIntervalMeshEnergy_rowThreshold_nonneg n r hn hr hδ hrowδle
  have hprob := initialization_unitIntervalMesh_energyMeshGoodEvent_measureReal_lower
    n r N orders hN horders hn hnodeBound henergyBound
  have hledger := initializationUnitIntervalMeshEnergy_realLedger_le_failureBudget
    n r N M orders hn hr hordersNonempty hδ (le_of_lt hnodeδlt) hcutoff
  rw [initializationUnitIntervalMeshEnergyFailureBudget_toReal] at hprob
  exact le_trans (sub_le_sub_left hledger 1) hprob

end

end MMNNTrain
