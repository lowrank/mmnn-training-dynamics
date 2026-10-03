import MMNNTrain.Initialization.Compression.ComplexAnalytic.InitializationComplexDiskLatticeFullHiddenOuterFeatureGoodEventMeasurable
import MMNNTrain.Initialization.Reference.InitializationActualStrictComplementSourceGlobalTail

/-!
# Calibrated probability charge for the initial hidden disk shell

The already proved real-valued disk calibration becomes an ENNReal failure
charge, using the measurable-set interface for the same event.
-/

namespace MMNNTrain

open MeasureTheory

noncomputable section

/-- The calibrated full-hidden complex-disk shell costs at most its assigned
failure budget in the initialization probability space. -/
theorem measure_initializationComplexDiskLatticeFullHiddenGoodEvent_compl_le_calibrated
    (n r : ℕ) (R : ℝ) (N : ℕ) (hn : n ≠ 0) (hr : r ≠ 0) (hN : 0 < N)
    {δ : ℝ} (hδ : 0 < δ)
    (hnodeBudget : δ / 2 < 8 * (complexDiskLatticeNodeTailCount r N : ℝ))
    (henergyBudget : δ / 2 ≤ 4 * (r : ℝ) * (n : ℝ))
    (hbiasBudget : δ ≤ 4 * (r : ℝ)) :
    (initializationProbabilitySpace n r :
      Measure (InitializationCoordinate n r → ℝ))
      (initializationComplexDiskLatticeFullHiddenGoodEvent n r R N
        (complexDiskLatticeNodeThreshold r R N (δ / 2))
        (complexDiskLatticeEnergyThreshold n r (δ / 2))
        (initializationComplexDiskLatticeFullHiddenBiasThreshold n r δ))ᶜ ≤
      ENNReal.ofReal δ := by
  exact measure_compl_le_of_measureReal_lower
    (initializationProbabilitySpace n r :
      Measure (InitializationCoordinate n r → ℝ)) _
    (measurableSet_initializationComplexDiskLatticeFullHiddenGoodEvent_public
      n r R N
        (complexDiskLatticeNodeThreshold r R N (δ / 2))
        (complexDiskLatticeEnergyThreshold n r (δ / 2))
        (initializationComplexDiskLatticeFullHiddenBiasThreshold n r δ)) δ
    (initializationComplexDiskLatticeFullHiddenGoodEvent_measureReal_lower_calibrated
      n r R N hn hr hN hδ hnodeBudget henergyBudget hbiasBudget)

end

end MMNNTrain
