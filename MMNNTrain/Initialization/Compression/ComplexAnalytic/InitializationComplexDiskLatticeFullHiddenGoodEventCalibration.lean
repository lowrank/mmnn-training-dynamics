import MMNNTrain.Initialization.Compression.ComplexAnalytic.InitializationComplexDiskLatticeFullHiddenGoodEvent
import MMNNTrain.Initialization.Compression.ComplexAnalytic.InitializationComplexDiskLatticeEnergyGoodEventCalibration

namespace MMNNTrain

open MeasureTheory ProbabilityTheory Set

noncomputable section

/-- The all-hidden-bias threshold using the second half of the total failure
budget. -/
def initializationComplexDiskLatticeFullHiddenBiasThreshold
    (n r : ℕ) (δ : ℝ) : ℝ :=
  Real.sqrt (2 * (trainableVariance n : ℝ) * Real.log (4 * (r : ℝ) / δ))

/-- The explicit all-hidden-bias threshold spends at most half of `δ`. -/
theorem initialization_allHiddenBias_absTail_measureReal_le_half_failureBudget
    (n r : ℕ) (hn : n ≠ 0) (hr : r ≠ 0) {δ : ℝ} (hδ : 0 < δ)
    (hδle : δ ≤ 4 * (r : ℝ)) :
    (initializationProbabilitySpace n r :
      Measure (InitializationCoordinate n r → ℝ)).real
      (allHiddenBiasAbsTailEvent n r
        (initializationComplexDiskLatticeFullHiddenBiasThreshold n r δ)) ≤ δ / 2 := by
  have hnReal : 0 < (n : ℝ) := by
    exact_mod_cast Nat.pos_of_ne_zero hn
  have hrReal : 0 < (r : ℝ) := by
    exact_mod_cast Nat.pos_of_ne_zero hr
  have hratioPos : 0 < 4 * (r : ℝ) / δ := by positivity
  have hratioOne : 1 ≤ 4 * (r : ℝ) / δ := by
    apply (le_div_iff₀ hδ).mpr
    simpa only [one_mul] using hδle
  have hlog : 0 ≤ Real.log (4 * (r : ℝ) / δ) :=
    Real.log_nonneg hratioOne
  have hvariancePos : 0 < (trainableVariance n : ℝ) := by
    rw [trainableVariance_coe]
    positivity
  have hrad : 0 ≤ 2 * (trainableVariance n : ℝ) *
      Real.log (4 * (r : ℝ) / δ) := by positivity
  have hthreshold : 0 ≤ initializationComplexDiskLatticeFullHiddenBiasThreshold n r δ :=
    Real.sqrt_nonneg _
  have hexponent :
      -(initializationComplexDiskLatticeFullHiddenBiasThreshold n r δ) ^ 2 /
          (2 * (trainableVariance n : ℝ)) =
        -Real.log (4 * (r : ℝ) / δ) := by
    rw [initializationComplexDiskLatticeFullHiddenBiasThreshold, Real.sq_sqrt hrad]
    field_simp [ne_of_gt hvariancePos]
  calc
    (initializationProbabilitySpace n r :
      Measure (InitializationCoordinate n r → ℝ)).real
        (allHiddenBiasAbsTailEvent n r
          (initializationComplexDiskLatticeFullHiddenBiasThreshold n r δ)) ≤
        2 * (r : ℝ) * Real.exp
          (-(initializationComplexDiskLatticeFullHiddenBiasThreshold n r δ) ^ 2 /
            (2 * (trainableVariance n : ℝ))) :=
      initialization_allHiddenBias_absTail_measureReal_le_two_mul_r_mul_exp n r hthreshold
    _ = δ / 2 := by
      rw [hexponent, Real.exp_neg, Real.exp_log hratioPos]
      field_simp [ne_of_gt hrReal, ne_of_gt hδ]
      ring

/-- Splitting the total failure budget equally between the centered complex
disk event and all initialized hidden biases yields the full hidden event. -/
theorem initializationComplexDiskLatticeFullHiddenGoodEvent_measureReal_lower_calibrated
    (n r : ℕ) (R : ℝ) (N : ℕ) (hn : n ≠ 0) (hr : r ≠ 0) (hN : 0 < N)
    {δ : ℝ} (hδ : 0 < δ)
    (hnodeBudget : δ / 2 < 8 * (complexDiskLatticeNodeTailCount r N : ℝ))
    (henergyBudget : δ / 2 ≤ 4 * (r : ℝ) * (n : ℝ))
    (hbiasBudget : δ ≤ 4 * (r : ℝ)) :
    1 - δ ≤
      (initializationProbabilitySpace n r :
        Measure (InitializationCoordinate n r → ℝ)).real
        (initializationComplexDiskLatticeFullHiddenGoodEvent n r R N
          (complexDiskLatticeNodeThreshold r R N (δ / 2))
          (complexDiskLatticeEnergyThreshold n r (δ / 2))
          (initializationComplexDiskLatticeFullHiddenBiasThreshold n r δ)) := by
  have hhalf : 0 < δ / 2 := by positivity
  have hcentered :=
    initializationComplexDiskLatticeEnergyGoodEvent_measureReal_lower_calibrated
      n r R N hn hr hN hhalf hnodeBudget henergyBudget
  have hbias := initialization_allHiddenBias_absTail_measureReal_le_half_failureBudget
    n r hn hr hδ hbiasBudget
  change 1 - δ ≤
    (initializationProbabilitySpace n r :
      Measure (InitializationCoordinate n r → ℝ)).real
      (initializationComplexDiskLatticeEnergyGoodEvent n r R N
        (complexDiskLatticeNodeThreshold r R N (δ / 2))
        (complexDiskLatticeEnergyThreshold n r (δ / 2)) ∩
        (allHiddenBiasAbsTailEvent n r
          (initializationComplexDiskLatticeFullHiddenBiasThreshold n r δ))ᶜ)
  calc
    1 - δ = 1 - δ / 2 - δ / 2 := by ring
    _ ≤ (initializationProbabilitySpace n r :
      Measure (InitializationCoordinate n r → ℝ)).real
      (initializationComplexDiskLatticeEnergyGoodEvent n r R N
        (complexDiskLatticeNodeThreshold r R N (δ / 2))
        (complexDiskLatticeEnergyThreshold n r (δ / 2)) ∩
        (allHiddenBiasAbsTailEvent n r
          (initializationComplexDiskLatticeFullHiddenBiasThreshold n r δ))ᶜ) :=
      measureReal_inter_compl_lower_of_measure_le _ _ _ hcentered hbias

end

end MMNNTrain
