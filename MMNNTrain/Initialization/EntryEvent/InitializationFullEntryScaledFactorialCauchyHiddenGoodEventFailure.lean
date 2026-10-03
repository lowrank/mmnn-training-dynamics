import MMNNTrain.Initialization.EntryEvent.InitializationFullEntryScaledFactorialCauchyHiddenTail
import MMNNTrain.Initialization.EntryEvent.InitializationFullEntryFactorialCauchyHiddenGoodEventFailure

/-!
The calibrated rescaled factorial-Cauchy hidden event has exactly the finite
full-entry Gaussian failure budget plus its allocated all-order tail budget.
No independence between the two failures is used.
-/

namespace MMNNTrain

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

noncomputable section

/-- The full-entry event together with the rescaled all-order hidden-tail complement is
measurable. -/
theorem measurableSet_initializationFullEntryScaledFactorialCauchyHiddenGoodEvent
    (n r : ℕ) (B A W H L : ℝ) :
    MeasurableSet (initializationFullEntryScaledFactorialCauchyHiddenGoodEvent n r B A W H L) := by
  rw [initializationFullEntryScaledFactorialCauchyHiddenGoodEvent]
  exact (measurableSet_fullEntryEvent n r B A W H).inter
    (measurableSet_initializationAllPositiveOrderHiddenTaylorTailEvent n r
      (factorialCauchyRescaledThreshold L)).compl

/-- A real all-order-tail allocation combines with the calibrated finite full-entry lower
bound to lower-bound the complete rescaled hidden good event. -/
theorem initialization_fullEntryScaledFactorialCauchyHiddenGoodEvent_measure_lower_of_tail_real
    (n r : ℕ) (B A W H L δ : ℝ)
    (hB : 0 ≤ B) (hA : 0 ≤ A) (hW : 0 ≤ W) (hH : 0 ≤ H)
    (htail :
      (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).real
        (initializationUniformFixedBlockHiddenTaylorDerivativeAllPositiveOrderThresholdFamilyAbsTailEvent
          n r (factorialCauchyRescaledThreshold L)) ≤ δ) :
    1 - (fullEntryGaussianFailureBudget n r B A W H + δ) ≤
      (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).real
        (initializationFullEntryScaledFactorialCauchyHiddenGoodEvent n r B A W H L) := by
  calc
    1 - (fullEntryGaussianFailureBudget n r B A W H + δ) =
        (1 - fullEntryGaussianFailureBudget n r B A W H) - δ := by ring
    _ ≤ (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).real
          (initializationFullEntryScaledFactorialCauchyHiddenGoodEvent n r B A W H L) :=
      measureReal_inter_compl_lower_of_measure_le
        (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
        (fullEntryEvent n r B A W H)
        (initializationUniformFixedBlockHiddenTaylorDerivativeAllPositiveOrderThresholdFamilyAbsTailEvent
          n r (factorialCauchyRescaledThreshold L))
        (initialization_fullEntry_measure_lower_bound_calibrated n r hB hA hW hH) htail

/-- The calibrated amplitude gives the requested real all-order-tail allocation. -/
theorem initialization_allPositiveOrder_calibratedFactorialCauchy_absTail_real_measure_le
    (n r : ℕ) (hn : n ≠ 0) (hr : r ≠ 0) {δ : ℝ} (hδ : 0 < δ)
    (hsmall : δ ≤ 20 * (r : ℝ)) :
    (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).real
      (initializationUniformFixedBlockHiddenTaylorDerivativeAllPositiveOrderThresholdFamilyAbsTailEvent
        n r (factorialCauchyRescaledThreshold
          (factorialCauchyAllOrderCalibrationAmplitude r δ))) ≤ δ := by
  change ((initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
    (initializationUniformFixedBlockHiddenTaylorDerivativeAllPositiveOrderThresholdFamilyAbsTailEvent
      n r (factorialCauchyRescaledThreshold
        (factorialCauchyAllOrderCalibrationAmplitude r δ)))).toReal ≤ δ
  calc
    ((initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
        (initializationUniformFixedBlockHiddenTaylorDerivativeAllPositiveOrderThresholdFamilyAbsTailEvent
          n r (factorialCauchyRescaledThreshold
            (factorialCauchyAllOrderCalibrationAmplitude r δ)))).toReal ≤
        (ENNReal.ofReal δ).toReal := ENNReal.toReal_mono (by simp)
          (initialization_allPositiveOrder_calibratedFactorialCauchy_absTail_measure_le
            n r hn hr hδ hsmall)
    _ = δ := ENNReal.toReal_ofReal hδ.le

/-- The calibrated rescaled all-order event has the finite full-entry Gaussian failure budget
plus the requested tail allocation. -/
theorem initialization_fullEntryScaledFactorialCauchyHiddenGoodEvent_measure_lower_calibrated
    (n r : ℕ) (B A W H : ℝ) (hn : n ≠ 0) (hr : r ≠ 0) {δ : ℝ} (hδ : 0 < δ)
    (hsmall : δ ≤ 20 * (r : ℝ))
    (hB : 0 ≤ B) (hA : 0 ≤ A) (hW : 0 ≤ W) (hH : 0 ≤ H) :
    1 - (fullEntryGaussianFailureBudget n r B A W H + δ) ≤
      (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).real
        (initializationFullEntryScaledFactorialCauchyHiddenGoodEvent n r B A W H
          (factorialCauchyAllOrderCalibrationAmplitude r δ)) := by
  exact initialization_fullEntryScaledFactorialCauchyHiddenGoodEvent_measure_lower_of_tail_real
    n r B A W H (factorialCauchyAllOrderCalibrationAmplitude r δ) δ hB hA hW hH
    (initialization_allPositiveOrder_calibratedFactorialCauchy_absTail_real_measure_le
      n r hn hr hδ hsmall)

/-- A real lower bound for a measurable scaled hidden good event converts to its failure upper
bound. -/
theorem initialization_fullEntryScaledFactorialCauchyHiddenGoodEvent_compl_real_measure_le_of_lower
    (n r : ℕ) (B A W H L lower : ℝ)
    (hlower : lower ≤
      (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).real
        (initializationFullEntryScaledFactorialCauchyHiddenGoodEvent n r B A W H L)) :
    (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).real
      (initializationFullEntryScaledFactorialCauchyHiddenGoodEvent n r B A W H L)ᶜ ≤ 1 - lower := by
  let μ : Measure (InitializationCoordinate n r → ℝ) := initializationProbabilitySpace n r
  have hμprob : IsProbabilityMeasure μ := by
    dsimp [μ]
    infer_instance
  have hcomplement :
      μ.real (initializationFullEntryScaledFactorialCauchyHiddenGoodEvent n r B A W H L) +
        μ.real (initializationFullEntryScaledFactorialCauchyHiddenGoodEvent n r B A W H L)ᶜ = 1 :=
    probReal_add_probReal_compl
      (measurableSet_initializationFullEntryScaledFactorialCauchyHiddenGoodEvent n r B A W H L)
  change μ.real (initializationFullEntryScaledFactorialCauchyHiddenGoodEvent n r B A W H L)ᶜ ≤
    1 - lower
  linarith

/-- The calibrated real lower bound yields the full finite failure budget for the rescaled
hidden good event. -/
theorem initialization_fullEntryScaledFactorialCauchyHiddenGoodEvent_compl_real_measure_le_calibrated
    (n r : ℕ) (B A W H : ℝ) (hn : n ≠ 0) (hr : r ≠ 0) {δ : ℝ} (hδ : 0 < δ)
    (hsmall : δ ≤ 20 * (r : ℝ))
    (hB : 0 ≤ B) (hA : 0 ≤ A) (hW : 0 ≤ W) (hH : 0 ≤ H) :
    (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).real
      (initializationFullEntryScaledFactorialCauchyHiddenGoodEvent n r B A W H
        (factorialCauchyAllOrderCalibrationAmplitude r δ))ᶜ ≤
      fullEntryGaussianFailureBudget n r B A W H + δ := by
  have hlower := initialization_fullEntryScaledFactorialCauchyHiddenGoodEvent_measure_lower_calibrated
    n r B A W H hn hr hδ hsmall hB hA hW hH
  have hfailure :=
    initialization_fullEntryScaledFactorialCauchyHiddenGoodEvent_compl_real_measure_le_of_lower
      n r B A W H (factorialCauchyAllOrderCalibrationAmplitude r δ)
      (1 - (fullEntryGaussianFailureBudget n r B A W H + δ)) hlower
  convert hfailure using 1
  ring

/-- The calibrated rescaled hidden good event has ENNReal failure budget at most the finite
full-entry Gaussian budget plus `δ`. -/
theorem initialization_fullEntryScaledFactorialCauchyHiddenGoodEvent_compl_measure_le_calibrated
    (n r : ℕ) (B A W H : ℝ) (hn : n ≠ 0) (hr : r ≠ 0) {δ : ℝ} (hδ : 0 < δ)
    (hsmall : δ ≤ 20 * (r : ℝ))
    (hB : 0 ≤ B) (hA : 0 ≤ A) (hW : 0 ≤ W) (hH : 0 ≤ H) :
    (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
      (initializationFullEntryScaledFactorialCauchyHiddenGoodEvent n r B A W H
        (factorialCauchyAllOrderCalibrationAmplitude r δ))ᶜ ≤
      ENNReal.ofReal (fullEntryGaussianFailureBudget n r B A W H + δ) := by
  have hreal :=
    initialization_fullEntryScaledFactorialCauchyHiddenGoodEvent_compl_real_measure_le_calibrated
      n r B A W H hn hr hδ hsmall hB hA hW hH
  have hfinite :
      (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
        (initializationFullEntryScaledFactorialCauchyHiddenGoodEvent n r B A W H
          (factorialCauchyAllOrderCalibrationAmplitude r δ))ᶜ ≠ ∞ :=
    MeasureTheory.measure_ne_top _ _
  rw [← ENNReal.ofReal_toReal hfinite]
  exact ENNReal.ofReal_le_ofReal (by simpa only [Measure.real] using hreal)

end

end MMNNTrain
