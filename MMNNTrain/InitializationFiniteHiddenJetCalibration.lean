import MMNNTrain.InitializationFiniteFactorialCauchyCalibration
import MMNNTrain.InitializationHiddenZeroTaylorThresholdCalibration

/-!
The finite initialized hidden-jet bad event obtained by keeping the calibrated
zeroth order and a selected finite family of positive orders separate.  This
is only a two-event finite union, with no all-order, complex, outer-layer, or
dynamics conclusion.
-/

namespace MMNNTrain

open MeasureTheory ProbabilityTheory Set

noncomputable section

/-- The union of the calibrated zeroth-order hidden-jet bad event and the
calibrated selected-positive-order factorial-Cauchy bad event. -/
def initializationFiniteHiddenJetCalibrationBadEvent
    (n r : ℕ) (orders : Finset ℕ) (δ₀ δ₁ : ℝ) :
    Set (InitializationCoordinate n r → ℝ) :=
  initializationHiddenZeroTaylorAbsTailEvent n r
    (initializationHiddenZeroTaylorThreshold r δ₀) ∪
  initializationUniformFixedBlockHiddenTaylorDerivativeThresholdFamilyAbsTailEvent
    n r orders (fun m => factorialCauchyFiniteEventThreshold r orders.card δ₁ m)

/-- The two calibrated finite hidden-jet failure budgets add under the exact
initialized product law. -/
theorem initialization_finiteHiddenJetCalibrationBadEvent_measureReal_le
    (n r : ℕ) (orders : Finset ℕ) (hn : n ≠ 0) (hr : r ≠ 0)
    (hordersNonempty : orders.Nonempty) (horders : ∀ m ∈ orders, 0 < m)
    {δ₀ δ₁ : ℝ} (hδ₀ : 0 < δ₀) (hδ₁ : 0 < δ₁) :
    (initializationProbabilitySpace n r :
      Measure (InitializationCoordinate n r → ℝ)).real
      (initializationFiniteHiddenJetCalibrationBadEvent n r orders δ₀ δ₁) ≤
      δ₀ + δ₁ := by
  unfold initializationFiniteHiddenJetCalibrationBadEvent
  calc
    (initializationProbabilitySpace n r :
      Measure (InitializationCoordinate n r → ℝ)).real
        (initializationHiddenZeroTaylorAbsTailEvent n r
          (initializationHiddenZeroTaylorThreshold r δ₀) ∪
        initializationUniformFixedBlockHiddenTaylorDerivativeThresholdFamilyAbsTailEvent
          n r orders (fun m =>
            factorialCauchyFiniteEventThreshold r orders.card δ₁ m)) ≤
        (initializationProbabilitySpace n r :
          Measure (InitializationCoordinate n r → ℝ)).real
          (initializationHiddenZeroTaylorAbsTailEvent n r
            (initializationHiddenZeroTaylorThreshold r δ₀)) +
        (initializationProbabilitySpace n r :
          Measure (InitializationCoordinate n r → ℝ)).real
          (initializationUniformFixedBlockHiddenTaylorDerivativeThresholdFamilyAbsTailEvent
            n r orders (fun m =>
              factorialCauchyFiniteEventThreshold r orders.card δ₁ m)) :=
      measureReal_union_le _ _
    _ ≤ δ₀ + δ₁ := by
      gcongr
      · exact initialization_hiddenZeroTaylorFiniteUnion_absTail_measure_le_calibrated
          n r hn hr hδ₀
      · exact initialization_uniformFixedBlockHiddenTaylorDerivativeThresholdFamily_factorialCauchyCalibration_measureReal_le
          n r orders hn hr hordersNonempty horders hδ₁

end

end MMNNTrain
