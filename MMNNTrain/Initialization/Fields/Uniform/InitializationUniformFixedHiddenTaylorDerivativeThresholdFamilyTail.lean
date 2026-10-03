import MMNNTrain.Initialization.Fields.Uniform.InitializationUniformFixedHiddenTaylorDerivativeBridge
import MMNNTrain.Initialization.Fields.Uniform.InitializationUniformFixedHiddenTaylorUnconditionalTail

/-!
Finite union tail bound for positive hidden-coordinate Taylor derivatives with
an order-dependent threshold.  This is only a selected-order statement; it
does not form a good-event complement or control a complex circle.
-/

namespace MMNNTrain

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

noncomputable section

/-- The event that a selected positive-order hidden derivative exceeds its
order-dependent threshold in at least one row. -/
def initializationUniformFixedBlockHiddenTaylorDerivativeThresholdFamilyAbsTailEvent
    (n r : ℕ) (orders : Finset ℕ) (τ : ℕ → ℝ) :
    Set (InitializationCoordinate n r → ℝ) :=
  ⋃ i : Fin r, ⋃ m : {m // m ∈ orders},
    {z | τ m ≤ |iteratedDerivWithin m
      (sourceTaylorRescaled (hiddenCoordinate (decodeInitialization z).1
        (decodeInitialization z).2 i)) (Icc 0 1) 0|}

/-- The actual selected-order hidden derivative event with thresholds depending
on the order has the explicit finite row/order Gaussian union bound. -/
theorem initialization_uniformFixedBlockHiddenTaylorDerivativeThresholdFamily_absTail_measure_le_four_pow_div_three
    (n r : ℕ) (orders : Finset ℕ) (τ : ℕ → ℝ) (hn : n ≠ 0)
    (horders : ∀ m ∈ orders, 0 < m) (hτ : ∀ m ∈ orders, 0 < τ m) :
    (initializationProbabilitySpace n r :
      Measure (InitializationCoordinate n r → ℝ))
      (initializationUniformFixedBlockHiddenTaylorDerivativeThresholdFamilyAbsTailEvent
        n r orders τ) ≤
      ∑ _ : Fin r, ∑ m : {m // m ∈ orders},
        ENNReal.ofReal
          (2 * Real.exp (-τ m ^ 2 / (2 * ((4 : ℝ) ^ (m : ℕ) / 3)))) := by
  calc
    (initializationProbabilitySpace n r :
      Measure (InitializationCoordinate n r → ℝ))
        (initializationUniformFixedBlockHiddenTaylorDerivativeThresholdFamilyAbsTailEvent
          n r orders τ) =
      (initializationProbabilitySpace n r :
        Measure (InitializationCoordinate n r → ℝ))
        (⋃ i : Fin r, ⋃ m : {m // m ∈ orders},
          {z | τ m ≤ |iteratedDerivWithin m
            (sourceTaylorRescaled (hiddenCoordinate (decodeInitialization z).1
              (decodeInitialization z).2 i)) (Icc 0 1) 0|}) := rfl
    _ ≤ ∑ i : Fin r, (initializationProbabilitySpace n r :
        Measure (InitializationCoordinate n r → ℝ))
        (⋃ m : {m // m ∈ orders},
          {z | τ m ≤ |iteratedDerivWithin m
            (sourceTaylorRescaled (hiddenCoordinate (decodeInitialization z).1
              (decodeInitialization z).2 i)) (Icc 0 1) 0|}) :=
      measure_iUnion_fintype_le _ _
    _ ≤ ∑ i : Fin r, ∑ m : {m // m ∈ orders},
        (initializationProbabilitySpace n r :
          Measure (InitializationCoordinate n r → ℝ))
          {z | τ m ≤ |iteratedDerivWithin m
            (sourceTaylorRescaled (hiddenCoordinate (decodeInitialization z).1
              (decodeInitialization z).2 i)) (Icc 0 1) 0|} := by
      apply Finset.sum_le_sum
      intro i _
      exact measure_iUnion_fintype_le _ _
    _ ≤ ∑ _ : Fin r, ∑ m : {m // m ∈ orders},
        ENNReal.ofReal
          (2 * Real.exp (-τ m ^ 2 / (2 * ((4 : ℝ) ^ (m : ℕ) / 3)))) := by
      apply Finset.sum_le_sum
      intro i _
      apply Finset.sum_le_sum
      intro m _
      have heq :
          {z | τ m ≤ |iteratedDerivWithin m
            (sourceTaylorRescaled (hiddenCoordinate (decodeInitialization z).1
              (decodeInitialization z).2 i)) (Icc 0 1) 0|} =
          {z | τ m ≤ |uniformFixedBlockHiddenTaylorLinearFunctional n r
            (initializationUniformFixedBlock n r z)
            (initializationHiddenWeightRowVector n r i z) m|} := by
        ext z
        simp only [mem_setOf_eq]
        rw [uniformFixedBlockHiddenTaylorLinearFunctional_eq_iteratedDerivWithin
          i z m (horders m m.2)]
      rw [heq]
      exact
        initialization_uniformFixedBlockHiddenTaylorLinearFunctional_absTail_measure_le_four_pow_div_three
          n r i m hn (horders m m.2) (hτ m m.2)

end

end MMNNTrain
