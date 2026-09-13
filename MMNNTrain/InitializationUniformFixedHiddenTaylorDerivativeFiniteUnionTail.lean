import MMNNTrain.InitializationUniformFixedHiddenTaylorDerivativeBridge
import MMNNTrain.InitializationUniformFixedHiddenTaylorUnconditionalFiniteUnionTail

/-!
The finite selected-order tail event can be stated for the actual decoded
source-rescaled hidden-coordinate derivatives.  At positive orders this is
definitionally the same random event as the row-linear uniform-fixed-block
functional event, so its unconditional finite-union estimate transfers
without another probability argument.

This remains a finite simultaneous statement: it has no complex-circle,
outer-layer, or all-order conclusion.
-/

namespace MMNNTrain

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

noncomputable section

/-- The event that an actual decoded source-rescaled hidden-coordinate
derivative in one selected positive order and one row exceeds `ε`. -/
def initializationUniformFixedBlockHiddenTaylorDerivativeFiniteOrderAbsTailEvent
    (n r : ℕ) (orders : Finset ℕ) (ε : ℝ) :
    Set (InitializationCoordinate n r → ℝ) :=
  ⋃ i : Fin r, ⋃ m : {m // m ∈ orders},
    {z | ε ≤ |iteratedDerivWithin m
      (sourceTaylorRescaled (hiddenCoordinate (decodeInitialization z).1
        (decodeInitialization z).2 i)) (Icc 0 1) 0|}

/-- For selected positive orders, the actual derivative finite-tail event is
exactly the randomized uniform-fixed-block row-linear functional event. -/
theorem initializationUniformFixedBlockHiddenTaylorDerivativeFiniteOrderAbsTailEvent_eq
    (n r : ℕ) (orders : Finset ℕ) (ε : ℝ)
    (horders : ∀ m ∈ orders, 0 < m) :
    initializationUniformFixedBlockHiddenTaylorDerivativeFiniteOrderAbsTailEvent
      n r orders ε =
      initializationUniformFixedBlockHiddenTaylorFiniteOrderAbsTailEvent
        n r orders ε := by
  ext z
  simp only [initializationUniformFixedBlockHiddenTaylorDerivativeFiniteOrderAbsTailEvent,
    initializationUniformFixedBlockHiddenTaylorFiniteOrderAbsTailEvent,
    mem_iUnion, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨i, m, htail⟩
    refine ⟨i, m, ?_⟩
    rw [uniformFixedBlockHiddenTaylorLinearFunctional_eq_iteratedDerivWithin
      i z m (horders m m.2)]
    exact htail
  · rintro ⟨i, m, htail⟩
    refine ⟨i, m, ?_⟩
    rw [← uniformFixedBlockHiddenTaylorLinearFunctional_eq_iteratedDerivWithin
      i z m (horders m m.2)]
    exact htail

/-- Under the initialization law, the actual finite selected-order
source-rescaled hidden-derivative event has the explicit row/order Gaussian
union bound on the uniform fixed block. -/
theorem initialization_uniformFixedBlockHiddenTaylorDerivativeFiniteOrder_absTail_measure_le_four_pow_div_three
    (n r : ℕ) (orders : Finset ℕ) (hn : n ≠ 0)
    (horders : ∀ m ∈ orders, 0 < m) {ε : ℝ} (hε : 0 < ε) :
    (initializationProbabilitySpace n r :
      Measure (InitializationCoordinate n r → ℝ))
      (initializationUniformFixedBlockHiddenTaylorDerivativeFiniteOrderAbsTailEvent
        n r orders ε) ≤
      ∑ _ : Fin r, ∑ m : {m // m ∈ orders},
        ENNReal.ofReal
          (2 * Real.exp (-ε ^ 2 / (2 * ((4 : ℝ) ^ (m : ℕ) / 3)))) := by
  rw [initializationUniformFixedBlockHiddenTaylorDerivativeFiniteOrderAbsTailEvent_eq
    n r orders ε horders]
  exact
    initialization_uniformFixedBlockHiddenTaylorFiniteOrder_absTail_measure_le_four_pow_div_three
      n r orders hn horders hε

end

end MMNNTrain
