import MMNNTrain.InitializationUniformFixedHiddenTaylorUnconditionalTail

/-!
The one-row unconditional hidden-Taylor tail can be unioned over finitely many
rows and selected positive orders.  This is a finite simultaneous event only:
it does not control a complex circle, an outer feature, or an all-order tail.
-/

namespace MMNNTrain

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

noncomputable section

/-- The event that at least one selected positive-order row-linear hidden
Taylor coefficient of the randomized uniform fixed block exceeds `ε`. -/
def initializationUniformFixedBlockHiddenTaylorFiniteOrderAbsTailEvent
    (n r : ℕ) (orders : Finset ℕ) (ε : ℝ) :
    Set (InitializationCoordinate n r → ℝ) :=
  ⋃ i : Fin r, ⋃ m : {m // m ∈ orders},
    {z | ε ≤ |uniformFixedBlockHiddenTaylorLinearFunctional n r
      (initializationUniformFixedBlock n r z)
      (initializationHiddenWeightRowVector n r i z) m|}

/-- Membership in the finite simultaneous event means that one chosen row and
one selected order exceeds the common threshold. -/
theorem mem_initializationUniformFixedBlockHiddenTaylorFiniteOrderAbsTailEvent_iff
    (n r : ℕ) (orders : Finset ℕ) (ε : ℝ)
    (z : InitializationCoordinate n r → ℝ) :
    z ∈ initializationUniformFixedBlockHiddenTaylorFiniteOrderAbsTailEvent
      n r orders ε ↔
      ∃ i : Fin r, ∃ m ∈ orders, ε ≤
        |uniformFixedBlockHiddenTaylorLinearFunctional n r
          (initializationUniformFixedBlock n r z)
          (initializationHiddenWeightRowVector n r i z) m| := by
  simp only [initializationUniformFixedBlockHiddenTaylorFiniteOrderAbsTailEvent,
    mem_iUnion, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨i, m, hm⟩
    exact ⟨i, m, m.2, hm⟩
  · rintro ⟨i, m, hm, htail⟩
    exact ⟨i, ⟨m, hm⟩, htail⟩

/-- Under the initialization law, the finite simultaneous hidden Taylor event
has the sum of the explicit row/order Gaussian tails. -/
theorem initialization_uniformFixedBlockHiddenTaylorFiniteOrder_absTail_measure_le_four_pow_div_three
    (n r : ℕ) (orders : Finset ℕ) (hn : n ≠ 0)
    (horders : ∀ m ∈ orders, 0 < m) {ε : ℝ} (hε : 0 < ε) :
    (initializationProbabilitySpace n r :
      Measure (InitializationCoordinate n r → ℝ))
      (initializationUniformFixedBlockHiddenTaylorFiniteOrderAbsTailEvent
        n r orders ε) ≤
      ∑ _ : Fin r, ∑ m : {m // m ∈ orders},
        ENNReal.ofReal
          (2 * Real.exp (-ε ^ 2 / (2 * ((4 : ℝ) ^ (m : ℕ) / 3)))) := by
  calc
    (initializationProbabilitySpace n r :
      Measure (InitializationCoordinate n r → ℝ))
        (initializationUniformFixedBlockHiddenTaylorFiniteOrderAbsTailEvent
          n r orders ε) =
      (initializationProbabilitySpace n r :
        Measure (InitializationCoordinate n r → ℝ))
        (⋃ i : Fin r, ⋃ m : {m // m ∈ orders},
          {z | ε ≤ |uniformFixedBlockHiddenTaylorLinearFunctional n r
            (initializationUniformFixedBlock n r z)
            (initializationHiddenWeightRowVector n r i z) m|}) := rfl
    _ ≤ ∑ i : Fin r, (initializationProbabilitySpace n r :
        Measure (InitializationCoordinate n r → ℝ))
        (⋃ m : {m // m ∈ orders},
          {z | ε ≤ |uniformFixedBlockHiddenTaylorLinearFunctional n r
            (initializationUniformFixedBlock n r z)
            (initializationHiddenWeightRowVector n r i z) m|}) :=
      measure_iUnion_fintype_le _ _
    _ ≤ ∑ i : Fin r, ∑ m : {m // m ∈ orders},
        (initializationProbabilitySpace n r :
          Measure (InitializationCoordinate n r → ℝ))
          {z | ε ≤ |uniformFixedBlockHiddenTaylorLinearFunctional n r
            (initializationUniformFixedBlock n r z)
            (initializationHiddenWeightRowVector n r i z) m|} := by
      apply Finset.sum_le_sum
      intro i _
      exact measure_iUnion_fintype_le _ _
    _ ≤ ∑ _ : Fin r, ∑ m : {m // m ∈ orders},
        ENNReal.ofReal
          (2 * Real.exp (-ε ^ 2 / (2 * ((4 : ℝ) ^ (m : ℕ) / 3)))) := by
      apply Finset.sum_le_sum
      intro i _
      apply Finset.sum_le_sum
      intro m _
      exact
        initialization_uniformFixedBlockHiddenTaylorLinearFunctional_absTail_measure_le_four_pow_div_three
          n r i m hn (horders m m.2) hε

end

end MMNNTrain
