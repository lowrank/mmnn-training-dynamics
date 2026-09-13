import MMNNTrain.InitializationHiddenTaylorFixedOrderTail

/-!
Finite-union Gaussian tails for finitely many positive Taylor orders of the
source-rescaled hidden coordinates, with the fixed block deterministic.  This
does not condition on a random fixed block or create a simultaneous analytic
circle event.
-/

namespace MMNNTrain

open MeasureTheory ProbabilityTheory Set

noncomputable section

/-- The absolute-tail exceedance event for one source-rescaled hidden Taylor
derivative at a deterministic fixed block. -/
def fixedHiddenTaylorDerivativeAbsTailEvent {n r : ℕ}
    (fixed : FixedParameters n r) (i : Fin r) (m : ℕ) (ε : ℝ) :
    Set (InitializationCoordinate n r → ℝ) :=
  {z | ε ≤ |iteratedDerivWithin m
    (sourceTaylorRescaled (hiddenCoordinate fixed (decodeInitialization z).2 i))
    (Icc 0 1) 0|}

/-- The event that one of the selected positive Taylor orders of one hidden
row exceeds the common threshold. -/
def fixedHiddenTaylorFiniteOrderAbsTailEvent {n r : ℕ}
    (fixed : FixedParameters n r) (orders : Finset ℕ) (ε : ℝ) :
    Set (InitializationCoordinate n r → ℝ) :=
  ⋃ i : Fin r, ⋃ m : {m // m ∈ orders},
    fixedHiddenTaylorDerivativeAbsTailEvent fixed i m ε

/-- Membership in the finite-order event is an exceedance at one hidden row
and one selected Taylor order. -/
theorem mem_fixedHiddenTaylorFiniteOrderAbsTailEvent_iff {n r : ℕ}
    (fixed : FixedParameters n r) (orders : Finset ℕ) (ε : ℝ)
    (z : InitializationCoordinate n r → ℝ) :
    z ∈ fixedHiddenTaylorFiniteOrderAbsTailEvent fixed orders ε ↔
      ∃ i : Fin r, ∃ m ∈ orders, ε ≤ |iteratedDerivWithin m
        (sourceTaylorRescaled (hiddenCoordinate fixed (decodeInitialization z).2 i))
        (Icc 0 1) 0| := by
  simp only [fixedHiddenTaylorFiniteOrderAbsTailEvent,
    fixedHiddenTaylorDerivativeAbsTailEvent, mem_iUnion, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨i, m, hm⟩
    exact ⟨i, m, m.2, hm⟩
  · rintro ⟨i, m, hm, htail⟩
    exact ⟨i, ⟨m, hm⟩, htail⟩

/-- A finite union bound over all hidden rows and any finite collection of
positive source-rescaled Taylor orders.  The right-hand side retains each
order's exact deterministic variance proxy. -/
theorem initialization_fixedHiddenTaylorFiniteOrder_absTail_measure_le
    {n r : ℕ} (fixed : FixedParameters n r) (orders : Finset ℕ)
    (horders : ∀ m ∈ orders, 0 < m) {ε : ℝ} (hε : 0 ≤ ε) :
    (initializationProbabilitySpace n r :
      Measure (InitializationCoordinate n r → ℝ)).real
      (fixedHiddenTaylorFiniteOrderAbsTailEvent fixed orders ε) ≤
      ∑ _ : Fin r, ∑ m : {m // m ∈ orders},
        2 * Real.exp (-ε ^ 2 /
          (2 * (sourceRescaledHiddenTaylorVarianceProxy fixed m : ℝ))) := by
  calc
    (initializationProbabilitySpace n r :
      Measure (InitializationCoordinate n r → ℝ)).real
        (fixedHiddenTaylorFiniteOrderAbsTailEvent fixed orders ε) =
      (initializationProbabilitySpace n r :
        Measure (InitializationCoordinate n r → ℝ)).real
        (⋃ i : Fin r, ⋃ m : {m // m ∈ orders},
          fixedHiddenTaylorDerivativeAbsTailEvent fixed i m ε) := rfl
    _ ≤ ∑ i : Fin r, (initializationProbabilitySpace n r :
        Measure (InitializationCoordinate n r → ℝ)).real
        (⋃ m : {m // m ∈ orders},
          fixedHiddenTaylorDerivativeAbsTailEvent fixed i m ε) :=
      measureReal_iUnion_fintype_le (fun i : Fin r =>
        ⋃ m : {m // m ∈ orders},
          fixedHiddenTaylorDerivativeAbsTailEvent fixed i m ε)
    _ ≤ ∑ i : Fin r, ∑ m : {m // m ∈ orders},
        (initializationProbabilitySpace n r :
          Measure (InitializationCoordinate n r → ℝ)).real
          (fixedHiddenTaylorDerivativeAbsTailEvent fixed i m ε) := by
      apply Finset.sum_le_sum
      intro i _
      exact measureReal_iUnion_fintype_le (fun m : {m // m ∈ orders} =>
        fixedHiddenTaylorDerivativeAbsTailEvent fixed i m ε)
    _ ≤ ∑ i : Fin r, ∑ m : {m // m ∈ orders},
        2 * Real.exp (-ε ^ 2 /
          (2 * (sourceRescaledHiddenTaylorVarianceProxy fixed m : ℝ))) := by
      apply Finset.sum_le_sum
      intro i _
      apply Finset.sum_le_sum
      intro m _
      exact initialization_sourceRescaledHiddenTaylorDerivative_absTail_measure_le
        fixed i m (horders m m.2) hε

end

end MMNNTrain
