import MMNNTrain.InitializationFixedHiddenTaylorFiniteUnionTail
import MMNNTrain.InitializationHiddenTaylorUniformVarianceTail

/-!
Finite simultaneous tail bound for selected positive source-rescaled hidden
Taylor derivatives on a deterministic unit-frequency block.  This only joins
the finite union bound with the uniform variance envelope; it neither
conditions on a random fixed block nor controls a continuum of complex points.
-/

namespace MMNNTrain

open MeasureTheory ProbabilityTheory Set

noncomputable section

/-- On a deterministic unit-frequency block, the finite event that a selected
positive hidden Taylor derivative exceeds `ε` has the explicit union bound
obtained by using the variance proxy `4^m / 3` for each selected order. -/
theorem initialization_fixedHiddenTaylorFiniteOrder_absTail_measure_le_four_pow_div_three
    {n r : ℕ} (fixed : FixedParameters n r) (orders : Finset ℕ)
    (horders : ∀ m ∈ orders, 0 < m) (hn : n ≠ 0)
    (hfrequency : ∀ j, |fixed.innerFrequency j| ≤ 1) {ε : ℝ} (hε : 0 < ε) :
    (initializationProbabilitySpace n r :
      Measure (InitializationCoordinate n r → ℝ)).real
      (fixedHiddenTaylorFiniteOrderAbsTailEvent fixed orders ε) ≤
      ∑ _ : Fin r, ∑ m : {m // m ∈ orders},
        2 * Real.exp (-ε ^ 2 / (2 * ((4 : ℝ) ^ (m : ℕ) / 3))) := by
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
        2 * Real.exp (-ε ^ 2 / (2 * ((4 : ℝ) ^ (m : ℕ) / 3))) := by
      apply Finset.sum_le_sum
      intro i _
      apply Finset.sum_le_sum
      intro m _
      exact initialization_sourceRescaledHiddenTaylorDerivative_absTail_measure_le_four_pow_div_three
        fixed i m (horders m m.2) hn hfrequency hε

end

end MMNNTrain
