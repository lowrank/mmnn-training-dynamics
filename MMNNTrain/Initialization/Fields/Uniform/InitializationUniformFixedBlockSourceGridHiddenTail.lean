import MMNNTrain.Initialization.Fields.Uniform.InitializationUniformFixedHiddenTaylorFixedPointTail

/-!
Finite source-grid/row/order Gaussian tails for positive derivatives of the
actual initialized hidden coordinates when the fixed block is randomized.

The grid is deterministic and finite.  This file is only a literal finite
union bound: it does not compare points of the grid, bound the interval
between sites, or establish a complex or outer-layer estimate.
-/

namespace MMNNTrain

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

noncomputable section

/-- The bad event that a selected positive source-rescaled hidden derivative
of an actual initialization exceeds `ε` at one deterministic source-grid
site and one hidden row. -/
def initializationSourceGridHiddenTaylorDerivativeAbsTailEvent
    (n r : ℕ) (sites : Finset ℝ) (orders : Finset ℕ) (ε : ℝ) :
    Set (InitializationCoordinate n r → ℝ) :=
  ⋃ t ∈ sites, ⋃ i : Fin r, ⋃ m : {m // m ∈ orders},
    {z | ε ≤ |iteratedDerivWithin m
      (sourceTaylorRescaled (hiddenCoordinate (decodeInitialization z).1
        (decodeInitialization z).2 i)) (Icc 0 1) t|}

/-- A deterministic finite source grid costs the literal sum of its
pointwise row/order Gaussian tails.  No source-continuum conclusion is made.
-/
theorem initialization_sourceGridHiddenTaylorDerivative_absTail_measure_le_four_pow_div_three
    (n r : ℕ) (sites : Finset ℝ) (orders : Finset ℕ)
    (hsites : ∀ t ∈ sites, t ∈ Icc (0 : ℝ) 1)
    (horders : ∀ m ∈ orders, 0 < m) (hn : n ≠ 0)
    {ε : ℝ} (hε : 0 < ε) :
    (initializationProbabilitySpace n r :
      Measure (InitializationCoordinate n r → ℝ))
      (initializationSourceGridHiddenTaylorDerivativeAbsTailEvent
        n r sites orders ε) ≤
      ∑ t ∈ sites, ∑ i : Fin r, ∑ m : {m // m ∈ orders},
        ENNReal.ofReal
          (2 * Real.exp (-ε ^ 2 / (2 * ((4 : ℝ) ^ (m : ℕ) / 3)))) := by
  calc
    (initializationProbabilitySpace n r :
        Measure (InitializationCoordinate n r → ℝ))
        (initializationSourceGridHiddenTaylorDerivativeAbsTailEvent
          n r sites orders ε) =
      (initializationProbabilitySpace n r :
        Measure (InitializationCoordinate n r → ℝ))
        (⋃ t ∈ sites, ⋃ i : Fin r, ⋃ m : {m // m ∈ orders},
          {z | ε ≤ |iteratedDerivWithin m
            (sourceTaylorRescaled (hiddenCoordinate (decodeInitialization z).1
              (decodeInitialization z).2 i)) (Icc 0 1) t|}) := rfl
    _ ≤ ∑ t ∈ sites, (initializationProbabilitySpace n r :
        Measure (InitializationCoordinate n r → ℝ))
        (⋃ i : Fin r, ⋃ m : {m // m ∈ orders},
          {z | ε ≤ |iteratedDerivWithin m
            (sourceTaylorRescaled (hiddenCoordinate (decodeInitialization z).1
              (decodeInitialization z).2 i)) (Icc 0 1) t|}) :=
      measure_biUnion_finset_le sites (fun t => ⋃ i : Fin r,
        ⋃ m : {m // m ∈ orders},
          {z | ε ≤ |iteratedDerivWithin m
            (sourceTaylorRescaled (hiddenCoordinate (decodeInitialization z).1
              (decodeInitialization z).2 i)) (Icc 0 1) t|})
    _ ≤ ∑ t ∈ sites, ∑ i : Fin r,
        (initializationProbabilitySpace n r :
          Measure (InitializationCoordinate n r → ℝ))
          (⋃ m : {m // m ∈ orders},
            {z | ε ≤ |iteratedDerivWithin m
              (sourceTaylorRescaled (hiddenCoordinate (decodeInitialization z).1
                (decodeInitialization z).2 i)) (Icc 0 1) t|}) := by
      apply Finset.sum_le_sum
      intro t ht
      exact measure_iUnion_fintype_le _ _
    _ ≤ ∑ t ∈ sites, ∑ i : Fin r, ∑ m : {m // m ∈ orders},
        (initializationProbabilitySpace n r :
          Measure (InitializationCoordinate n r → ℝ))
          {z | ε ≤ |iteratedDerivWithin m
            (sourceTaylorRescaled (hiddenCoordinate (decodeInitialization z).1
              (decodeInitialization z).2 i)) (Icc 0 1) t|} := by
      apply Finset.sum_le_sum
      intro t ht
      apply Finset.sum_le_sum
      intro i hi
      exact measure_iUnion_fintype_le _ _
    _ ≤ ∑ t ∈ sites, ∑ i : Fin r, ∑ m : {m // m ∈ orders},
        ENNReal.ofReal
          (2 * Real.exp (-ε ^ 2 / (2 * ((4 : ℝ) ^ (m : ℕ) / 3)))) := by
      apply Finset.sum_le_sum
      intro t ht
      apply Finset.sum_le_sum
      intro i hi
      apply Finset.sum_le_sum
      intro m hm
      exact
        initialization_sourceRescaledHiddenTaylorDerivativeAt_unconditional_absTail_measure_le_four_pow_div_three
          n r i m (horders m m.2) t (hsites t ht) hn hε

end

end MMNNTrain
