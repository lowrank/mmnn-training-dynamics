import MMNNTrain.Initialization.Conditioning.OuterWeights.InitializationOuterWeightRowLinearTail

/-!
Finite-union Gaussian tails for the same deterministic linear functional of
every initialized outer-weight row.
-/

namespace MMNNTrain

open MeasureTheory

noncomputable section

/-- The one-row event for a deterministic linear functional of the outer
weights. -/
def outerWeightRowWeightedAbsTailEvent
    (n r : ℕ) (k : Fin n) (a : Fin r → ℝ) (ε : ℝ) :
    Set (InitializationCoordinate n r → ℝ) :=
  {z | ε ≤ |∑ i, a i * z (.outerWeight k i)|}

/-- The event that a fixed outer-row linear functional exceeds a threshold
on at least one output row. -/
def outerWeightRowsWeightedAbsTailEvent
    (n r : ℕ) (a : Fin r → ℝ) (ε : ℝ) :
    Set (InitializationCoordinate n r → ℝ) :=
  ⋃ k, outerWeightRowWeightedAbsTailEvent n r k a ε

/-- A finite union over output rows preserves the one-row Gaussian variance
proxy exactly, with the literal finite row sum as the prefactor. -/
theorem initialization_outerWeight_rows_weighted_absTail_measure_le
    (n r : ℕ) (a : Fin r → ℝ) {ε : ℝ} (hε : 0 ≤ ε) :
    (initializationProbabilitySpace n r :
      Measure (InitializationCoordinate n r → ℝ)).real
      (outerWeightRowsWeightedAbsTailEvent n r a ε) ≤
      ∑ _k : Fin n, 2 * Real.exp (-ε ^ 2 /
        (2 * (outerWeightLinearVarianceProxy r a : ℝ))) := by
  calc
    (initializationProbabilitySpace n r :
      Measure (InitializationCoordinate n r → ℝ)).real
        (outerWeightRowsWeightedAbsTailEvent n r a ε) =
        (initializationProbabilitySpace n r :
          Measure (InitializationCoordinate n r → ℝ)).real
          (⋃ k, outerWeightRowWeightedAbsTailEvent n r k a ε) := rfl
    _ ≤ ∑ k, (initializationProbabilitySpace n r :
        Measure (InitializationCoordinate n r → ℝ)).real
        (outerWeightRowWeightedAbsTailEvent n r k a ε) :=
      measureReal_iUnion_fintype_le
        (fun k : Fin n => outerWeightRowWeightedAbsTailEvent n r k a ε)
    _ ≤ ∑ _k : Fin n, 2 * Real.exp (-ε ^ 2 /
        (2 * (outerWeightLinearVarianceProxy r a : ℝ))) := by
      apply Finset.sum_le_sum
      intro k _
      simpa only [outerWeightRowWeightedAbsTailEvent] using
        initialization_outerWeight_row_weighted_absTail_measure_le n r k a hε

end

end MMNNTrain
