import MMNNTrain.Initialization.ProbabilityBounds.InitializationMaxTails

/-!
Finite union bounds for the full initialized outer-weight matrix.  This
module concerns only the `n × r` outer-weight block, not all parameter
families.
-/

namespace MMNNTrain

open MeasureTheory
open ProbabilityTheory

noncomputable section

/-- The event that some initialized outer-weight matrix entry exceeds `ε` in
absolute value. -/
def outerWeightMatrixAbsTailEvent (n r : ℕ) (ε : ℝ) :
    Set (InitializationCoordinate n r → ℝ) :=
  ⋃ k, outerWeightRowAbsTailEvent n r k ε

/-- Membership in the matrix event is precisely existence of an outer-weight
matrix entry whose absolute value exceeds the threshold. -/
theorem mem_outerWeightMatrixAbsTailEvent_iff (n r : ℕ) (ε : ℝ)
    (z : InitializationCoordinate n r → ℝ) :
    z ∈ outerWeightMatrixAbsTailEvent n r ε ↔
      ∃ k : Fin n, ∃ i : Fin r, ε ≤ |z (.outerWeight k i)| := by
  simp [outerWeightMatrixAbsTailEvent, mem_outerWeightRowAbsTailEvent_iff]

/-- A finite double-union bound for the maximum absolute initialized
outer-weight matrix entry. -/
theorem initialization_outerWeight_matrix_absTail_measure_le
    (n r : ℕ) {ε : ℝ} (hε : 0 ≤ ε) :
    (initializationProbabilitySpace n r :
      Measure (InitializationCoordinate n r → ℝ)).real
      (outerWeightMatrixAbsTailEvent n r ε) ≤
      ∑ _k : Fin n, ∑ _i : Fin r,
        2 * Real.exp (-ε ^ 2 / (2 * (outerWeightVariance r : ℝ))) := by
  calc
    (initializationProbabilitySpace n r :
      Measure (InitializationCoordinate n r → ℝ)).real
      (outerWeightMatrixAbsTailEvent n r ε) =
      (initializationProbabilitySpace n r :
        Measure (InitializationCoordinate n r → ℝ)).real
        (⋃ k, outerWeightRowAbsTailEvent n r k ε) := rfl
    _ ≤ ∑ k, (initializationProbabilitySpace n r :
        Measure (InitializationCoordinate n r → ℝ)).real
        (outerWeightRowAbsTailEvent n r k ε) :=
      measureReal_iUnion_fintype_le (fun k : Fin n => outerWeightRowAbsTailEvent n r k ε)
    _ ≤ ∑ _k : Fin n, ∑ _i : Fin r,
        2 * Real.exp (-ε ^ 2 / (2 * (outerWeightVariance r : ℝ))) := by
      apply Finset.sum_le_sum
      intro k _
      exact initialization_outerWeight_row_absTail_measure_le n r k hε

end

end MMNNTrain
