import MMNNTrain.Initialization.ProbabilityBounds.InitializationTails

/-!
Finite union bounds for the maximum absolute entry of one initialized
outer-weight row.  The event is deliberately restricted to one row; no
all-parameter concentration event is asserted here.
-/

namespace MMNNTrain

open MeasureTheory
open ProbabilityTheory

noncomputable section

/-- The event that the `i`th outer-weight entry of row `k` exceeds `ε` in
absolute value. -/
def outerWeightAbsTailEvent (n r : ℕ) (k : Fin n) (i : Fin r) (ε : ℝ) :
    Set (InitializationCoordinate n r → ℝ) :=
  {z | ε ≤ |z (.outerWeight k i)|}

/-- The event that some entry of initialized outer-weight row `k` exceeds
`ε` in absolute value. -/
def outerWeightRowAbsTailEvent (n r : ℕ) (k : Fin n) (ε : ℝ) :
    Set (InitializationCoordinate n r → ℝ) :=
  ⋃ i, outerWeightAbsTailEvent n r k i ε

/-- Membership in the row event is precisely existence of a coordinate whose
absolute value exceeds the threshold. -/
theorem mem_outerWeightRowAbsTailEvent_iff (n r : ℕ) (k : Fin n) (ε : ℝ)
    (z : InitializationCoordinate n r → ℝ) :
    z ∈ outerWeightRowAbsTailEvent n r k ε ↔
      ∃ i : Fin r, ε ≤ |z (.outerWeight k i)| := by
  simp [outerWeightRowAbsTailEvent, outerWeightAbsTailEvent]

/-- The two-sided scalar tail bound for one initialized outer-weight entry. -/
theorem initialization_outerWeight_absTail_measure_le
    (n r : ℕ) (k : Fin n) (i : Fin r) {ε : ℝ} (hε : 0 ≤ ε) :
    (initializationProbabilitySpace n r :
      Measure (InitializationCoordinate n r → ℝ)).real
      (outerWeightAbsTailEvent n r k i ε) ≤
      2 * Real.exp (-ε ^ 2 / (2 * (outerWeightVariance r : ℝ))) := by
  have hPos :
      (initializationProbabilitySpace n r :
        Measure (InitializationCoordinate n r → ℝ)).real
        {z | ε ≤ z (.outerWeight k i)} ≤
        Real.exp (-ε ^ 2 / (2 * (outerWeightVariance r : ℝ))) :=
    initialization_outerWeight_measure_ge_le n r k i hε
  have hNeg :
      (initializationProbabilitySpace n r :
        Measure (InitializationCoordinate n r → ℝ)).real
        {z | ε ≤ -z (.outerWeight k i)} ≤
        Real.exp (-ε ^ 2 / (2 * (outerWeightVariance r : ℝ))) := by
    simpa only [Pi.neg_apply] using
      (initialization_outerWeight_hasSubgaussianMGF n r k i).neg.measure_ge_le hε
  rw [show outerWeightAbsTailEvent n r k i ε =
      {z | ε ≤ z (.outerWeight k i)} ∪ {z | ε ≤ -z (.outerWeight k i)} by
        ext z
        simp only [outerWeightAbsTailEvent, Set.mem_ofPred_eq, Set.mem_union]
        exact le_abs]
  calc
    (initializationProbabilitySpace n r :
      Measure (InitializationCoordinate n r → ℝ)).real
        ({z | ε ≤ z (.outerWeight k i)} ∪ {z | ε ≤ -z (.outerWeight k i)}) ≤
        (initializationProbabilitySpace n r :
          Measure (InitializationCoordinate n r → ℝ)).real {z | ε ≤ z (.outerWeight k i)} +
        (initializationProbabilitySpace n r :
          Measure (InitializationCoordinate n r → ℝ)).real {z | ε ≤ -z (.outerWeight k i)} :=
      measureReal_union_le _ _
    _ ≤ Real.exp (-ε ^ 2 / (2 * (outerWeightVariance r : ℝ))) +
        Real.exp (-ε ^ 2 / (2 * (outerWeightVariance r : ℝ))) := by
      gcongr
    _ = 2 * Real.exp (-ε ^ 2 / (2 * (outerWeightVariance r : ℝ))) := by ring

/-- A finite union bound for the event that some entry in one initialized
outer-weight row exceeds `ε` in absolute value. -/
theorem initialization_outerWeight_row_absTail_measure_le
    (n r : ℕ) (k : Fin n) {ε : ℝ} (hε : 0 ≤ ε) :
    (initializationProbabilitySpace n r :
      Measure (InitializationCoordinate n r → ℝ)).real
      (outerWeightRowAbsTailEvent n r k ε) ≤
      ∑ _i : Fin r, 2 * Real.exp (-ε ^ 2 / (2 * (outerWeightVariance r : ℝ))) := by
  calc
    (initializationProbabilitySpace n r :
      Measure (InitializationCoordinate n r → ℝ)).real
      (outerWeightRowAbsTailEvent n r k ε) =
      (initializationProbabilitySpace n r :
        Measure (InitializationCoordinate n r → ℝ)).real
        (⋃ i, outerWeightAbsTailEvent n r k i ε) := rfl
    _ ≤ ∑ i, (initializationProbabilitySpace n r :
        Measure (InitializationCoordinate n r → ℝ)).real
        (outerWeightAbsTailEvent n r k i ε) :=
      measureReal_iUnion_fintype_le (fun i : Fin r => outerWeightAbsTailEvent n r k i ε)
    _ ≤ ∑ _i : Fin r, 2 * Real.exp (-ε ^ 2 / (2 * (outerWeightVariance r : ℝ))) := by
      apply Finset.sum_le_sum
      intro i _
      exact initialization_outerWeight_absTail_measure_le n r k i hε

end

end MMNNTrain
