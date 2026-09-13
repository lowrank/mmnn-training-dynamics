import MMNNTrain.InitializationHiddenCoordinateChordTail

/-!
A finite-row union bound for one fixed pair of source points.

The event here ranges over hidden rows only.  It does not discretize source
points and contains no uniform-pair, shell, lower-chord, or adaptive claim.
-/

namespace MMNNTrain

open MeasureTheory ProbabilityTheory Set
open scoped NNReal

noncomputable section

/-- At fixed source points, at least one initialized hidden-coordinate chord
exceeds the threshold. -/
def initializationHiddenCoordinateChordRowsAbsTailEvent
    (n r : ℕ) (x y ε : ℝ) :
    Set (InitializationCoordinate n r → ℝ) :=
  ⋃ i : Fin r, {z | ε ≤ |hiddenCoordinate (decodeInitialization z).1
    (decodeInitialization z).2 i x -
      hiddenCoordinate (decodeInitialization z).1 (decodeInitialization z).2 i y|}

/-- A finite union over hidden rows retains the literal sum of the fixed-pair
one-row Gaussian chord tails. -/
theorem initialization_hiddenCoordinateChordRows_absTail_measure_le_sum
    (n r : ℕ) (x y : ℝ) (hn : n ≠ 0) {ε : ℝ} (hε : 0 ≤ ε) :
    (initializationProbabilitySpace n r :
      Measure (InitializationCoordinate n r → ℝ)).real
      (initializationHiddenCoordinateChordRowsAbsTailEvent n r x y ε) ≤
      ∑ _i : Fin r, 2 * Real.exp (-ε ^ 2 /
        (2 * ((4 / 3 : ℝ≥0) : ℝ))) := by
  calc
    (initializationProbabilitySpace n r :
      Measure (InitializationCoordinate n r → ℝ)).real
        (initializationHiddenCoordinateChordRowsAbsTailEvent n r x y ε) =
        (initializationProbabilitySpace n r :
          Measure (InitializationCoordinate n r → ℝ)).real
          (⋃ i : Fin r, {z | ε ≤ |hiddenCoordinate (decodeInitialization z).1
            (decodeInitialization z).2 i x -
              hiddenCoordinate (decodeInitialization z).1
                (decodeInitialization z).2 i y|}) := rfl
    _ ≤ ∑ i : Fin r, (initializationProbabilitySpace n r :
        Measure (InitializationCoordinate n r → ℝ)).real
        {z | ε ≤ |hiddenCoordinate (decodeInitialization z).1
          (decodeInitialization z).2 i x -
            hiddenCoordinate (decodeInitialization z).1
              (decodeInitialization z).2 i y|} :=
      measureReal_iUnion_fintype_le (fun i : Fin r =>
        {z | ε ≤ |hiddenCoordinate (decodeInitialization z).1
          (decodeInitialization z).2 i x -
            hiddenCoordinate (decodeInitialization z).1
              (decodeInitialization z).2 i y|})
    _ ≤ ∑ _i : Fin r, 2 * Real.exp (-ε ^ 2 /
        (2 * ((4 / 3 : ℝ≥0) : ℝ))) := by
      apply Finset.sum_le_sum
      intro i _
      exact initialization_hiddenCoordinate_sub_absTail_measure_le
        n r i x y hn hε

/-- The literal finite-row tail sum is the usual `2 r` prefactor. -/
theorem initialization_hiddenCoordinateChordRows_absTail_measure_le
    (n r : ℕ) (x y : ℝ) (hn : n ≠ 0) {ε : ℝ} (hε : 0 ≤ ε) :
    (initializationProbabilitySpace n r :
      Measure (InitializationCoordinate n r → ℝ)).real
      (initializationHiddenCoordinateChordRowsAbsTailEvent n r x y ε) ≤
      2 * (r : ℝ) * Real.exp (-ε ^ 2 /
        (2 * ((4 / 3 : ℝ≥0) : ℝ))) := by
  calc
    (initializationProbabilitySpace n r :
      Measure (InitializationCoordinate n r → ℝ)).real
        (initializationHiddenCoordinateChordRowsAbsTailEvent n r x y ε) ≤
        ∑ _i : Fin r, 2 * Real.exp (-ε ^ 2 /
          (2 * ((4 / 3 : ℝ≥0) : ℝ))) :=
      initialization_hiddenCoordinateChordRows_absTail_measure_le_sum n r x y hn hε
    _ = 2 * (r : ℝ) * Real.exp (-ε ^ 2 /
        (2 * ((4 / 3 : ℝ≥0) : ℝ))) := by
      simp
      ring

end

end MMNNTrain
