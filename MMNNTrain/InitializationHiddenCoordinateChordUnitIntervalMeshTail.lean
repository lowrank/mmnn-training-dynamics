import MMNNTrain.InitializationHiddenCoordinateChordSitePairFiniteUnionTail
import MMNNTrain.InitializationUnitIntervalMesh

/-!
Cardinality specialization of the fixed finite-source-pair hidden-chord tail
to the explicit unit-interval mesh.  This is not a mesh-to-continuum transfer.
-/

namespace MMNNTrain

open MeasureTheory ProbabilityTheory Set
open scoped NNReal

noncomputable section

/-- On the prescribed `N + 1` unit-interval mesh nodes, ordered source pairs
cost exactly the square of the mesh cardinality in the finite-pair tail bound.
No statement about points between nodes is made. -/
theorem initialization_hiddenCoordinateChord_unitIntervalMesh_absTail_measure_le
    (n r N : ℕ) (hN : 0 < N) (hn : n ≠ 0) {ε : ℝ} (hε : 0 ≤ ε) :
    (initializationProbabilitySpace n r :
      Measure (InitializationCoordinate n r → ℝ)).real
      (initializationHiddenCoordinateChordSitePairAbsTailEvent n r
        (unitIntervalMesh N) ε) ≤
      2 * (r : ℝ) * ((N + 1 : ℕ) : ℝ) ^ 2 * Real.exp (-ε ^ 2 /
        (2 * ((4 / 3 : ℝ≥0) : ℝ))) := by
  simpa only [card_unitIntervalMesh hN] using
    (initialization_hiddenCoordinateChordSitePair_absTail_measure_le
      n r (unitIntervalMesh N) hn hε)

end

end MMNNTrain
