import MMNNTrain.Initialization.Fields.ChordJets.InitializationFrozenHiddenTaylorChordJetActualFlatGoodProbability
import MMNNTrain.Initialization.Fields.ChordJets.InitializationFrozenHiddenTaylorChordJetGridConditionalMeasurability

/-!
# Pointwise flat-source/normal-matrix bridge for the full chart event

The chart synthesis evaluates the original flat source only through its
selected normal projection.  This identifies its realized chart norm with
the chart synthesis driven by the phase-exposed normal matrix, pointwise.
-/

namespace MMNNTrain

noncomputable section

/-- The chart input obtained by projecting the original outer matrix is
exactly the coordinate form of the selected normal matrix. -/
theorem chordJetNormalSourceProjection_actualOuter_eq_selectedNormalMatrix
    (n r M : ℕ) (z : InitializationCoordinate n r → ℝ) :
    chordJetNormalSourceProjection n r M (outerWeightMatrixEnvironmentTuple n r z)
      (outerWeightMatrixEuclideanCoordinates n r (initializationOuterWeightMatrix n r z)) =
    outerWeightMatrixEuclideanCoordinates n r
      (initializationOuterWeightMatrixEnvironmentHiddenTaylorProjectionPairFunctional
        n r M z).snd := by
  rw [chordJetNormalSourceProjection_eq_normalFlatMap]
  congr 1

#print axioms chordJetNormalSourceProjection_actualOuter_eq_selectedNormalMatrix

/-- Consequently the full chart `L²` synthesis has identical values on the
realized original flat source and the selected normal matrix. -/
theorem frozenChordJetChartSynthesis_actualOuter_eq_selectedNormalMatrix
    {n r M : ℕ} (hn : 0 < n)
    (z : InitializationCoordinate n r → ℝ)
    (hfrequency : ∀ j,
      |(fixedParametersOfUniformFixedBlock (r := r)
        (uniformFixedBlockFromOuterWeightMatrixEnvironment n r
          (outerWeightMatrixEnvironmentTuple n r z))).innerFrequency j| ≤ 1)
    (target : RealTrigPolynomial) :
    let e := outerWeightMatrixEnvironmentTuple n r z
    let A := (initializationOuterWeightMatrixEnvironmentHiddenTaylorProjectionPairFunctional
      n r M z).fst
    frozenChordJetChartSynthesis (M := M)
      (fixedParametersOfUniformFixedBlock (r := r)
        (uniformFixedBlockFromOuterWeightMatrixEnvironment n r e)) hn hfrequency
      e A target.eval target.continuous_eval
        (chordJetNormalSourceProjection n r M e
          (outerWeightMatrixEuclideanCoordinates n r (initializationOuterWeightMatrix n r z))) =
    frozenChordJetChartSynthesis (M := M)
      (fixedParametersOfUniformFixedBlock (r := r)
        (uniformFixedBlockFromOuterWeightMatrixEnvironment n r e)) hn hfrequency
      e A target.eval target.continuous_eval
        (outerWeightMatrixEuclideanCoordinates n r
          (initializationOuterWeightMatrixEnvironmentHiddenTaylorProjectionPairFunctional
            n r M z).snd) := by
  intro e A
  rw [chordJetNormalSourceProjection_actualOuter_eq_selectedNormalMatrix]

#print axioms frozenChordJetChartSynthesis_actualOuter_eq_selectedNormalMatrix

end

end MMNNTrain
