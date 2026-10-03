import MMNNTrain.Initialization.Covariance.InitializationOuterFeatureMatrixAnchorRemainderReassembly
import MMNNTrain.Initialization.Fields.FrozenTaylor.InitializationFrozenHiddenTaylorConditionalReferenceCosineFiveRowMinor

/-! Row-local phase, sine, and cosine identities on a common outer-feature fibre. -/

namespace MMNNTrain

open MeasureTheory ProbabilityTheory

noncomputable section

theorem nonAmplitudeEnvironmentCompactifiedChordSection_outerFeatureMatrixReassembly_eq
    {n r : ℕ}
    (e : (Finset.univ \ initializationOuterFeatureCoordinates n r :
      Finset (InitializationCoordinate n r)) → ℝ)
    (rows rows' : Fin n → ℝ × (Fin r → ℝ)) (x y : ℝ) :
    nonAmplitudeEnvironmentCompactifiedChordSection n r x y
        (nonAmplitudeEnvironmentTuple n r (outerFeatureMatrixReassembly n r e rows)) =
      nonAmplitudeEnvironmentCompactifiedChordSection n r x y
        (nonAmplitudeEnvironmentTuple n r (outerFeatureMatrixReassembly n r e rows')) := by
  rfl

/-- A frozen phase sees only its own complete outer row on a common fibre. -/
theorem frozenHiddenTaylorPhase_outerFeatureMatrixReassembly_eq_of_eq_at
    {n r M : ℕ}
    (e : (Finset.univ \ initializationOuterFeatureCoordinates n r :
      Finset (InitializationCoordinate n r)) → ℝ)
    (rows rows' : Fin n → ℝ × (Fin r → ℝ)) (k : Fin n) (t : ℝ)
    (hrow : rows k = rows' k) :
    outerWeightMatrixEnvironmentFrozenHiddenTaylorPhase n r M
        (outerWeightMatrixEnvironmentTuple n r (nonAmplitudeEnvironmentLift n r
          (nonAmplitudeEnvironmentTuple n r (outerFeatureMatrixReassembly n r e rows))))
        (initializationOuterWeightMatrix n r (nonAmplitudeEnvironmentLift n r
          (nonAmplitudeEnvironmentTuple n r (outerFeatureMatrixReassembly n r e rows)))) k t =
      outerWeightMatrixEnvironmentFrozenHiddenTaylorPhase n r M
        (outerWeightMatrixEnvironmentTuple n r (nonAmplitudeEnvironmentLift n r
          (nonAmplitudeEnvironmentTuple n r (outerFeatureMatrixReassembly n r e rows'))))
        (initializationOuterWeightMatrix n r (nonAmplitudeEnvironmentLift n r
          (nonAmplitudeEnvironmentTuple n r (outerFeatureMatrixReassembly n r e rows')))) k t := by
  simp [outerWeightMatrixEnvironmentFrozenHiddenTaylorPhase,
    outerWeightMatrixEnvironmentHiddenTaylorPolynomial,
    outerWeightMatrixEnvironmentHiddenTaylorMatrix,
    outerWeightMatrixEnvironmentHiddenBias,
    outerWeightMatrixEnvironmentHiddenWeightRow,
    uniformFixedBlockFromOuterWeightMatrixEnvironment,
    uniformFixedBlockHiddenTaylorLinearFunctional,
    fixedParametersOfUniformFixedBlock, sourceRescaledInnerTaylorLinearCoefficient,
    initializationOuterWeightMatrix, outerWeightMatrixEnvironmentTuple,
    nonAmplitudeEnvironmentLift, nonAmplitudeEnvironmentTuple,
    outerFeatureMatrixReassembly, hrow]

theorem frozenHiddenTaylorSineFeature_outerFeatureMatrixReassembly_eq_of_eq_at
    {n r M : ℕ}
    (e : (Finset.univ \ initializationOuterFeatureCoordinates n r :
      Finset (InitializationCoordinate n r)) → ℝ)
    (rows rows' : Fin n → ℝ × (Fin r → ℝ)) (k : Fin n) (t : ℝ)
    (hrow : rows k = rows' k) :
    outerWeightMatrixEnvironmentFrozenHiddenTaylorSineFeature n r M
        (outerWeightMatrixEnvironmentTuple n r (nonAmplitudeEnvironmentLift n r
          (nonAmplitudeEnvironmentTuple n r (outerFeatureMatrixReassembly n r e rows))))
        (initializationOuterWeightMatrix n r (nonAmplitudeEnvironmentLift n r
          (nonAmplitudeEnvironmentTuple n r (outerFeatureMatrixReassembly n r e rows)))) k t =
      outerWeightMatrixEnvironmentFrozenHiddenTaylorSineFeature n r M
        (outerWeightMatrixEnvironmentTuple n r (nonAmplitudeEnvironmentLift n r
          (nonAmplitudeEnvironmentTuple n r (outerFeatureMatrixReassembly n r e rows'))))
        (initializationOuterWeightMatrix n r (nonAmplitudeEnvironmentLift n r
          (nonAmplitudeEnvironmentTuple n r (outerFeatureMatrixReassembly n r e rows')))) k t := by
  unfold outerWeightMatrixEnvironmentFrozenHiddenTaylorSineFeature
  rw [frozenHiddenTaylorPhase_outerFeatureMatrixReassembly_eq_of_eq_at
    (M := M) e rows rows' k ((t + 1) / 2) hrow]

theorem frozenHiddenTaylorCosineFeature_outerFeatureMatrixReassembly_eq_of_eq_at
    {n r M : ℕ}
    (e : (Finset.univ \ initializationOuterFeatureCoordinates n r :
      Finset (InitializationCoordinate n r)) → ℝ)
    (rows rows' : Fin n → ℝ × (Fin r → ℝ)) (k : Fin n) (t : ℝ)
    (hrow : rows k = rows' k) :
    outerWeightMatrixEnvironmentFrozenHiddenTaylorCosineFeature n r M
        (outerWeightMatrixEnvironmentTuple n r (nonAmplitudeEnvironmentLift n r
          (nonAmplitudeEnvironmentTuple n r (outerFeatureMatrixReassembly n r e rows))))
        (initializationOuterWeightMatrix n r (nonAmplitudeEnvironmentLift n r
          (nonAmplitudeEnvironmentTuple n r (outerFeatureMatrixReassembly n r e rows)))) k t =
      outerWeightMatrixEnvironmentFrozenHiddenTaylorCosineFeature n r M
        (outerWeightMatrixEnvironmentTuple n r (nonAmplitudeEnvironmentLift n r
          (nonAmplitudeEnvironmentTuple n r (outerFeatureMatrixReassembly n r e rows'))))
        (initializationOuterWeightMatrix n r (nonAmplitudeEnvironmentLift n r
          (nonAmplitudeEnvironmentTuple n r (outerFeatureMatrixReassembly n r e rows')))) k t := by
  unfold outerWeightMatrixEnvironmentFrozenHiddenTaylorCosineFeature
  rw [frozenHiddenTaylorPhase_outerFeatureMatrixReassembly_eq_of_eq_at
    (M := M) e rows rows' k ((t + 1) / 2) hrow]

end

end MMNNTrain
