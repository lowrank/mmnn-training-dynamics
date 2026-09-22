import MMNNTrain.InitializationReferenceCosineAnchorPhase

/-! `L²` row-locality consequences of the common-fibre phase identities. -/

namespace MMNNTrain

open MeasureTheory ProbabilityTheory

noncomputable section

theorem frozenHiddenTaylorSineSectionL2_outerFeatureMatrixReassembly_eq_of_eq_at
    {n r M : ℕ}
    (e : (Finset.univ \ initializationOuterFeatureCoordinates n r :
      Finset (InitializationCoordinate n r)) → ℝ)
    (rows rows' : Fin n → ℝ × (Fin r → ℝ)) (v : ℝ → ℝ) (hv : Continuous v)
    (k : Fin n) (hrow : rows k = rows' k) :
    frozenHiddenTaylorConditionalSineSectionL2 n r M
        (nonAmplitudeEnvironmentTuple n r (outerFeatureMatrixReassembly n r e rows)) v hv k =
      frozenHiddenTaylorConditionalSineSectionL2 n r M
        (nonAmplitudeEnvironmentTuple n r (outerFeatureMatrixReassembly n r e rows')) v hv k := by
  apply Lp.ext
  filter_upwards [
    frozenHiddenTaylorConditionalSineSectionL2_coeFn_ae n r M
      (nonAmplitudeEnvironmentTuple n r (outerFeatureMatrixReassembly n r e rows)) v hv k,
    frozenHiddenTaylorConditionalSineSectionL2_coeFn_ae n r M
      (nonAmplitudeEnvironmentTuple n r (outerFeatureMatrixReassembly n r e rows')) v hv k] with t
      hleft hright
  rw [hleft, hright]
  unfold frozenHiddenTaylorConditionalSineSection
  rw [frozenHiddenTaylorSineFeature_outerFeatureMatrixReassembly_eq_of_eq_at
    (M := M) e rows rows' k t hrow]

theorem frozenHiddenTaylorCosineFeatureL2_outerFeatureMatrixReassembly_eq_of_eq_at
    {n r M : ℕ}
    (e : (Finset.univ \ initializationOuterFeatureCoordinates n r :
      Finset (InitializationCoordinate n r)) → ℝ)
    (rows rows' : Fin n → ℝ × (Fin r → ℝ)) (k : Fin n) (hrow : rows k = rows' k) :
    outerWeightMatrixEnvironmentFrozenHiddenTaylorCosineFeatureL2 n r M
        (outerWeightMatrixEnvironmentTuple n r (nonAmplitudeEnvironmentLift n r
          (nonAmplitudeEnvironmentTuple n r (outerFeatureMatrixReassembly n r e rows))))
        (initializationOuterWeightMatrix n r (nonAmplitudeEnvironmentLift n r
          (nonAmplitudeEnvironmentTuple n r (outerFeatureMatrixReassembly n r e rows)))) k =
      outerWeightMatrixEnvironmentFrozenHiddenTaylorCosineFeatureL2 n r M
        (outerWeightMatrixEnvironmentTuple n r (nonAmplitudeEnvironmentLift n r
          (nonAmplitudeEnvironmentTuple n r (outerFeatureMatrixReassembly n r e rows'))))
        (initializationOuterWeightMatrix n r (nonAmplitudeEnvironmentLift n r
          (nonAmplitudeEnvironmentTuple n r (outerFeatureMatrixReassembly n r e rows')))) k := by
  apply Lp.ext
  filter_upwards [
    outerWeightMatrixEnvironmentFrozenHiddenTaylorCosineFeatureL2_coeFn_ae n r M
      (outerWeightMatrixEnvironmentTuple n r (nonAmplitudeEnvironmentLift n r
        (nonAmplitudeEnvironmentTuple n r (outerFeatureMatrixReassembly n r e rows))))
      (initializationOuterWeightMatrix n r (nonAmplitudeEnvironmentLift n r
        (nonAmplitudeEnvironmentTuple n r (outerFeatureMatrixReassembly n r e rows)))) k,
    outerWeightMatrixEnvironmentFrozenHiddenTaylorCosineFeatureL2_coeFn_ae n r M
      (outerWeightMatrixEnvironmentTuple n r (nonAmplitudeEnvironmentLift n r
        (nonAmplitudeEnvironmentTuple n r (outerFeatureMatrixReassembly n r e rows'))))
      (initializationOuterWeightMatrix n r (nonAmplitudeEnvironmentLift n r
        (nonAmplitudeEnvironmentTuple n r (outerFeatureMatrixReassembly n r e rows')))) k] with t
      hleft hright
  rw [hleft, hright]
  exact frozenHiddenTaylorCosineFeature_outerFeatureMatrixReassembly_eq_of_eq_at
    (M := M) e rows rows' k t hrow

end

end MMNNTrain
