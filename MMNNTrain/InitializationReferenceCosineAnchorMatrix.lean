import MMNNTrain.InitializationReferenceCosineAnchorL2

/-! The generic two-row locality identity for one selected-minor entry. -/

namespace MMNNTrain

open MeasureTheory ProbabilityTheory

noncomputable section

theorem frozenHiddenTaylorConditionalReferenceCosineFiveRowMinorMatrix_reassembly_eq_of_eq_at
    {n r M : ℕ}
    (e : (Finset.univ \ initializationOuterFeatureCoordinates n r :
      Finset (InitializationCoordinate n r)) → ℝ)
    (rows rows' : Fin n → ℝ × (Fin r → ℝ)) (v : ℝ → ℝ) (hv : Continuous v)
    (s : Fin 5 → Fin n) (i : Fin 5) (k : Fin n)
    (hcos : rows (s i) = rows' (s i)) (hsine : rows k = rows' k) :
    frozenHiddenTaylorConditionalReferenceCosineFiveRowMinorMatrix
        (n := n) (r := r) (M := M)
        (nonAmplitudeEnvironmentTuple n r (outerFeatureMatrixReassembly n r e rows)) v hv s i k =
      frozenHiddenTaylorConditionalReferenceCosineFiveRowMinorMatrix
        (n := n) (r := r) (M := M)
        (nonAmplitudeEnvironmentTuple n r (outerFeatureMatrixReassembly n r e rows'))
        v hv s i k := by
  change Real.sqrt (1 / 3 : ℝ) * (Real.sqrt (n : ℝ))⁻¹ * (Real.sqrt (n : ℝ))⁻¹ *
      inner ℝ
        (outerWeightMatrixEnvironmentFrozenHiddenTaylorCosineFeatureL2 n r M
          (outerWeightMatrixEnvironmentTuple n r (nonAmplitudeEnvironmentLift n r
            (nonAmplitudeEnvironmentTuple n r (outerFeatureMatrixReassembly n r e rows))))
          (initializationOuterWeightMatrix n r (nonAmplitudeEnvironmentLift n r
            (nonAmplitudeEnvironmentTuple n r (outerFeatureMatrixReassembly n r e rows)))) (s i))
        (frozenHiddenTaylorConditionalSineSectionL2 n r M
          (nonAmplitudeEnvironmentTuple n r (outerFeatureMatrixReassembly n r e rows)) v hv k) =
    Real.sqrt (1 / 3 : ℝ) * (Real.sqrt (n : ℝ))⁻¹ * (Real.sqrt (n : ℝ))⁻¹ *
      inner ℝ
        (outerWeightMatrixEnvironmentFrozenHiddenTaylorCosineFeatureL2 n r M
          (outerWeightMatrixEnvironmentTuple n r (nonAmplitudeEnvironmentLift n r
            (nonAmplitudeEnvironmentTuple n r (outerFeatureMatrixReassembly n r e rows'))))
          (initializationOuterWeightMatrix n r (nonAmplitudeEnvironmentLift n r
            (nonAmplitudeEnvironmentTuple n r (outerFeatureMatrixReassembly n r e rows')))) (s i))
        (frozenHiddenTaylorConditionalSineSectionL2 n r M
          (nonAmplitudeEnvironmentTuple n r (outerFeatureMatrixReassembly n r e rows')) v hv k)
  rw [frozenHiddenTaylorCosineFeatureL2_outerFeatureMatrixReassembly_eq_of_eq_at
    (M := M) e rows rows' (s i) hcos,
    frozenHiddenTaylorSineSectionL2_outerFeatureMatrixReassembly_eq_of_eq_at
      (M := M) e rows rows' v hv k hsine]

end

end MMNNTrain
