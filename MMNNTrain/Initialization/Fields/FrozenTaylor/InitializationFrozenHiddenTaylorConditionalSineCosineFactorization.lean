import MMNNTrain.Initialization.Fields.FrozenTaylor.InitializationFrozenHiddenTaylorConditionalCoefficientNormalForm
import MMNNTrain.Initialization.Fields.FrozenTaylor.InitializationFrozenHiddenTaylorConditionalReferenceCosineFiniteMargin

/-!
The literal finite sine--cosine interaction behind the frozen analysis map.

This identifies the entry of the existing all-cosine residual analysis matrix
with the finite `sine * section * cosine` interaction.  It is the
finite-dimensional coefficient form corresponding to the manuscript's
covariance product, without introducing square-root operators or asserting a
margin for them.
-/

namespace MMNNTrain

open MeasureTheory

noncomputable section

/-- A conditional sine--cosine interaction is the `L²` pairing of its
sine-section row with its frozen cosine row. -/
theorem frozenHiddenTaylorConditionalCoefficientInteraction_eq_inner
    (n r M : ℕ) (e : NonAmplitudeEnvironment n r) (v : ℝ → ℝ) (hv : Continuous v)
    (l k : Fin n) :
    frozenHiddenTaylorConditionalCoefficientInteraction n r M e v l k =
      inner ℝ (frozenHiddenTaylorConditionalSineSectionL2 n r M e v hv l)
        (outerWeightMatrixEnvironmentFrozenHiddenTaylorCosineFeatureL2 n r M
          (outerWeightMatrixEnvironmentTuple n r (nonAmplitudeEnvironmentLift n r e))
          (initializationOuterWeightMatrix n r (nonAmplitudeEnvironmentLift n r e)) k) := by
  rw [L2.inner_def]
  unfold frozenHiddenTaylorConditionalCoefficientInteraction
  apply integral_congr_ae
  filter_upwards [frozenHiddenTaylorConditionalSineSectionL2_coeFn_ae n r M e v hv l,
    outerWeightMatrixEnvironmentFrozenHiddenTaylorCosineFeatureL2_coeFn_ae n r M
      (outerWeightMatrixEnvironmentTuple n r (nonAmplitudeEnvironmentLift n r e))
      (initializationOuterWeightMatrix n r (nonAmplitudeEnvironmentLift n r e)) k] with
      x hsine hcosine
  rw [hsine, hcosine, Real.inner_apply]
  unfold frozenHiddenTaylorConditionalSineSection
  ring

/-- The all-cosine residual analysis matrix is the normalized literal
sine--cosine interaction matrix. -/
theorem frozenHiddenTaylorConditionalAllCosineResidualAnalysisMatrix_apply_eq_interaction
    {n r M : ℕ} (e : NonAmplitudeEnvironment n r) (v : ℝ → ℝ) (hv : Continuous v)
    (i k : Fin n) :
    frozenHiddenTaylorConditionalAllCosineResidualAnalysisMatrix
      (n := n) (r := r) (M := M) e v hv i k =
      Real.sqrt (1 / 3 : ℝ) * (n : ℝ)⁻¹ *
        frozenHiddenTaylorConditionalCoefficientInteraction n r M e v k i := by
  have hinteraction :
      inner ℝ
        (outerWeightMatrixEnvironmentFrozenHiddenTaylorCosineFeatureL2 n r M
          (outerWeightMatrixEnvironmentTuple n r (nonAmplitudeEnvironmentLift n r e))
          (initializationOuterWeightMatrix n r (nonAmplitudeEnvironmentLift n r e)) i)
        (frozenHiddenTaylorConditionalSineSectionL2 n r M e v hv k) =
        frozenHiddenTaylorConditionalCoefficientInteraction n r M e v k i := by
    rw [real_inner_comm]
    exact (frozenHiddenTaylorConditionalCoefficientInteraction_eq_inner n r M e v hv k i).symm
  unfold frozenHiddenTaylorConditionalAllCosineResidualAnalysisMatrix
  calc
    Real.sqrt (1 / 3 : ℝ) * (Real.sqrt (n : ℝ))⁻¹ *
        (Real.sqrt (n : ℝ))⁻¹ *
        inner ℝ
          (outerWeightMatrixEnvironmentFrozenHiddenTaylorCosineFeatureL2 n r M
            (outerWeightMatrixEnvironmentTuple n r (nonAmplitudeEnvironmentLift n r e))
            (initializationOuterWeightMatrix n r (nonAmplitudeEnvironmentLift n r e)) i)
          (frozenHiddenTaylorConditionalSineSectionL2 n r M e v hv k) =
        Real.sqrt (1 / 3 : ℝ) * (Real.sqrt (n : ℝ))⁻¹ *
          (Real.sqrt (n : ℝ))⁻¹ *
          frozenHiddenTaylorConditionalCoefficientInteraction n r M e v k i := by
          rw [hinteraction]
    _ = Real.sqrt (1 / 3 : ℝ) * ((Real.sqrt (n : ℝ))⁻¹ ^ 2) *
          frozenHiddenTaylorConditionalCoefficientInteraction n r M e v k i := by
          ring
    _ = _ := by
      rw [inv_pow, Real.sq_sqrt (Nat.cast_nonneg n)]

end

end MMNNTrain
