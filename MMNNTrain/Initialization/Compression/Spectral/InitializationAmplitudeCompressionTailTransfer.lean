import MMNNTrain.Initialization.Conditioning.Amplitudes.InitializationAmplitudeThresholdContraction

/-!
The deterministic reduction from a finite compression error to the null
spectral sector.

The source's remaining analytic lemma must bound the compression error in an
`H^10` norm.  This file proves the reusable finite-dimensional implication in
the already-realized Hilbert setting, without asserting that analytic bound.
-/

namespace MMNNTrain

noncomputable section

/-- View the finite source compression as a map into the ambient Hilbert
field, rather than into its finite Legendre subspace. -/
noncomputable def sourceShiftedLegendreL2HilbertEuclideanCompressionAmbient
    {n r : ℕ} (e : NonAmplitudeEnvironment n r) (M : ℕ) :
    InitialAmplitudeEuclideanSpace n →L[ℝ] InitialAmplitudeL2HilbertField r :=
  (shiftedLegendreL2HilbertSubspace r M).subtypeL.comp
    (sourceShiftedLegendreL2HilbertEuclideanCompression e M)

/-- On the null projector, the source field is exactly its compression
error, because the finite compression vanishes there. -/
theorem sourceInitialAmplitudeL2HilbertEuclideanContinuousLinearMap_nullProjection_apply_eq_compressionError
    {n r : ℕ} (e : NonAmplitudeEnvironment n r) (M : ℕ)
    (x : InitialAmplitudeEuclideanSpace n) :
    sourceInitialAmplitudeL2HilbertEuclideanContinuousLinearMap e
        (sourceNullSingularProjection e M x) =
      (sourceInitialAmplitudeL2HilbertEuclideanContinuousLinearMap e -
        sourceShiftedLegendreL2HilbertEuclideanCompressionAmbient e M)
        (sourceNullSingularProjection e M x) := by
  rw [sub_apply]
  have hnull' : (sourceShiftedLegendreL2HilbertEuclideanCompression e M).toLinearMap
      ((sourceNullSingularProjection e M).toLinearMap x) = 0 := by
    rw [← LinearMap.comp_apply]
    exact LinearMap.congr_fun
      (sourceShiftedLegendreL2HilbertEuclideanCompression_comp_sourceNullSingularProjection e M) x
  change sourceInitialAmplitudeL2HilbertEuclideanContinuousLinearMap e
      (sourceNullSingularProjection e M x) =
    sourceInitialAmplitudeL2HilbertEuclideanContinuousLinearMap e
      (sourceNullSingularProjection e M x) -
      ↑((sourceShiftedLegendreL2HilbertEuclideanCompression e M).toLinearMap
        ((sourceNullSingularProjection e M).toLinearMap x))
  rw [hnull']
  simp

/-- The source field on the null spectral projector is bounded by the
operator norm of the ambient compression error. -/
theorem norm_sourceInitialAmplitudeL2HilbertEuclideanContinuousLinearMap_nullProjection_apply_le_compressionError
    {n r : ℕ} (e : NonAmplitudeEnvironment n r) (M : ℕ)
    (x : InitialAmplitudeEuclideanSpace n) :
    ‖sourceInitialAmplitudeL2HilbertEuclideanContinuousLinearMap e
        (sourceNullSingularProjection e M x)‖ ≤
      ‖sourceInitialAmplitudeL2HilbertEuclideanContinuousLinearMap e -
          sourceShiftedLegendreL2HilbertEuclideanCompressionAmbient e M‖ * ‖x‖ := by
  rw [sourceInitialAmplitudeL2HilbertEuclideanContinuousLinearMap_nullProjection_apply_eq_compressionError]
  calc
    ‖(sourceInitialAmplitudeL2HilbertEuclideanContinuousLinearMap e -
        sourceShiftedLegendreL2HilbertEuclideanCompressionAmbient e M)
        (sourceNullSingularProjection e M x)‖ ≤
      ‖sourceInitialAmplitudeL2HilbertEuclideanContinuousLinearMap e -
          sourceShiftedLegendreL2HilbertEuclideanCompressionAmbient e M‖ *
        ‖sourceNullSingularProjection e M x‖ :=
      (sourceInitialAmplitudeL2HilbertEuclideanContinuousLinearMap e -
        sourceShiftedLegendreL2HilbertEuclideanCompressionAmbient e M).le_opNorm _
    _ ≤ ‖sourceInitialAmplitudeL2HilbertEuclideanContinuousLinearMap e -
          sourceShiftedLegendreL2HilbertEuclideanCompressionAmbient e M‖ * ‖x‖ := by
      apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
      rw [sourceNullSingularProjection]
      exact (sourceNullSingularSubspace e M).norm_starProjection_apply_le x

/-- The null-sector source operator is controlled by the ambient compression
error operator. -/
theorem opNorm_sourceInitialAmplitudeL2HilbertEuclideanContinuousLinearMap_comp_sourceNullSingularProjection_le_compressionError
    {n r : ℕ} (e : NonAmplitudeEnvironment n r) (M : ℕ) :
    ‖(sourceInitialAmplitudeL2HilbertEuclideanContinuousLinearMap e).comp
        (sourceNullSingularProjection e M)‖ ≤
      ‖sourceInitialAmplitudeL2HilbertEuclideanContinuousLinearMap e -
          sourceShiftedLegendreL2HilbertEuclideanCompressionAmbient e M‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
  intro x
  rw [ContinuousLinearMap.comp_apply]
  exact
    norm_sourceInitialAmplitudeL2HilbertEuclideanContinuousLinearMap_nullProjection_apply_le_compressionError e M x

/-- Any supplied ambient compression-error bound transfers directly to the
null-sector source operator. -/
theorem opNorm_sourceInitialAmplitudeL2HilbertEuclideanContinuousLinearMap_comp_sourceNullSingularProjection_le_of_compressionError
    {n r : ℕ} (e : NonAmplitudeEnvironment n r) (M : ℕ) {ε : ℝ}
    (hε : ‖sourceInitialAmplitudeL2HilbertEuclideanContinuousLinearMap e -
      sourceShiftedLegendreL2HilbertEuclideanCompressionAmbient e M‖ ≤ ε) :
    ‖(sourceInitialAmplitudeL2HilbertEuclideanContinuousLinearMap e).comp
        (sourceNullSingularProjection e M)‖ ≤ ε :=
  (opNorm_sourceInitialAmplitudeL2HilbertEuclideanContinuousLinearMap_comp_sourceNullSingularProjection_le_compressionError e M).trans hε

end

end MMNNTrain
