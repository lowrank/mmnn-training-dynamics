import MMNNTrain.Initialization.Compression.Taylor.InitializationDirectTaylorThreeSector
import MMNNTrain.Initialization.EntryEvent.InitializationFullEntryDirectTaylorEuclideanErrorCauchy

/-!
The deterministic low-rank residual bridge for the direct-Taylor source
compression.

If the ambient direct-Taylor error is small in operator norm, retaining only
the high singular sector approximates the actual source map: the small sector
costs its threshold and the null sector is killed by the compression.  This
is finite-dimensional source-operator bookkeeping only; it makes no
population-covariance or dynamics claim.
-/

namespace MMNNTrain

noncomputable section

/-- The ambient direct-Taylor compression restricted to its high singular
sector, viewed again on the full Euclidean amplitude domain. -/
noncomputable def sourceInitialAmplitudeDirectTaylorHighApproximation
    {n r : ℕ} (e : NonAmplitudeEnvironment n r) (M : ℕ) (τ : ℝ) :
    InitialAmplitudeEuclideanSpace n →L[ℝ] InitialAmplitudeL2HilbertField r :=
  (sourceInitialAmplitudeDirectTaylorL2HilbertEuclideanCompressionAmbient e M).toContinuousLinearMap.comp
    (sourceDirectTaylorHighSingularProjection e M τ)

/-- The high direct-Taylor singular sector has the existing polynomial rank
budget. -/
theorem finrank_sourceDirectTaylorHighSingularSubspace_le
    {n r : ℕ} (e : NonAmplitudeEnvironment n r) (M : ℕ) {τ : ℝ} (hτ : 0 < τ) :
    Module.finrank ℝ ↥(sourceDirectTaylorHighSingularSubspace e M τ) ≤
      (r + 1) * (M + 1) := by
  calc
    Module.finrank ℝ ↥(sourceDirectTaylorHighSingularSubspace e M τ) ≤
        Module.finrank ℝ
          (sourceInitialAmplitudeDirectTaylorL2HilbertEuclideanGram e M).range :=
      Submodule.finrank_mono
        (sourceDirectTaylorHighSingularSubspace_le_gram_range e M hτ)
    _ ≤ (r + 1) * (M + 1) :=
      finrank_range_sourceInitialAmplitudeDirectTaylorL2HilbertEuclideanGram e M

/-- A global direct-Taylor error bound and a positive spectral threshold give
an operator-norm approximation of the actual source map by its high singular
sector. -/
theorem opNorm_sourceInitialAmplitudeL2HilbertEuclidean_sub_directTaylorHighApproximation_le
    {n r : ℕ} (e : NonAmplitudeEnvironment n r) (M : ℕ) {δ τ : ℝ}
    (hδ : ‖sourceInitialAmplitudeDirectTaylorEuclideanError e M‖ ≤ δ)
    (hτ : 0 < τ) :
    ‖sourceInitialAmplitudeL2HilbertEuclideanContinuousLinearMap e -
        sourceInitialAmplitudeDirectTaylorHighApproximation e M τ‖ ≤ δ + τ := by
  have hδ_nonneg : 0 ≤ δ := (norm_nonneg _).trans hδ
  apply ContinuousLinearMap.opNorm_le_bound _ (add_nonneg hδ_nonneg hτ.le)
  intro x
  have hsum := DFunLike.congr_fun
    (sourceDirectTaylorThresholdProjections_sum_eq_id e M hτ) x
  have hx :
      sourceDirectTaylorHighSingularProjection e M τ x +
          sourceDirectTaylorSmallSingularProjection e M τ x +
        sourceDirectTaylorNullSingularProjection e M x = x := by
    simpa only [add_apply, ContinuousLinearMap.id_apply] using hsum
  have hcompression :
      sourceInitialAmplitudeDirectTaylorL2HilbertEuclideanCompressionAmbient e M x =
        sourceInitialAmplitudeDirectTaylorL2HilbertEuclideanCompressionAmbient e M
            (sourceDirectTaylorHighSingularProjection e M τ x) +
          sourceInitialAmplitudeDirectTaylorL2HilbertEuclideanCompressionAmbient e M
            (sourceDirectTaylorSmallSingularProjection e M τ x) +
        sourceInitialAmplitudeDirectTaylorL2HilbertEuclideanCompressionAmbient e M
            (sourceDirectTaylorNullSingularProjection e M x) := by
    calc
      sourceInitialAmplitudeDirectTaylorL2HilbertEuclideanCompressionAmbient e M x =
          sourceInitialAmplitudeDirectTaylorL2HilbertEuclideanCompressionAmbient e M
            (sourceDirectTaylorHighSingularProjection e M τ x +
              sourceDirectTaylorSmallSingularProjection e M τ x +
                sourceDirectTaylorNullSingularProjection e M x) := by rw [hx]
      _ = _ := by simp only [map_add]
  have hnull :
      sourceInitialAmplitudeDirectTaylorL2HilbertEuclideanCompressionAmbient e M
          (sourceDirectTaylorNullSingularProjection e M x) = 0 := by
    rw [sourceInitialAmplitudeDirectTaylorL2HilbertEuclideanCompressionAmbient_apply]
    have hzero : sourceInitialAmplitudeDirectTaylorL2HilbertEuclideanCompression e M
        (sourceDirectTaylorNullSingularProjection e M x) = 0 := by
      exact LinearMap.congr_fun
        (sourceInitialAmplitudeDirectTaylorL2HilbertEuclideanCompression_comp_nullProjection e M) x
    simp only [hzero, Submodule.coe_zero]
  have hresidual :
      sourceInitialAmplitudeL2HilbertEuclideanContinuousLinearMap e x -
          sourceInitialAmplitudeDirectTaylorHighApproximation e M τ x =
        sourceInitialAmplitudeDirectTaylorEuclideanError e M x +
          sourceInitialAmplitudeDirectTaylorL2HilbertEuclideanCompressionAmbient e M
            (sourceDirectTaylorSmallSingularProjection e M τ x) := by
    rw [sourceInitialAmplitudeDirectTaylorEuclideanError_apply, hcompression, hnull]
    simp only [sourceInitialAmplitudeDirectTaylorHighApproximation,
      ContinuousLinearMap.comp_apply]
    abel
  calc
    ‖(sourceInitialAmplitudeL2HilbertEuclideanContinuousLinearMap e -
        sourceInitialAmplitudeDirectTaylorHighApproximation e M τ) x‖ =
      ‖sourceInitialAmplitudeDirectTaylorEuclideanError e M x +
          sourceInitialAmplitudeDirectTaylorL2HilbertEuclideanCompressionAmbient e M
            (sourceDirectTaylorSmallSingularProjection e M τ x)‖ := by
        rw [sub_apply, hresidual]
    _ ≤ ‖sourceInitialAmplitudeDirectTaylorEuclideanError e M x‖ +
        ‖sourceInitialAmplitudeDirectTaylorL2HilbertEuclideanCompressionAmbient e M
          (sourceDirectTaylorSmallSingularProjection e M τ x)‖ := norm_add_le _ _
    _ ≤ δ * ‖x‖ + τ * ‖x‖ := by
      apply add_le_add
      · calc
          ‖sourceInitialAmplitudeDirectTaylorEuclideanError e M x‖ ≤
              ‖sourceInitialAmplitudeDirectTaylorEuclideanError e M‖ * ‖x‖ :=
            (sourceInitialAmplitudeDirectTaylorEuclideanError e M).le_opNorm x
          _ ≤ δ * ‖x‖ := by
            exact mul_le_mul_of_nonneg_right hδ (norm_nonneg _)
      · rw [sourceInitialAmplitudeDirectTaylorL2HilbertEuclideanCompressionAmbient_apply]
        exact
          norm_sourceInitialAmplitudeDirectTaylorL2HilbertEuclideanCompression_smallProjection_apply_le
            e M hτ x
    _ = (δ + τ) * ‖x‖ := by ring

end

end MMNNTrain
