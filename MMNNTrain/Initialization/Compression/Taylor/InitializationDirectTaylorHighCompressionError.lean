import MMNNTrain.Initialization.SourceOutput.InitializationSourceOutputCovarianceLowRank

/-!
The hard high spectral cutoff approximates the direct-Taylor compression
itself at its threshold.  This separates that deterministic error from the
additional source-to-compression Taylor error.
-/

namespace MMNNTrain

open MeasureTheory

noncomputable section

/-- The ambient direct-Taylor compression viewed as a continuous linear map. -/
noncomputable def directTaylorCompressionAmbientCLM
    {n r : ℕ} (e : NonAmplitudeEnvironment n r) (M : ℕ) :
    InitialAmplitudeEuclideanSpace n →L[ℝ] InitialAmplitudeL2HilbertField r :=
  (sourceInitialAmplitudeDirectTaylorL2HilbertEuclideanCompressionAmbient e M).toContinuousLinearMap

/-- The output coordinate of the uncut direct-Taylor source compression. -/
noncomputable def sourceInitialAmplitudeOutputL2HilbertEuclideanDirectTaylorCompression
    {n r : ℕ} (e : NonAmplitudeEnvironment n r) (M : ℕ) :
    InitialAmplitudeEuclideanSpace n →L[ℝ] Lp ℝ 2 normalizedIntervalMeasure :=
  (PiLp.proj (𝕜 := ℝ)
    2 (fun _ : Option (Fin r) => Lp ℝ 2 normalizedIntervalMeasure) none).comp
    (directTaylorCompressionAmbientCLM e M)

/-- Cutting the direct-Taylor compression to its high spectral sector loses
at most its threshold in operator norm. -/
theorem opNorm_sourceInitialAmplitudeDirectTaylorL2HilbertEuclideanCompressionAmbient_sub_high_le
    {n r : ℕ} (e : NonAmplitudeEnvironment n r) (M : ℕ) {tau : ℝ} (htau : 0 < tau) :
    ‖directTaylorCompressionAmbientCLM e M -
      sourceInitialAmplitudeDirectTaylorHighApproximation e M tau‖ ≤ tau := by
  let C := directTaylorCompressionAmbientCLM e M
  let H := sourceInitialAmplitudeDirectTaylorHighApproximation e M tau
  change ‖C - H‖ ≤ tau
  apply ContinuousLinearMap.opNorm_le_bound _ htau.le
  intro x
  have hsum := DFunLike.congr_fun
    (sourceDirectTaylorThresholdProjections_sum_eq_id e M htau) x
  have hx :
      sourceDirectTaylorHighSingularProjection e M tau x +
          sourceDirectTaylorSmallSingularProjection e M tau x +
        sourceDirectTaylorNullSingularProjection e M x = x := by
    simpa only [add_apply, ContinuousLinearMap.id_apply] using hsum
  have hcompression :
      sourceInitialAmplitudeDirectTaylorL2HilbertEuclideanCompressionAmbient e M x =
        sourceInitialAmplitudeDirectTaylorL2HilbertEuclideanCompressionAmbient e M
            (sourceDirectTaylorHighSingularProjection e M tau x) +
          sourceInitialAmplitudeDirectTaylorL2HilbertEuclideanCompressionAmbient e M
            (sourceDirectTaylorSmallSingularProjection e M tau x) +
        sourceInitialAmplitudeDirectTaylorL2HilbertEuclideanCompressionAmbient e M
            (sourceDirectTaylorNullSingularProjection e M x) := by
    calc
      sourceInitialAmplitudeDirectTaylorL2HilbertEuclideanCompressionAmbient e M x =
          sourceInitialAmplitudeDirectTaylorL2HilbertEuclideanCompressionAmbient e M
            (sourceDirectTaylorHighSingularProjection e M tau x +
              sourceDirectTaylorSmallSingularProjection e M tau x +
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
  have hdiff :
      (C - H) x =
        sourceInitialAmplitudeDirectTaylorL2HilbertEuclideanCompressionAmbient e M
          (sourceDirectTaylorSmallSingularProjection e M tau x) := by
    change sourceInitialAmplitudeDirectTaylorL2HilbertEuclideanCompressionAmbient e M x -
        sourceInitialAmplitudeDirectTaylorL2HilbertEuclideanCompressionAmbient e M
          (sourceDirectTaylorHighSingularProjection e M tau x) = _
    rw [hcompression, hnull]
    abel
  rw [hdiff, sourceInitialAmplitudeDirectTaylorL2HilbertEuclideanCompressionAmbient_apply]
  exact
    norm_sourceInitialAmplitudeDirectTaylorL2HilbertEuclideanCompression_smallProjection_apply_le
      e M htau x

/-- Passing the uncut direct-Taylor compression to the output coordinate
preserves the high-cutoff threshold error. -/
theorem opNorm_sourceInitialAmplitudeOutputL2HilbertEuclideanDirectTaylorCompression_sub_high_le
    {n r : ℕ} (e : NonAmplitudeEnvironment n r) (M : ℕ) {tau : ℝ} (htau : 0 < tau) :
    ‖sourceInitialAmplitudeOutputL2HilbertEuclideanDirectTaylorCompression e M -
      sourceInitialAmplitudeOutputL2HilbertEuclideanDirectTaylorHighApproximation
        e M tau‖ ≤ tau := by
  let H := sourceInitialAmplitudeDirectTaylorHighApproximation e M tau
  let source := directTaylorCompressionAmbientCLM e M - H
  have hsource : ‖source‖ ≤ tau := by
    simpa only [source, H] using
    opNorm_sourceInitialAmplitudeDirectTaylorL2HilbertEuclideanCompressionAmbient_sub_high_le
      e M htau
  let COut := sourceInitialAmplitudeOutputL2HilbertEuclideanDirectTaylorCompression e M
  let HOut := sourceInitialAmplitudeOutputL2HilbertEuclideanDirectTaylorHighApproximation e M tau
  change ‖COut - HOut‖ ≤ tau
  apply ContinuousLinearMap.opNorm_le_bound _ htau.le
  intro x
  change ‖(PiLp.proj (𝕜 := ℝ)
      2 (fun _ : Option (Fin r) => Lp ℝ 2 normalizedIntervalMeasure) none)
      (sourceInitialAmplitudeDirectTaylorL2HilbertEuclideanCompressionAmbient e M x) -
      (PiLp.proj (𝕜 := ℝ)
        2 (fun _ : Option (Fin r) => Lp ℝ 2 normalizedIntervalMeasure) none)
        (sourceInitialAmplitudeDirectTaylorHighApproximation e M tau x)‖ ≤ tau * ‖x‖
  rw [← map_sub]
  change ‖(PiLp.proj (𝕜 := ℝ)
      2 (fun _ : Option (Fin r) => Lp ℝ 2 normalizedIntervalMeasure) none)
      (source x)‖ ≤ tau * ‖x‖
  have hcoordinate (y : InitialAmplitudeL2HilbertField r) :
      ‖(PiLp.proj (𝕜 := ℝ)
          2 (fun _ : Option (Fin r) => Lp ℝ 2 normalizedIntervalMeasure) none) y‖ ≤ ‖y‖ :=
    PiLp.norm_apply_le y none
  calc
    ‖(PiLp.proj (𝕜 := ℝ)
        2 (fun _ : Option (Fin r) => Lp ℝ 2 normalizedIntervalMeasure) none)
        (source x)‖ ≤ ‖source x‖ :=
      hcoordinate (source x)
    _ ≤ ‖source‖ * ‖x‖ := source.le_opNorm x
    _ ≤ tau * ‖x‖ := mul_le_mul_of_nonneg_right hsource (norm_nonneg _)

end

end MMNNTrain
