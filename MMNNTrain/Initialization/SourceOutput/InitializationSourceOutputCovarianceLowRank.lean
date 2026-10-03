import MMNNTrain.Initialization.SourceOutput.InitializationSourceOutputCovariance
import MMNNTrain.Initialization.Compression.Taylor.InitializationDirectTaylorHighApproximationRank

/-!
The output-coordinate version of the direct-Taylor high-sector source
approximation.  This is deterministic finite-rank bookkeeping: it transfers
the source-map approximation to the output `L²` coordinate, without asserting
a covariance lower bound, an empirical estimate, or a dynamics claim.
-/

namespace MMNNTrain

open MeasureTheory

noncomputable section

/-- The output coordinate of the high-sector direct-Taylor source
approximation. -/
noncomputable def sourceInitialAmplitudeOutputL2HilbertEuclideanDirectTaylorHighApproximation
    {n r : ℕ} (e : NonAmplitudeEnvironment n r) (M : ℕ) (τ : ℝ) :
    InitialAmplitudeEuclideanSpace n →L[ℝ] Lp ℝ 2 normalizedIntervalMeasure :=
  (PiLp.proj 2 (fun _ : Option (Fin r) => Lp ℝ 2 normalizedIntervalMeasure) none).comp
    (sourceInitialAmplitudeDirectTaylorHighApproximation e M τ)

/-- Passing to the output coordinate cannot enlarge a source-map residual. -/
theorem norm_sourceInitialAmplitudeOutputL2HilbertEuclidean_sub_directTaylorHighApproximation_apply_le
    {n r : ℕ} (e : NonAmplitudeEnvironment n r) (M : ℕ) (τ ε : ℝ)
    (hε : ‖sourceInitialAmplitudeL2HilbertEuclideanContinuousLinearMap e -
      sourceInitialAmplitudeDirectTaylorHighApproximation e M τ‖ ≤ ε)
    (x : InitialAmplitudeEuclideanSpace n) :
    ‖sourceInitialAmplitudeOutputL2HilbertEuclideanContinuousLinearMap e x -
        sourceInitialAmplitudeOutputL2HilbertEuclideanDirectTaylorHighApproximation e M τ x‖ ≤
      ε * ‖x‖ := by
  change ‖(PiLp.proj (𝕜 := ℝ) 2
      (fun _ : Option (Fin r) => Lp ℝ 2 normalizedIntervalMeasure) none)
      (sourceInitialAmplitudeL2HilbertEuclideanContinuousLinearMap e x) -
      (PiLp.proj (𝕜 := ℝ) 2
        (fun _ : Option (Fin r) => Lp ℝ 2 normalizedIntervalMeasure) none)
      (sourceInitialAmplitudeDirectTaylorHighApproximation e M τ x)‖ ≤ ε * ‖x‖
  rw [← map_sub]
  have hcoordinate (y : InitialAmplitudeL2HilbertField r) :
      ‖(PiLp.proj (𝕜 := ℝ) 2
          (fun _ : Option (Fin r) => Lp ℝ 2 normalizedIntervalMeasure) none) y‖ ≤ ‖y‖ :=
    PiLp.norm_apply_le y none
  calc
    ‖(PiLp.proj (𝕜 := ℝ) 2
        (fun _ : Option (Fin r) => Lp ℝ 2 normalizedIntervalMeasure) none)
        ((sourceInitialAmplitudeL2HilbertEuclideanContinuousLinearMap e -
          sourceInitialAmplitudeDirectTaylorHighApproximation e M τ) x)‖ ≤
        ‖(sourceInitialAmplitudeL2HilbertEuclideanContinuousLinearMap e -
          sourceInitialAmplitudeDirectTaylorHighApproximation e M τ) x‖ :=
      hcoordinate _
    _ ≤ ‖sourceInitialAmplitudeL2HilbertEuclideanContinuousLinearMap e -
        sourceInitialAmplitudeDirectTaylorHighApproximation e M τ‖ * ‖x‖ :=
      (sourceInitialAmplitudeL2HilbertEuclideanContinuousLinearMap e -
        sourceInitialAmplitudeDirectTaylorHighApproximation e M τ).le_opNorm x
    _ ≤ ε * ‖x‖ := mul_le_mul_of_nonneg_right hε (norm_nonneg _)

/-- Passing to the output coordinate preserves the high-sector source-map
operator-norm approximation bound. -/
theorem opNorm_sourceInitialAmplitudeOutputL2HilbertEuclidean_sub_directTaylorHighApproximation_le
    {n r : ℕ} (e : NonAmplitudeEnvironment n r) (M : ℕ) (τ ε : ℝ)
    (hε : ‖sourceInitialAmplitudeL2HilbertEuclideanContinuousLinearMap e -
      sourceInitialAmplitudeDirectTaylorHighApproximation e M τ‖ ≤ ε) :
    ‖sourceInitialAmplitudeOutputL2HilbertEuclideanContinuousLinearMap e -
        sourceInitialAmplitudeOutputL2HilbertEuclideanDirectTaylorHighApproximation e M τ‖ ≤ ε := by
  have hε_nonneg : 0 ≤ ε := (norm_nonneg _).trans hε
  apply ContinuousLinearMap.opNorm_le_bound _ hε_nonneg
  intro x
  rw [sub_apply]
  exact
    norm_sourceInitialAmplitudeOutputL2HilbertEuclidean_sub_directTaylorHighApproximation_apply_le
      e M τ ε hε x

/-- The output-coordinate high-sector approximation has the same polynomial
rank budget as the full high-sector approximation. -/
theorem finrank_range_sourceInitialAmplitudeOutputL2HilbertEuclideanDirectTaylorHighApproximation_le
    {n r : ℕ} (e : NonAmplitudeEnvironment n r) (M : ℕ) {τ : ℝ} (hτ : 0 < τ) :
    Module.finrank ℝ
        (sourceInitialAmplitudeOutputL2HilbertEuclideanDirectTaylorHighApproximation e M τ).range ≤
      (r + 1) * (M + 1) := by
  rw [sourceInitialAmplitudeOutputL2HilbertEuclideanDirectTaylorHighApproximation,
    ContinuousLinearMap.toLinearMap_comp, LinearMap.range_comp]
  exact (Submodule.finrank_map_le _ _).trans
    (finrank_range_sourceInitialAmplitudeDirectTaylorHighApproximation_le e M hτ)

/-- A direct-Taylor residual and positive threshold give the corresponding
output-coordinate residual bound. -/
theorem opNorm_sourceInitialAmplitudeOutputL2HilbertEuclidean_sub_directTaylorHighApproximation_le_of_error
    {n r : ℕ} (e : NonAmplitudeEnvironment n r) (M : ℕ) {δ τ : ℝ}
    (hδ : ‖sourceInitialAmplitudeDirectTaylorEuclideanError e M‖ ≤ δ)
    (hτ : 0 < τ) :
    ‖sourceInitialAmplitudeOutputL2HilbertEuclideanContinuousLinearMap e -
        sourceInitialAmplitudeOutputL2HilbertEuclideanDirectTaylorHighApproximation e M τ‖ ≤
      δ + τ := by
  apply opNorm_sourceInitialAmplitudeOutputL2HilbertEuclidean_sub_directTaylorHighApproximation_le
  exact opNorm_sourceInitialAmplitudeL2HilbertEuclidean_sub_directTaylorHighApproximation_le
    e M hδ hτ

end

end MMNNTrain
