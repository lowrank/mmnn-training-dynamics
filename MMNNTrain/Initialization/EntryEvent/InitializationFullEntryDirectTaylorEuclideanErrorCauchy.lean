import MMNNTrain.Initialization.EntryEvent.InitializationFullEntryDirectTaylorCompressionCauchyBound
import MMNNTrain.Initialization.Compression.Taylor.InitializationDirectTaylorEuclideanGram

/-!
The literal direct-Taylor compression error, now as a continuous operator on
the Euclidean amplitude domain. The full-entry complex-Cauchy envelope gives
both its fixed-vector and operator-norm bounds; no new analytic rate is
introduced.
-/

namespace MMNNTrain

open MeasureTheory Set

noncomputable section

/-- The source field minus its ambient direct-Taylor compression on the
Euclidean amplitude domain. -/
noncomputable def sourceInitialAmplitudeDirectTaylorEuclideanError
    {n r : ℕ} (e : NonAmplitudeEnvironment n r) (M : ℕ) :
    InitialAmplitudeEuclideanSpace n →L[ℝ] InitialAmplitudeL2HilbertField r :=
  sourceInitialAmplitudeL2HilbertEuclideanContinuousLinearMap e -
    (sourceInitialAmplitudeDirectTaylorL2HilbertEuclideanCompressionAmbient e M).toContinuousLinearMap

/-- Pointwise expansion of the Euclidean direct-Taylor error. -/
theorem sourceInitialAmplitudeDirectTaylorEuclideanError_apply
    {n r : ℕ} (e : NonAmplitudeEnvironment n r) (M : ℕ)
    (ξ : InitialAmplitudeEuclideanSpace n) :
    sourceInitialAmplitudeDirectTaylorEuclideanError e M ξ =
      sourceInitialAmplitudeL2HilbertEuclideanContinuousLinearMap e ξ -
        sourceInitialAmplitudeDirectTaylorL2HilbertEuclideanCompressionAmbient e M ξ := rfl

/-- On full entry, the direct-Taylor error at each Euclidean amplitude vector
is bounded by its Euclidean energy times the existing complex-Cauchy
Hilbert--Schmidt envelope. -/
theorem fullEntryEvent_norm_sq_sourceInitialAmplitudeDirectTaylorEuclideanError_le_complex
    {n r : ℕ} (B A W H : ℝ) (hH : 0 ≤ H)
    (z : InitializationCoordinate n r → ℝ) (hz : z ∈ fullEntryEvent n r B A W H)
    (M : ℕ) (ξ : InitialAmplitudeEuclideanSpace n) (hM : 10 ≤ M) :
    ‖sourceInitialAmplitudeDirectTaylorEuclideanError
        (nonAmplitudeEnvironmentTuple n r z) M ξ‖ ^ 2 ≤
      ‖ξ‖ ^ 2 *
        entryComplexSourceInitialAmplitudeDirectTaylorRemainderH10EnvelopeHSNorm
          n r W H M ^ 2 := by
  rw [sourceInitialAmplitudeDirectTaylorEuclideanError_apply]
  have hraw :=
    fullEntryEvent_norm_sq_sourceInitialAmplitudeL2Hilbert_sub_directTaylorCompression_le_complex
      B A W H hH z hz M (EuclideanSpace.equiv (Fin n) ℝ ξ) hM
  rw [← sourceInitialAmplitudeL2HilbertEuclideanContinuousLinearMap_apply] at hraw
  rw [← sourceInitialAmplitudeDirectTaylorL2HilbertEuclideanCompression_apply] at hraw
  rw [← sourceInitialAmplitudeDirectTaylorL2HilbertEuclideanCompressionAmbient_apply] at hraw
  have hnorm :
      (∑ k, (EuclideanSpace.equiv (Fin n) ℝ ξ) k ^ 2) = ‖ξ‖ ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    rfl
  rw [hnorm] at hraw
  exact hraw

/-- On full entry, the Euclidean direct-Taylor error operator is bounded by
the same existing complex-Cauchy envelope. -/
theorem fullEntryEvent_opNorm_sourceInitialAmplitudeDirectTaylorEuclideanError_le_complex
    {n r : ℕ} (B A W H : ℝ) (hH : 0 ≤ H)
    (z : InitializationCoordinate n r → ℝ) (hz : z ∈ fullEntryEvent n r B A W H)
    (M : ℕ) (hM : 10 ≤ M) :
    ‖sourceInitialAmplitudeDirectTaylorEuclideanError
        (nonAmplitudeEnvironmentTuple n r z) M‖ ≤
      entryComplexSourceInitialAmplitudeDirectTaylorRemainderH10EnvelopeHSNorm
        n r W H M := by
  let E := entryComplexSourceInitialAmplitudeDirectTaylorRemainderH10EnvelopeHSNorm n r W H M
  have hE : 0 ≤ E := by
    dsimp only [E]
    unfold entryComplexSourceInitialAmplitudeDirectTaylorRemainderH10EnvelopeHSNorm
    exact Real.sqrt_nonneg _
  apply ContinuousLinearMap.opNorm_le_bound _ hE
  intro ξ
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hE (norm_nonneg _))).mp
  calc
    ‖sourceInitialAmplitudeDirectTaylorEuclideanError
        (nonAmplitudeEnvironmentTuple n r z) M ξ‖ ^ 2 ≤ ‖ξ‖ ^ 2 * E ^ 2 := by
      dsimp only [E]
      exact fullEntryEvent_norm_sq_sourceInitialAmplitudeDirectTaylorEuclideanError_le_complex
        B A W H hH z hz M ξ hM
    _ = (E * ‖ξ‖) ^ 2 := by ring

end

end MMNNTrain
