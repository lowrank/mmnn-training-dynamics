import MMNNTrain.Initialization.Compression.Taylor.InitializationSourceDirectTaylorH10HilbertSchmidtBound
import MMNNTrain.Initialization.Compression.Taylor.InitializationDirectTaylorNonAmplitudeInvariance
import MMNNTrain.Initialization.EntryEvent.InitializationFullEntryComplexTaylorH10Field

/-!
The full-entry Cauchy field now controls the actual finite direct-Taylor
source-compression error.  This is a finite deterministic substitution; it
does not choose a degree or assert an asymptotic rate.
-/

namespace MMNNTrain

open MeasureTheory Set

noncomputable section

/-- On the literal full-entry event, the squared error of the actual source
direct-Taylor compression is bounded by input Euclidean energy times the
explicit complex-Cauchy Hilbert--Schmidt envelope. -/
theorem fullEntryEvent_norm_sq_sourceInitialAmplitudeL2Hilbert_sub_directTaylorCompression_le_complex
    {n r : ℕ} (B A W H : ℝ) (hH : 0 ≤ H)
    (z : InitializationCoordinate n r → ℝ) (hz : z ∈ fullEntryEvent n r B A W H)
    (M : ℕ) (ξ : Fin n → ℝ) (hM : 10 ≤ M) :
    ‖sourceInitialAmplitudeL2HilbertContinuousLinearMap
        (nonAmplitudeEnvironmentTuple n r z) ξ -
      (sourceInitialAmplitudeDirectTaylorL2HilbertCompression
        (nonAmplitudeEnvironmentTuple n r z) M ξ :
        InitialAmplitudeL2HilbertField r)‖ ^ 2 ≤
      (∑ k, ξ k ^ 2) *
        entryComplexSourceInitialAmplitudeDirectTaylorRemainderH10EnvelopeHSNorm
          n r W H M ^ 2 := by
  have hcompression :=
    norm_sq_sourceInitialAmplitudeL2Hilbert_sub_directTaylorCompression_le_H10JetHSNorm
      (nonAmplitudeEnvironmentTuple n r z) M ξ hM
  rw [sourceInitialAmplitudeDirectTaylorRemainderH10JetHSNorm_eq_nonAmplitudeEnvironmentLift
    z M hM] at hcompression
  have hfield :=
    fullEntryEvent_sourceInitialAmplitudeDirectTaylorRemainderH10JetHSNorm_le_of_complex
      B A W H hH z hz M hM
  have hsource_nonneg :
      0 ≤ sourceInitialAmplitudeDirectTaylorRemainderH10JetHSNorm
        (decodeInitialization z).1 (decodeInitialization z).2 M hM := by
    unfold sourceInitialAmplitudeDirectTaylorRemainderH10JetHSNorm
    exact Real.sqrt_nonneg _
  have henvelope_nonneg :
      0 ≤ entryComplexSourceInitialAmplitudeDirectTaylorRemainderH10EnvelopeHSNorm
        n r W H M := by
    unfold entryComplexSourceInitialAmplitudeDirectTaylorRemainderH10EnvelopeHSNorm
    exact Real.sqrt_nonneg _
  calc
    ‖sourceInitialAmplitudeL2HilbertContinuousLinearMap
        (nonAmplitudeEnvironmentTuple n r z) ξ -
      (sourceInitialAmplitudeDirectTaylorL2HilbertCompression
        (nonAmplitudeEnvironmentTuple n r z) M ξ :
        InitialAmplitudeL2HilbertField r)‖ ^ 2 ≤
        (∑ k, ξ k ^ 2) *
          sourceInitialAmplitudeDirectTaylorRemainderH10JetHSNorm
            (decodeInitialization z).1 (decodeInitialization z).2 M hM ^ 2 :=
      hcompression
    _ ≤ (∑ k, ξ k ^ 2) *
          entryComplexSourceInitialAmplitudeDirectTaylorRemainderH10EnvelopeHSNorm
            n r W H M ^ 2 :=
      mul_le_mul_of_nonneg_left
        ((sq_le_sq₀ hsource_nonneg henvelope_nonneg).mpr hfield)
        (Finset.sum_nonneg fun _ _ => sq_nonneg _)

end

end MMNNTrain
