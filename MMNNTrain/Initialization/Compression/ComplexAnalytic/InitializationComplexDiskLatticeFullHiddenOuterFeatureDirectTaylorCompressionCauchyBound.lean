import MMNNTrain.Initialization.Compression.Taylor.InitializationSourceDirectTaylorH10HilbertSchmidtBound
import MMNNTrain.Initialization.Compression.Taylor.InitializationDirectTaylorNonAmplitudeInvariance
import MMNNTrain.Initialization.Compression.ComplexAnalytic.InitializationComplexDiskLatticeFullHiddenOuterFeatureCauchyH10Field

/-!
The full-hidden outer-feature Cauchy field controls the actual finite
direct-Taylor source-compression error.  This is a deterministic substitution
of the disk event's Hilbert--Schmidt envelope; it neither chooses a degree nor
asserts a probabilistic or dynamical rate.
-/

namespace MMNNTrain

open MeasureTheory Set

noncomputable section

/-- On the full-hidden outer-feature event at radius seven, the squared error
of the actual source direct-Taylor compression is bounded by input Euclidean
energy times the explicit complex-Cauchy Hilbert--Schmidt envelope. -/
theorem initializationComplexDiskLatticeFullHiddenOuterFeatureGoodEvent_norm_sq_sourceInitialAmplitudeL2Hilbert_sub_directTaylorCompression_le_complex
    {n r : ℕ} (N : ℕ) (nodeBound energyBound biasBound ε W : ℝ)
    (z : InitializationCoordinate n r → ℝ) (hN : 0 < N)
    (hz : z ∈ initializationComplexDiskLatticeFullHiddenOuterFeatureGoodEvent
      n r 7 N nodeBound energyBound biasBound ε W)
    (M : ℕ) (ξ : Fin n → ℝ) (hM : 10 ≤ M) :
    ‖sourceInitialAmplitudeL2HilbertContinuousLinearMap
        (nonAmplitudeEnvironmentTuple n r z) ξ -
      (sourceInitialAmplitudeDirectTaylorL2HilbertCompression
        (nonAmplitudeEnvironmentTuple n r z) M ξ :
        InitialAmplitudeL2HilbertField r)‖ ^ 2 ≤
      (∑ k, ξ k ^ 2) *
        initializationComplexDiskLatticeFullHiddenOuterFeatureCauchySourceInitialAmplitudeDirectTaylorRemainderH10EnvelopeHSNorm
          n r N energyBound ε W M ^ 2 := by
  have hcompression :=
    norm_sq_sourceInitialAmplitudeL2Hilbert_sub_directTaylorCompression_le_H10JetHSNorm
      (nonAmplitudeEnvironmentTuple n r z) M ξ hM
  rw [sourceInitialAmplitudeDirectTaylorRemainderH10JetHSNorm_eq_nonAmplitudeEnvironmentLift
    z M hM] at hcompression
  have hfield :=
    initializationComplexDiskLatticeFullHiddenOuterFeatureGoodEvent_sourceInitialAmplitudeDirectTaylorRemainderH10JetHSNorm_le_of_complex
      N nodeBound energyBound biasBound ε W z hN hz M hM
  have hsource_nonneg :
      0 ≤ sourceInitialAmplitudeDirectTaylorRemainderH10JetHSNorm
        (decodeInitialization z).1 (decodeInitialization z).2 M hM := by
    unfold sourceInitialAmplitudeDirectTaylorRemainderH10JetHSNorm
    exact Real.sqrt_nonneg _
  have henvelope_nonneg :
      0 ≤ initializationComplexDiskLatticeFullHiddenOuterFeatureCauchySourceInitialAmplitudeDirectTaylorRemainderH10EnvelopeHSNorm
        n r N energyBound ε W M := by
    unfold initializationComplexDiskLatticeFullHiddenOuterFeatureCauchySourceInitialAmplitudeDirectTaylorRemainderH10EnvelopeHSNorm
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
          initializationComplexDiskLatticeFullHiddenOuterFeatureCauchySourceInitialAmplitudeDirectTaylorRemainderH10EnvelopeHSNorm
            n r N energyBound ε W M ^ 2 :=
      mul_le_mul_of_nonneg_left
        ((sq_le_sq₀ hsource_nonneg henvelope_nonneg).mpr hfield)
        (Finset.sum_nonneg fun _ _ => sq_nonneg _)

end

end MMNNTrain
