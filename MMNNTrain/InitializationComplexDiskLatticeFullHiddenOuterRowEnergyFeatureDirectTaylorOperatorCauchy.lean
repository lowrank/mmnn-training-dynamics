import MMNNTrain.InitializationComplexDiskLatticeFullHiddenOuterRowEnergyFeatureDirectTaylorCompressionCauchyBound
import MMNNTrain.InitializationFullEntryDirectTaylorNullCauchy

/-!
The full-hidden outer-row-energy feature Cauchy event controls the actual
direct-Taylor error as a Euclidean operator, and hence controls its null
spectral sector.  This is only a deterministic transfer of the existing
Hilbert--Schmidt envelope: it does not select a degree or assert a rate.
-/

namespace MMNNTrain

open MeasureTheory Set

noncomputable section

/-- On the full-hidden outer-row-energy feature event at radius seven, the
Euclidean direct-Taylor error at a fixed amplitude vector is bounded by its
energy times the row-energy Cauchy Hilbert--Schmidt envelope. -/
theorem initializationComplexDiskLatticeFullHiddenOuterRowEnergyFeatureGoodEvent_norm_sq_sourceInitialAmplitudeDirectTaylorEuclideanError_le_complex
    {n r : ℕ} (N : ℕ) (nodeBound energyBound biasBound ε σ : ℝ)
    (z : InitializationCoordinate n r → ℝ) (hN : 0 < N)
    (hz : z ∈ initializationComplexDiskLatticeFullHiddenOuterRowEnergyFeatureGoodEvent
      n r 7 N nodeBound energyBound biasBound ε σ)
    (M : ℕ) (ξ : InitialAmplitudeEuclideanSpace n) (hM : 10 ≤ M) :
    ‖sourceInitialAmplitudeDirectTaylorEuclideanError
        (nonAmplitudeEnvironmentTuple n r z) M ξ‖ ^ 2 ≤
      ‖ξ‖ ^ 2 *
        initializationComplexDiskLatticeFullHiddenOuterRowEnergyFeatureCauchySourceInitialAmplitudeDirectTaylorRemainderH10EnvelopeHSNorm
          n r N energyBound ε σ M ^ 2 := by
  rw [sourceInitialAmplitudeDirectTaylorEuclideanError_apply]
  have hraw :=
    initializationComplexDiskLatticeFullHiddenOuterRowEnergyFeatureGoodEvent_norm_sq_sourceInitialAmplitudeL2Hilbert_sub_directTaylorCompression_le_complex
      N nodeBound energyBound biasBound ε σ z hN hz M
      (EuclideanSpace.equiv (Fin n) ℝ ξ) hM
  rw [← sourceInitialAmplitudeL2HilbertEuclideanContinuousLinearMap_apply] at hraw
  rw [← sourceInitialAmplitudeDirectTaylorL2HilbertEuclideanCompression_apply] at hraw
  rw [← sourceInitialAmplitudeDirectTaylorL2HilbertEuclideanCompressionAmbient_apply] at hraw
  have hnorm :
      (∑ k, (EuclideanSpace.equiv (Fin n) ℝ ξ) k ^ 2) = ‖ξ‖ ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    rfl
  rw [hnorm] at hraw
  exact hraw

/-- On the full-hidden outer-row-energy feature event at radius seven, the
Euclidean direct-Taylor error operator is bounded by the row-energy Cauchy
Hilbert--Schmidt envelope. -/
theorem initializationComplexDiskLatticeFullHiddenOuterRowEnergyFeatureGoodEvent_opNorm_sourceInitialAmplitudeDirectTaylorEuclideanError_le_complex
    {n r : ℕ} (N : ℕ) (nodeBound energyBound biasBound ε σ : ℝ)
    (z : InitializationCoordinate n r → ℝ) (hN : 0 < N)
    (hz : z ∈ initializationComplexDiskLatticeFullHiddenOuterRowEnergyFeatureGoodEvent
      n r 7 N nodeBound energyBound biasBound ε σ)
    (M : ℕ) (hM : 10 ≤ M) :
    ‖sourceInitialAmplitudeDirectTaylorEuclideanError
        (nonAmplitudeEnvironmentTuple n r z) M‖ ≤
      initializationComplexDiskLatticeFullHiddenOuterRowEnergyFeatureCauchySourceInitialAmplitudeDirectTaylorRemainderH10EnvelopeHSNorm
        n r N energyBound ε σ M := by
  let E :=
    initializationComplexDiskLatticeFullHiddenOuterRowEnergyFeatureCauchySourceInitialAmplitudeDirectTaylorRemainderH10EnvelopeHSNorm
      n r N energyBound ε σ M
  have hE : 0 ≤ E := by
    dsimp only [E]
    unfold initializationComplexDiskLatticeFullHiddenOuterRowEnergyFeatureCauchySourceInitialAmplitudeDirectTaylorRemainderH10EnvelopeHSNorm
    exact Real.sqrt_nonneg _
  apply ContinuousLinearMap.opNorm_le_bound _ hE
  intro ξ
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hE (norm_nonneg _))).mp
  calc
    ‖sourceInitialAmplitudeDirectTaylorEuclideanError
        (nonAmplitudeEnvironmentTuple n r z) M ξ‖ ^ 2 ≤ ‖ξ‖ ^ 2 * E ^ 2 := by
      dsimp only [E]
      exact initializationComplexDiskLatticeFullHiddenOuterRowEnergyFeatureGoodEvent_norm_sq_sourceInitialAmplitudeDirectTaylorEuclideanError_le_complex
        N nodeBound energyBound biasBound ε σ z hN hz M ξ hM
    _ = (E * ‖ξ‖) ^ 2 := by ring

/-- On the full-hidden outer-row-energy feature event at radius seven, the
source operator restricted to the direct-Taylor null sector is bounded by the
same row-energy Cauchy Hilbert--Schmidt envelope. -/
theorem initializationComplexDiskLatticeFullHiddenOuterRowEnergyFeatureGoodEvent_opNorm_sourceInitialAmplitudeL2HilbertEuclideanContinuousLinearMap_comp_sourceDirectTaylorNullSingularProjection_le_complex
    {n r : ℕ} (N : ℕ) (nodeBound energyBound biasBound ε σ : ℝ)
    (z : InitializationCoordinate n r → ℝ) (hN : 0 < N)
    (hz : z ∈ initializationComplexDiskLatticeFullHiddenOuterRowEnergyFeatureGoodEvent
      n r 7 N nodeBound energyBound biasBound ε σ)
    (M : ℕ) (hM : 10 ≤ M) :
    ‖(sourceInitialAmplitudeL2HilbertEuclideanContinuousLinearMap
        (nonAmplitudeEnvironmentTuple n r z)).comp
        (sourceDirectTaylorNullSingularProjection
          (nonAmplitudeEnvironmentTuple n r z) M)‖ ≤
      initializationComplexDiskLatticeFullHiddenOuterRowEnergyFeatureCauchySourceInitialAmplitudeDirectTaylorRemainderH10EnvelopeHSNorm
        n r N energyBound ε σ M := by
  let e := nonAmplitudeEnvironmentTuple n r z
  let E :=
    initializationComplexDiskLatticeFullHiddenOuterRowEnergyFeatureCauchySourceInitialAmplitudeDirectTaylorRemainderH10EnvelopeHSNorm
      n r N energyBound ε σ M
  have hE : 0 ≤ E := by
    dsimp only [E]
    unfold initializationComplexDiskLatticeFullHiddenOuterRowEnergyFeatureCauchySourceInitialAmplitudeDirectTaylorRemainderH10EnvelopeHSNorm
    exact Real.sqrt_nonneg _
  rw [sourceInitialAmplitudeL2HilbertEuclideanContinuousLinearMap_comp_sourceDirectTaylorNullSingularProjection_eq_error]
  apply ContinuousLinearMap.opNorm_le_bound _ hE
  intro x
  calc
    ‖sourceInitialAmplitudeDirectTaylorEuclideanError e M
        (sourceDirectTaylorNullSingularProjection e M x)‖ ≤
      ‖sourceInitialAmplitudeDirectTaylorEuclideanError e M‖ *
        ‖sourceDirectTaylorNullSingularProjection e M x‖ :=
      (sourceInitialAmplitudeDirectTaylorEuclideanError e M).le_opNorm _
    _ ≤ E * ‖sourceDirectTaylorNullSingularProjection e M x‖ := by
      apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
      exact initializationComplexDiskLatticeFullHiddenOuterRowEnergyFeatureGoodEvent_opNorm_sourceInitialAmplitudeDirectTaylorEuclideanError_le_complex
        N nodeBound energyBound biasBound ε σ z hN hz M hM
    _ ≤ E * ‖x‖ := by
      apply mul_le_mul_of_nonneg_left _ hE
      rw [sourceDirectTaylorNullSingularProjection]
      exact (sourceDirectTaylorNullSingularSubspace e M).norm_starProjection_apply_le x

end

end MMNNTrain
