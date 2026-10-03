import MMNNTrain.Initialization.EntryEvent.InitializationFullEntryComplexTaylorH10ResidualExplicitBound
import MMNNTrain.Initialization.EntryEvent.InitializationFullEntryDirectTaylorEuclideanErrorCauchyFactor
import MMNNTrain.Initialization.EntryEvent.InitializationFullEntryDirectTaylorNullCauchyFactor

/-!
The explicit full-entry complex-Cauchy operator tail: the geometric factor
multiplies the now-proved polynomial residual envelope.
-/

namespace MMNNTrain

open MeasureTheory Set

noncomputable section

/-- The finite Cauchy Hilbert--Schmidt envelope has a fully explicit
geometric-times-polynomial upper bound. -/
theorem entryComplexSourceInitialAmplitudeDirectTaylorRemainderH10EnvelopeHSNorm_le_explicit
    (n r : ℕ) (W H : ℝ) (M : ℕ) (hn : n ≠ 0) (hM : 10 ≤ M) (hW : 0 ≤ W) :
    entryComplexSourceInitialAmplitudeDirectTaylorRemainderH10EnvelopeHSNorm n r W H M ≤
      ((2 : ℝ)⁻¹) ^ (M + 1) *
        (√(11 : ℝ) * entryComplexOuterFeatureRadiusTwoEnvelope n r W H *
          (M + 1 : ℝ) ^ 11 * √(1 + (r : ℝ) * W ^ 2)) := by
  rw [entryComplexSourceInitialAmplitudeDirectTaylorRemainderH10EnvelopeHSNorm_factor]
  exact mul_le_mul_of_nonneg_left
    (entryComplexSourceInitialAmplitudeDirectTaylorRemainderH10ResidualEnvelopeHSNorm_le_explicit
      n r W H M hn hM hW)
    (by positivity)

/-- On full entry, the Euclidean direct-Taylor error operator satisfies the
explicit geometric-times-polynomial Cauchy tail. -/
theorem fullEntryEvent_opNorm_sourceInitialAmplitudeDirectTaylorEuclideanError_le_explicit
    {n r : ℕ} (B A W H : ℝ) (hn : n ≠ 0) (hH : 0 ≤ H) (hW : 0 ≤ W)
    (z : InitializationCoordinate n r → ℝ) (hz : z ∈ fullEntryEvent n r B A W H)
    (M : ℕ) (hM : 10 ≤ M) :
    ‖sourceInitialAmplitudeDirectTaylorEuclideanError
        (nonAmplitudeEnvironmentTuple n r z) M‖ ≤
      ((2 : ℝ)⁻¹) ^ (M + 1) *
        (√(11 : ℝ) * entryComplexOuterFeatureRadiusTwoEnvelope n r W H *
          (M + 1 : ℝ) ^ 11 * √(1 + (r : ℝ) * W ^ 2)) := by
  exact (fullEntryEvent_opNorm_sourceInitialAmplitudeDirectTaylorEuclideanError_le_complex_factor
    B A W H hH z hz M hM).trans
    (mul_le_mul_of_nonneg_left
      (entryComplexSourceInitialAmplitudeDirectTaylorRemainderH10ResidualEnvelopeHSNorm_le_explicit
        n r W H M hn hM hW)
      (by positivity))

/-- The same explicit full-entry Cauchy tail controls the source operator on
the direct-Taylor null spectral sector. -/
theorem fullEntryEvent_opNorm_sourceInitialAmplitudeL2HilbertEuclideanContinuousLinearMap_comp_sourceDirectTaylorNullSingularProjection_le_explicit
    {n r : ℕ} (B A W H : ℝ) (hn : n ≠ 0) (hH : 0 ≤ H) (hW : 0 ≤ W)
    (z : InitializationCoordinate n r → ℝ) (hz : z ∈ fullEntryEvent n r B A W H)
    (M : ℕ) (hM : 10 ≤ M) :
    ‖(sourceInitialAmplitudeL2HilbertEuclideanContinuousLinearMap
        (nonAmplitudeEnvironmentTuple n r z)).comp
        (sourceDirectTaylorNullSingularProjection
          (nonAmplitudeEnvironmentTuple n r z) M)‖ ≤
      ((2 : ℝ)⁻¹) ^ (M + 1) *
        (√(11 : ℝ) * entryComplexOuterFeatureRadiusTwoEnvelope n r W H *
          (M + 1 : ℝ) ^ 11 * √(1 + (r : ℝ) * W ^ 2)) := by
  exact
    (fullEntryEvent_opNorm_sourceInitialAmplitudeL2HilbertEuclideanContinuousLinearMap_comp_sourceDirectTaylorNullSingularProjection_le_complex_factor
      B A W H hH z hz M hM).trans
    (mul_le_mul_of_nonneg_left
      (entryComplexSourceInitialAmplitudeDirectTaylorRemainderH10ResidualEnvelopeHSNorm_le_explicit
        n r W H M hn hM hW)
      (by positivity))

end

end MMNNTrain
