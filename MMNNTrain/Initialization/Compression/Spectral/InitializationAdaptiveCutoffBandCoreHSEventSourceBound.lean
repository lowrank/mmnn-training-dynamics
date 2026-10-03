import MMNNTrain.Initialization.Compression.Spectral.InitializationActualCompressionCutoffBandSourceBound
import MMNNTrain.Initialization.Compression.Spectral.InitializationAdaptiveCutoffBandCoreHSEventBound

/-!
The source reduction for the cutoff-band Hilbert--Schmidt good event.

The small-sector source hypothesis in the candidate comparison is discharged
from the ambient finite-rank error and the radius of the exposed lower cutoff.
-/

namespace MMNNTrain

noncomputable section

/-- A finite-rank source approximation and a lower-cutoff radius supply the
small-sector source bound required for the cutoff-band Hilbert--Schmidt event.
The only remaining candidate inputs are the residual, strict-high, and row
envelope bounds. -/
theorem mem_initializationAdaptiveCutoffBandCoreHSEvent_of_candidate_source_bounds
    {n r M : ℕ} {target : RealTrigPolynomial} {tau mu : ℝ} {hmu : 0 < mu}
    {shell : Set (InitializationCoordinate n r → ℝ)} {dimensionBound covarianceError : ℝ}
    (expansion : ℝ)
    (condition : InitializationPostFirstKickStrictReferenceCondition
      target (etaKick n r expansion) M tau mu hmu shell dimensionBound covarianceError)
    (hreference : condition.referenceFeatureMap =
      initializationPostFirstKickStrictReferenceCandidateFeatureMap target (etaKick n r expansion))
    (hn : n ≠ 0) (e : NonAmplitudeEnvironment n r) (xi : InitialAmplitudeEuclideanSpace n)
    (sigma compressionError lowerRadius D H L : ℝ)
    (htau : 0 ≤ tau) (hcutoff : sigma ^ 2 ≤ tau ^ 2)
    (hTail : euclideanBasisHilbertSchmidtNorm
      (sourceInitialAmplitudeL2HilbertEuclideanContinuousLinearMap e -
        sourceShiftedLegendreL2HilbertEuclideanCompressionAmbient e M) ≤ compressionError)
    (hlower : ‖(sourceShiftedLegendreHilbertOrthonormalCoordinateGramPositiveCutoffProjectionMatrix
      (M := M) e (sigma ^ 2)).toEuclideanLin xi‖ ≤ lowerRadius)
    (hD : ‖initialResidualOffsetL2 e target.eval target.continuous_eval‖ ≤ D)
    (hH : ‖sourceInitialAmplitudeL2HilbertEuclideanContinuousLinearMap e
      ((sourceActualCompressionStrictHighProjectionMatrix
        (M := M) e tau).toEuclideanLin
          ((sourceShiftedLegendreHilbertOrthonormalCoordinateGramPositiveCutoffProjectionMatrix
            (M := M) e (sigma ^ 2)).toEuclideanLin xi))‖ ≤ H)
    (hL : 0 ≤ L)
    (hrow : ∀ k : Fin n,
      ∑ i, |(decodeInitialization
        (initializationPostFirstKickStrictFrozenHighSample e
          ((sourceShiftedLegendreHilbertOrthonormalCoordinateGramPositiveCutoffProjectionMatrix
            (M := M) e (sigma ^ 2)).toEuclideanLin xi))).1.outerWeight k i| ≤ L) :
    (e, (sourceShiftedLegendreHilbertOrthonormalCoordinateGramPositiveCutoffProjectionMatrix
      (M := M) e (sigma ^ 2)).toEuclideanLin xi) ∈
      initializationAdaptiveCutoffBandCoreHSEvent condition sigma
        (L * (Real.sqrt (r : ℝ) * |expansion| *
          (2 * ((compressionError + tau) * lowerRadius) *
            (D + 2 * H + (compressionError + tau) * lowerRadius)))) := by
  let lower : InitialAmplitudeEuclideanSpace n :=
    (sourceShiftedLegendreHilbertOrthonormalCoordinateGramPositiveCutoffProjectionMatrix
      (M := M) e (sigma ^ 2)).toEuclideanLin xi
  have hcompressionError : 0 ≤ compressionError :=
    (norm_nonneg _).trans hTail
  have hsmall : ‖sourceInitialAmplitudeL2HilbertEuclideanContinuousLinearMap e
      (lower - (sourceActualCompressionStrictHighProjectionMatrix
        (M := M) e tau).toEuclideanLin lower)‖ ≤
      (compressionError + tau) * lowerRadius := by
    have hband := norm_sourceInitialAmplitude_cutoffBand_le_add_tau_mul_lowerCutoff
      (M := M) e (a := sigma ^ 2) htau hcutoff hTail xi
    have hnest := sourceActualCompressionStrictHighProjection_apply_lowerCutoffProjection_eq
      (M := M) e hcutoff xi
    change ‖sourceInitialAmplitudeL2HilbertEuclideanContinuousLinearMap e
      (lower - (sourceActualCompressionStrictHighProjectionMatrix
        (M := M) e tau).toEuclideanLin lower)‖ ≤
      (compressionError + tau) * lowerRadius
    calc
      ‖sourceInitialAmplitudeL2HilbertEuclideanContinuousLinearMap e
          (lower - (sourceActualCompressionStrictHighProjectionMatrix
            (M := M) e tau).toEuclideanLin lower)‖ ≤
          (compressionError + tau) * ‖lower‖ := by
            simpa only [lower, hnest] using hband
      _ ≤ (compressionError + tau) * lowerRadius :=
        mul_le_mul_of_nonneg_left hlower (add_nonneg hcompressionError htau)
  exact mem_initializationAdaptiveCutoffBandCoreHSEvent_of_candidate_bounds
    expansion condition hreference hn e lower sigma D H
    ((compressionError + tau) * lowerRadius) L hD (by simpa only [lower] using hH) hsmall hL
    (by simpa only [lower] using hrow)

end

end MMNNTrain
