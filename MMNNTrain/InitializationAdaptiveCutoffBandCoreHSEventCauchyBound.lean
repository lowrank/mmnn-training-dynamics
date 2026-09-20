import MMNNTrain.InitializationActualCompressionHilbertSchmidtTail
import MMNNTrain.InitializationAdaptiveCutoffBandCoreHSEventSourceBound

/-!
The full-hidden Cauchy approximation event supplies the ambient source-error
input of the continuous cutoff-band Hilbert--Schmidt event.  The remaining
inputs are the explicitly named lower-cutoff, high-source, residual, and row
bounds; each belongs to the common-event probability ledger.
-/

namespace MMNNTrain

noncomputable section

/-- A full-hidden Cauchy certificate removes the ambient compression-error
premise from the cutoff-band Hilbert--Schmidt event. -/
theorem mem_initializationAdaptiveCutoffBandCoreHSEvent_of_cauchy_candidate_bounds
    {n r M : ℕ} {target : RealTrigPolynomial} {tau mu : ℝ} {hmu : 0 < mu}
    {shell : Set (InitializationCoordinate n r → ℝ)} {dimensionBound covarianceError : ℝ}
    (expansion : ℝ)
    (condition : InitializationPostFirstKickStrictReferenceCondition
      target (etaKick n r expansion) M tau mu hmu shell dimensionBound covarianceError)
    (hreference : condition.referenceFeatureMap =
      initializationPostFirstKickStrictReferenceCandidateFeatureMap target (etaKick n r expansion))
    (N : ℕ) (nodeBound energyBound biasBound meshError W : ℝ)
    (z : InitializationCoordinate n r → ℝ) (hN : 0 < N)
    (hz : z ∈ initializationComplexDiskLatticeFullHiddenOuterFeatureGoodEvent
      n r 7 N nodeBound energyBound biasBound meshError W)
    (tolerance : ℝ) (hn : n ≠ 0) (hW : 0 ≤ W)
    (hcertificate :
      InitializationComplexDiskLatticeFullHiddenOuterFeatureDirectTaylorExplicitTailDegreeCertificate
        n r N energyBound meshError W M tolerance)
    (sigma lowerRadius D H L : ℝ) (htau : 0 ≤ tau) (hcutoff : sigma ^ 2 ≤ tau ^ 2)
    (hlower : ‖(sourceShiftedLegendreHilbertOrthonormalCoordinateGramPositiveCutoffProjectionMatrix
      (M := M) (nonAmplitudeEnvironmentTuple n r z) (sigma ^ 2)).toEuclideanLin
        (initializationStandardizedOutputAmplitudeEuclideanVector n r z)‖ ≤ lowerRadius)
    (hD : ‖initialResidualOffsetL2 (nonAmplitudeEnvironmentTuple n r z)
      target.eval target.continuous_eval‖ ≤ D)
    (hH : ‖sourceInitialAmplitudeL2HilbertEuclideanContinuousLinearMap
      (nonAmplitudeEnvironmentTuple n r z)
      ((sourceActualCompressionStrictHighProjectionMatrix (M := M)
        (nonAmplitudeEnvironmentTuple n r z) tau).toEuclideanLin
          ((sourceShiftedLegendreHilbertOrthonormalCoordinateGramPositiveCutoffProjectionMatrix
            (M := M) (nonAmplitudeEnvironmentTuple n r z) (sigma ^ 2)).toEuclideanLin
              (initializationStandardizedOutputAmplitudeEuclideanVector n r z)))‖ ≤ H)
    (hL : 0 ≤ L)
    (hrow : ∀ k : Fin n,
      ∑ i, |(decodeInitialization
        (initializationPostFirstKickStrictFrozenHighSample
          (nonAmplitudeEnvironmentTuple n r z)
          ((sourceShiftedLegendreHilbertOrthonormalCoordinateGramPositiveCutoffProjectionMatrix
            (M := M) (nonAmplitudeEnvironmentTuple n r z) (sigma ^ 2)).toEuclideanLin
              (initializationStandardizedOutputAmplitudeEuclideanVector n r z)))).1.outerWeight k i| ≤ L) :
    (nonAmplitudeEnvironmentTuple n r z,
      (sourceShiftedLegendreHilbertOrthonormalCoordinateGramPositiveCutoffProjectionMatrix
        (M := M) (nonAmplitudeEnvironmentTuple n r z) (sigma ^ 2)).toEuclideanLin
          (initializationStandardizedOutputAmplitudeEuclideanVector n r z)) ∈
      initializationAdaptiveCutoffBandCoreHSEvent condition sigma
        (L * (Real.sqrt (r : ℝ) * |expansion| *
          (2 * ((tolerance * Real.sqrt (n : ℝ) + tau) * lowerRadius) *
            (D + 2 * H + (tolerance * Real.sqrt (n : ℝ) + tau) * lowerRadius)))) := by
  apply mem_initializationAdaptiveCutoffBandCoreHSEvent_of_candidate_source_bounds
    expansion condition hreference hn (nonAmplitudeEnvironmentTuple n r z)
    (initializationStandardizedOutputAmplitudeEuclideanVector n r z) sigma
    (tolerance * Real.sqrt (n : ℝ)) lowerRadius D H L htau hcutoff
  · exact
      initializationComplexDiskLatticeFullHiddenOuterFeatureGoodEvent_hs_sourceInitialAmplitude_sub_compression_le
        N nodeBound energyBound biasBound meshError W z hN hz M tolerance hn hW hcertificate
  · exact hlower
  · exact hD
  · exact hH
  · exact hL
  · exact hrow

end

end MMNNTrain
