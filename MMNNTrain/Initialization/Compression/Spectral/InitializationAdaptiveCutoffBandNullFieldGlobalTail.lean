import MMNNTrain.Initialization.Compression.Spectral.InitializationAdaptiveCutoffBandConditionalKernel
import MMNNTrain.Initialization.Compression.Spectral.InitializationAdaptiveCutoffBandCoreHSSquaredMeasurableGlobalTail

/-!
# Gaussian tail for the null term of the adaptive cutoff-band split

The core conditional Gaussian field is the middle-reference field already
identified with the null term in the literal three-way error decomposition.
-/

namespace MMNNTrain

open MeasureTheory Set
open scoped ENNReal

noncomputable section

/-- The two conditional constructions of the cutoff-band reference field are
the same field; the core version already has a squared-column tail theorem. -/
theorem initializationAdaptiveCutoffBandCoreField_eq_middleReferenceField
    {n r M : ℕ} {target : RealTrigPolynomial} {eta tau mu : ℝ} {hmu : 0 < mu}
    {shell : Set (InitializationCoordinate n r → ℝ)} {dimensionBound covarianceError : ℝ}
    (condition : InitializationPostFirstKickStrictReferenceCondition
      (n := n) (r := r) target eta M tau mu hmu shell dimensionBound covarianceError)
    (sigma : ℝ) (z : InitializationCoordinate n r → ℝ) :
    initializationAdaptiveCutoffBandCoreField condition sigma z =
      initializationAdaptiveCutoffBandMiddleReferenceField condition sigma z := by
  simp only [initializationAdaptiveCutoffBandCoreField,
    initializationAdaptiveCutoffBandMiddleReferenceField,
    initializationAdaptiveCutoffBandCoreMap,
    initializationAdaptiveCutoffBandMiddleReferenceMap,
    initializationAdaptiveCutoffBandCoreLowerComplement,
    sourceActualCompressionLowerCutoffComplementVector,
    sourceActualCompressionStrictProjectedAmplitudePair_eq_toEuclideanLin]

/-- The null field in the literal cutoff-band three-way split inherits the
finite squared-column conditional Gaussian tail. -/
theorem measure_initializationPostFirstKickHighSmallNullErrorField_cutoffBand_norm_ge_le
    {n r M : ℕ} {target : RealTrigPolynomial} {eta tau mu : ℝ} {hmu : 0 < mu}
    {shell : Set (InitializationCoordinate n r → ℝ)} {dimensionBound covarianceError : ℝ}
    (condition : InitializationPostFirstKickStrictReferenceCondition
      (n := n) (r := r) target eta M tau mu hmu shell dimensionBound covarianceError)
    (hreference : condition.referenceFeatureMap =
      initializationPostFirstKickStrictReferenceCandidateFeatureMap target eta)
    (hn : n ≠ 0) (sigma rho : ℝ) (hsigma : 0 ≤ sigma) (hsigma_tau : sigma ≤ tau)
    (hrho : 0 ≤ rho) {radius : ℝ} (hradius : 0 < radius) :
    (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
      {z | radius ≤ ‖initializationPostFirstKickHighSmallNullErrorField target eta
        (nonAmplitudeEnvironmentTuple n r z)
        ((sourceActualCompressionStrictHighProjectionMatrix (M := M)
          (nonAmplitudeEnvironmentTuple n r z) tau).toEuclideanLin
          (initializationStandardizedOutputAmplitudeEuclideanVector n r z))
        (sourceActualCompressionStrictCutoffBandVector (M := M)
          (nonAmplitudeEnvironmentTuple n r z) tau (sigma ^ 2)
          (initializationStandardizedOutputAmplitudeEuclideanVector n r z))
        (sourceActualCompressionLowerCutoffComplementVector (M := M)
          (nonAmplitudeEnvironmentTuple n r z) (sigma ^ 2)
          (initializationStandardizedOutputAmplitudeEuclideanVector n r z))‖} ≤
      (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).map
        (fun z : InitializationCoordinate n r → ℝ ↦
          (nonAmplitudeEnvironmentTuple n r z,
            (sourceShiftedLegendreHilbertOrthonormalCoordinateGramPositiveCutoffProjectionMatrix
              (M := M) (nonAmplitudeEnvironmentTuple n r z) (sigma ^ 2)).toEuclideanLin
              (initializationStandardizedOutputAmplitudeEuclideanVector n r z)))
        (initializationAdaptiveCutoffBandCoreHSSquaredEvent condition sigma rho)ᶜ +
        ENNReal.ofReal ((1 / 3 : ℝ) * rho ^ 2 / radius ^ 2) := by
  have htail := measure_initializationAdaptiveCutoffBandCoreField_norm_ge_le_of_hsSquared
    condition hn sigma rho hrho hradius
  simpa only [initializationAdaptiveCutoffBandCoreField_eq_middleReferenceField,
    initializationAdaptiveCutoffBandMiddleReferenceField_eq_highSmallNull
      condition hreference hsigma hsigma_tau,
    sourceActualCompressionStrictCutoffBandVector] using htail

#print axioms initializationAdaptiveCutoffBandCoreField_eq_middleReferenceField
#print axioms measure_initializationPostFirstKickHighSmallNullErrorField_cutoffBand_norm_ge_le

end

end MMNNTrain
