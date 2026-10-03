import MMNNTrain.Initialization.Covariance.InitializationOuterFeatureMatrixFiberDirectTaylorCorrelationEnvelope
import MMNNTrain.Initialization.Covariance.InitializationOuterFeatureMatrixFiberRowSourceCoefficientBounded

/-!
The exact row-local bridge from direct Taylor correlations to bounded source
test coordinates.  It is deterministic and pointwise in the common
environment and outer row; no mean, covariance, or tail is asserted here.
-/

namespace MMNNTrain

open MeasureTheory

noncomputable section

namespace RealTrigPolynomial

/-- The actual `L²` target correlation of one fiber row is the integral
against its selected bounded target representative. -/
theorem inner_outerFeatureMatrixFiberActualTargetBasis_eq_rowTestCoefficient
    {n r : ℕ}
    (e : (Finset.univ \ initializationOuterFeatureCoordinates n r :
      Finset (InitializationCoordinate n r)) → ℝ)
    (target : RealTrigPolynomial) (i : Fin 2) (k : Fin n)
    (p : ℝ × (Fin r → ℝ)) :
    inner ℝ
        ((outerFeature_memLpTwo
          (decodeInitialization (nonAmplitudeEnvironmentLift n r
            (nonAmplitudeEnvironmentTuple n r
              (outerFeatureMatrixReassembly n r e
                (outerFeatureMatrixConstantRows p))))).1
          (decodeInitialization (nonAmplitudeEnvironmentLift n r
            (nonAmplitudeEnvironmentTuple n r
              (outerFeatureMatrixReassembly n r e
                (outerFeatureMatrixConstantRows p))))).2 k).toLp
          (outerFeature
            (decodeInitialization (nonAmplitudeEnvironmentLift n r
              (nonAmplitudeEnvironmentTuple n r
                (outerFeatureMatrixReassembly n r e
                  (outerFeatureMatrixConstantRows p))))).1
            (decodeInitialization (nonAmplitudeEnvironmentLift n r
              (nonAmplitudeEnvironmentTuple n r
                (outerFeatureMatrixReassembly n r e
                  (outerFeatureMatrixConstantRows p))))).2 k))
        (target.centeredTargetL2Basis i) =
      outerFeatureMatrixFiberRowTestCoefficient e k p
        (target.centeredTargetL2BasisRepresentative i) := by
  unfold outerFeatureMatrixFiberRowTestCoefficient
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [
    (outerFeature_memLpTwo
      (decodeInitialization (nonAmplitudeEnvironmentLift n r
        (nonAmplitudeEnvironmentTuple n r
          (outerFeatureMatrixReassembly n r e
            (outerFeatureMatrixConstantRows p))))).1
      (decodeInitialization (nonAmplitudeEnvironmentLift n r
        (nonAmplitudeEnvironmentTuple n r
          (outerFeatureMatrixReassembly n r e
            (outerFeatureMatrixConstantRows p))))).2 k).coeFn_toLp,
    target.centeredTargetL2Basis_coeFn_ae_eq_representative i] with x hfeature htarget
  rw [hfeature, htarget, Real.inner_apply,
    ← initialOuterFeatureFromEnvironment_nonAmplitudeEnvironmentTuple
      (nonAmplitudeEnvironmentLift n r
        (nonAmplitudeEnvironmentTuple n r
          (outerFeatureMatrixReassembly n r e
            (outerFeatureMatrixConstantRows p)))) k x,
    nonAmplitudeEnvironmentTuple_nonAmplitudeEnvironmentLift,
    initialOuterFeatureFromEnvironment_nonAmplitudeEnvironmentTuple,
    outerFeature_outerFeatureMatrixReassembly]
  simp only [outerFeatureMatrixConstantRows]

/-- A direct-Taylor fiber correlation is within its factorial `L²` error of
the corresponding bounded source-test coordinate. -/
theorem abs_outerFeatureMatrixFiberDirectTaylorCorrelation_sub_rowTestCoefficient_le
    {n r : ℕ}
    (e : (Finset.univ \ initializationOuterFeatureCoordinates n r :
      Finset (InitializationCoordinate n r)) → ℝ)
    (target : RealTrigPolynomial) (M : ℕ) (i : Fin 2) (k : Fin n)
    (p : ℝ × (Fin r → ℝ)) :
    |target.outerFeatureMatrixFiberDirectTaylorCorrelation e M i k p -
        outerFeatureMatrixFiberRowTestCoefficient e k p
          (target.centeredTargetL2BasisRepresentative i)| ≤
      (outerFeatureDerivativeEnvelope
        (decodeInitialization (nonAmplitudeEnvironmentLift n r
          (nonAmplitudeEnvironmentTuple n r
            (outerFeatureMatrixReassembly n r e
              (outerFeatureMatrixConstantRows p))))).1
        (decodeInitialization (nonAmplitudeEnvironmentLift n r
          (nonAmplitudeEnvironmentTuple n r
            (outerFeatureMatrixReassembly n r e
              (outerFeatureMatrixConstantRows p))))).2 k (M + 1) / M.factorial) *
        ‖target.centeredTargetL2Basis i‖ := by
  have hcomparison := abs_sourceTaylorCorrelation_outerFeature_sub_inner_le
    (decodeInitialization (nonAmplitudeEnvironmentLift n r
      (nonAmplitudeEnvironmentTuple n r
        (outerFeatureMatrixReassembly n r e
          (outerFeatureMatrixConstantRows p))))).1
    (decodeInitialization (nonAmplitudeEnvironmentLift n r
      (nonAmplitudeEnvironmentTuple n r
        (outerFeatureMatrixReassembly n r e
          (outerFeatureMatrixConstantRows p))))).2 k M
    (target.centeredTargetL2Basis i)
  rw [inner_outerFeatureMatrixFiberActualTargetBasis_eq_rowTestCoefficient] at hcomparison
  simpa only [outerFeatureMatrixFiberDirectTaylorCorrelation] using hcomparison

end RealTrigPolynomial

end

end MMNNTrain
