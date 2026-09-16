import MMNNTrain.InitializationOuterFeatureMatrixFiberTargetBasisTestPopulationReferenceActualWitness
import MMNNTrain.InitializationSourceOutputCovariance

/-!
Identification of the literal bounded two-target Gram with the initialized
output-source covariance.  This is an exact finite-dimensional interface; it
does not prove a determinant lower tail or a high-sector lower form.
-/

namespace MMNNTrain

open MeasureTheory

noncomputable section

namespace RealTrigPolynomial

/-- A coordinate of the actual source-map adjoint is precisely the normalized
literal bounded row test coefficient. -/
theorem sourceOutput_adjoint_targetBasis_eq_rowTestCoefficient
    (target : RealTrigPolynomial) {n r : ℕ}
    (z : InitializationCoordinate n r → ℝ) (i : Fin 2) (k : Fin n) :
    ContinuousLinearMap.adjoint
      (sourceInitialAmplitudeOutputL2HilbertEuclideanContinuousLinearMap
        (nonAmplitudeEnvironmentTuple n r z))
      (target.centeredTargetL2Basis i) k =
      (Real.sqrt (n : ℝ))⁻¹ *
        outerFeatureMatrixFiberRowTestCoefficient
          (outerFeatureMatrixEnvironmentTuple n r z) k
          (initializationOuterFeatureMatrix n r z k)
          (target.centeredTargetL2BasisRepresentative i) := by
  rw [sourceInitialAmplitudeOutputL2HilbertEuclideanContinuousLinearMap_adjoint_apply]
  congr 1
  rw [L2.inner_def]
  unfold outerFeatureMatrixFiberRowTestCoefficient
  apply integral_congr_ae
  filter_upwards [outerFeatureL2_coeFn_ae
    (decodeInitialization (nonAmplitudeEnvironmentLift n r
      (nonAmplitudeEnvironmentTuple n r z))).1
    (decodeInitialization (nonAmplitudeEnvironmentLift n r
      (nonAmplitudeEnvironmentTuple n r z))).2 k,
    target.centeredTargetL2Basis_coeFn_ae_eq_representative i] with x hfeature htest
  rw [hfeature, htest, Real.inner_apply]
  calc
    outerFeature (decodeInitialization (nonAmplitudeEnvironmentLift n r
        (nonAmplitudeEnvironmentTuple n r z))).1
        (decodeInitialization (nonAmplitudeEnvironmentLift n r
          (nonAmplitudeEnvironmentTuple n r z))).2 k x *
        target.centeredTargetL2BasisRepresentative i x =
        outerFeature (decodeInitialization z).1 (decodeInitialization z).2 k x *
          target.centeredTargetL2BasisRepresentative i x := by
      congr 1
      rw [← initialOuterFeatureFromEnvironment_nonAmplitudeEnvironmentTuple
        (nonAmplitudeEnvironmentLift n r (nonAmplitudeEnvironmentTuple n r z)) k x,
        nonAmplitudeEnvironmentTuple_nonAmplitudeEnvironmentLift,
        initialOuterFeatureFromEnvironment_nonAmplitudeEnvironmentTuple]
    _ = Real.sin ((initializationOuterFeatureMatrix n r z k).1 +
        outerFeatureMatrixRowPhaseOffset (outerFeatureMatrixEnvironmentTuple n r z) k
          (initializationOuterFeatureMatrix n r z k).2 x) *
        target.centeredTargetL2BasisRepresentative i x := by
      rfl

/-- Each literal bounded target-Gram entry is the corresponding bilinear
form of the initialized output-source covariance. -/
theorem actualTargetGram_apply_eq_sourceOutputCovariance
    (target : RealTrigPolynomial) {n r : ℕ}
    (z : InitializationCoordinate n r → ℝ) (i j : Fin 2) :
    target.initializationOuterFeatureMatrixFiberTargetBasisTestActualGramMatrix n r z i j =
      inner ℝ
        (sourceInitialAmplitudeOutputL2HilbertEuclideanCovariance
          (nonAmplitudeEnvironmentTuple n r z) (target.centeredTargetL2Basis i))
        (target.centeredTargetL2Basis j) := by
  rw [sourceInitialAmplitudeOutputL2HilbertEuclideanCovariance,
    ContinuousLinearMap.comp_apply]
  rw [← ContinuousLinearMap.adjoint_inner_right]
  rw [
    PiLp.inner_apply]
  unfold initializationOuterFeatureMatrixFiberTargetBasisTestActualGramMatrix
    outerFeatureMatrixFiberTargetBasisTestGramRowSumMatrix
    outerFeatureMatrixFiberTargetBasisTestGramEntryRowSum
    outerFeatureMatrixFiberTargetBasisTestGramEntrySummand
  simp_rw [sourceOutput_adjoint_targetBasis_eq_rowTestCoefficient]
  simp only [Real.inner_apply]

end RealTrigPolynomial

end

end MMNNTrain
