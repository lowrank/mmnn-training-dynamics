import MMNNTrain.Initialization.Conditioning.Amplitudes.InitializationAmplitudeEuclideanDomain
import MMNNTrain.Initialization.SourceOutput.InitializationSourceOutputCovariance
import MMNNTrain.Initialization.Reference.InitializationTargetProjectionResidual

/-!
The target-projection residual from the entry theorem is controlled by the
physical initialized output-amplitude field.  This file identifies that field
exactly with the output coordinate of the existing Euclidean Gaussian source
map.  It is normalization bookkeeping only: no probability estimate for the
resulting source event is claimed here.
-/

namespace MMNNTrain

open MeasureTheory

noncomputable section

/-- The output coordinate of the Euclidean source map recovers the physical
output-amplitude field after standardizing a physical amplitude vector. -/
theorem sourceInitialAmplitudeOutputL2HilbertEuclideanContinuousLinearMap_standardized_apply
    {n r : ℕ} (hn : n ≠ 0) (e : NonAmplitudeEnvironment n r)
    (a : Fin n → ℝ) :
    sourceInitialAmplitudeOutputL2HilbertEuclideanContinuousLinearMap e
      ((EuclideanSpace.equiv (Fin n) ℝ).symm (Real.sqrt (n : ℝ) • a)) =
      initialOutputAmplitudeL2LinearMap e a := by
  change sourceInitialAmplitudeL2HilbertEuclideanContinuousLinearMap e
      ((EuclideanSpace.equiv (Fin n) ℝ).symm (Real.sqrt (n : ℝ) • a)) none = _
  rw [sourceInitialAmplitudeL2HilbertEuclideanContinuousLinearMap_standardized_apply hn e]
  exact initialAmplitudeL2HilbertLinearMap_apply_none e a

/-- The Euclidean standardized initialized amplitude is the source coordinate
obtained by applying `sqrt n` to the physical initialized amplitudes. -/
theorem initializationStandardizedOutputAmplitudeEuclideanVector_eq_sqrt_smul
    (n r : ℕ) (z : InitializationCoordinate n r → ℝ) :
    initializationStandardizedOutputAmplitudeEuclideanVector n r z =
      (EuclideanSpace.equiv (Fin n) ℝ).symm
        (Real.sqrt (n : ℝ) • initializationOutputAmplitudeVector n r z) := by
  rfl

/-- At an initialized sample, the standardized Euclidean source output is
literally the environment-first physical output-amplitude field. -/
theorem sourceInitialAmplitudeOutputL2HilbertEuclideanContinuousLinearMap_initialized_apply
    {n r : ℕ} (hn : n ≠ 0) (z : InitializationCoordinate n r → ℝ) :
    sourceInitialAmplitudeOutputL2HilbertEuclideanContinuousLinearMap
      (nonAmplitudeEnvironmentTuple n r z)
      (initializationStandardizedOutputAmplitudeEuclideanVector n r z) =
      initialOutputAmplitudeL2LinearMap (nonAmplitudeEnvironmentTuple n r z)
        (initializationOutputAmplitudeVector n r z) := by
  rw [initializationStandardizedOutputAmplitudeEuclideanVector_eq_sqrt_smul]
  exact sourceInitialAmplitudeOutputL2HilbertEuclideanContinuousLinearMap_standardized_apply
    hn (nonAmplitudeEnvironmentTuple n r z) (initializationOutputAmplitudeVector n r z)

namespace RealTrigPolynomial

/-- The initialized target-projection residual is bounded by the output
coordinate of the standardized Euclidean source map.  This is the direct
interface through which an analytic Gaussian source-field bound can enter the
high-Gram entry theorem. -/
theorem norm_sub_targetL2StarProjection_initialResidualL2_le_sourceInitialAmplitudeOutput
    (target : RealTrigPolynomial) {n r : ℕ} (hn : n ≠ 0)
    (z : InitializationCoordinate n r → ℝ) :
    ‖residualL2 (decodeInitialization z).1 (decodeInitialization z).2 target.continuous_eval -
        target.targetL2StarProjection
          (residualL2 (decodeInitialization z).1 (decodeInitialization z).2
            target.continuous_eval)‖ ≤
      ‖sourceInitialAmplitudeOutputL2HilbertEuclideanContinuousLinearMap
          (nonAmplitudeEnvironmentTuple n r z)
          (initializationStandardizedOutputAmplitudeEuclideanVector n r z)‖ := by
  rw [sourceInitialAmplitudeOutputL2HilbertEuclideanContinuousLinearMap_initialized_apply hn z]
  exact target.norm_sub_targetL2StarProjection_initialResidualL2_le_initialOutputAmplitudeL2 z

/-- A relative Euclidean source-output estimate gives the raw target-projection
residual premise consumed by the high-Gram initialized-entry theorem. -/
theorem initial_targetProjection_relativeResidual_of_sourceInitialAmplitudeOutput_le
    (target : RealTrigPolynomial) {n r : ℕ} (hn : n ≠ 0)
    (z : InitializationCoordinate n r → ℝ) (projectionError : ℝ)
    (houtput :
      ‖sourceInitialAmplitudeOutputL2HilbertEuclideanContinuousLinearMap
          (nonAmplitudeEnvironmentTuple n r z)
          (initializationStandardizedOutputAmplitudeEuclideanVector n r z)‖ ≤
        projectionError * ‖residualL2 (decodeInitialization z).1 (decodeInitialization z).2
          target.continuous_eval‖) :
    ‖residualL2 (decodeInitialization z).1 (decodeInitialization z).2 target.continuous_eval -
        target.targetL2StarProjection
          (residualL2 (decodeInitialization z).1 (decodeInitialization z).2
            target.continuous_eval)‖ ≤
      projectionError * ‖residualL2 (decodeInitialization z).1 (decodeInitialization z).2
        target.continuous_eval‖ :=
  (target.norm_sub_targetL2StarProjection_initialResidualL2_le_sourceInitialAmplitudeOutput
    hn z).trans houtput

end RealTrigPolynomial

end

end MMNNTrain
