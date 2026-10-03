import MMNNTrain.Initialization.Reference.InitializationTargetProjectionSourceEvent

/-!
The initialized off-target residual is not merely bounded by the source
output: it is exactly the off-target component of that standardized source
output.  This is the sharp source event for a future conditional Gaussian
estimate.
-/

namespace MMNNTrain

open MeasureTheory

noncomputable section

namespace RealTrigPolynomial

/-- After standardization, the initialized residual orthogonal to
`span {1, target}` is exactly the corresponding orthogonal component of the
Euclidean source-output field. -/
theorem initialResidualL2_sub_targetL2StarProjection_eq_sourceInitialAmplitudeOutput_sub
    (target : RealTrigPolynomial) {n r : ℕ} (hn : n ≠ 0)
    (z : InitializationCoordinate n r → ℝ) :
    residualL2 (decodeInitialization z).1 (decodeInitialization z).2 target.continuous_eval -
        target.targetL2StarProjection
          (residualL2 (decodeInitialization z).1 (decodeInitialization z).2
            target.continuous_eval) =
      sourceInitialAmplitudeOutputL2HilbertEuclideanContinuousLinearMap
          (nonAmplitudeEnvironmentTuple n r z)
          (initializationStandardizedOutputAmplitudeEuclideanVector n r z) -
        target.targetL2StarProjection
          (sourceInitialAmplitudeOutputL2HilbertEuclideanContinuousLinearMap
            (nonAmplitudeEnvironmentTuple n r z)
            (initializationStandardizedOutputAmplitudeEuclideanVector n r z)) := by
  rw [target.residualL2_sub_targetL2StarProjection_eq_outerFeatureSynthesis_sub_targetL2StarProjection]
  have houtputAmplitude :
      initializationOutputAmplitudeVector n r z = (decodeInitialization z).2.outputAmplitude := by
    funext k
    rw [initializationOutputAmplitudeVector, decodeInitialization_outputAmplitude]
  rw [← houtputAmplitude,
    ← initialOutputAmplitudeL2LinearMap_apply_nonAmplitudeEnvironmentTuple z,
    ← sourceInitialAmplitudeOutputL2HilbertEuclideanContinuousLinearMap_initialized_apply hn z]

/-- The exact relative target-projection event is the relative event for the
off-target component of the standardized Euclidean source output. -/
def initialSourceOutputTargetProjectionRelativeEvent (target : RealTrigPolynomial) {n r : ℕ}
    (projectionError : ℝ) : Set (InitializationCoordinate n r → ℝ) :=
  {z | ‖sourceInitialAmplitudeOutputL2HilbertEuclideanContinuousLinearMap
      (nonAmplitudeEnvironmentTuple n r z)
      (initializationStandardizedOutputAmplitudeEuclideanVector n r z) -
        target.targetL2StarProjection
          (sourceInitialAmplitudeOutputL2HilbertEuclideanContinuousLinearMap
            (nonAmplitudeEnvironmentTuple n r z)
            (initializationStandardizedOutputAmplitudeEuclideanVector n r z))‖ ≤
    projectionError * ‖residualL2 (decodeInitialization z).1 (decodeInitialization z).2
      target.continuous_eval‖}

/-- Replacing the residual by its exact source-output representation leaves
the target-projection relative event unchanged. -/
theorem initialTargetProjectionRelativeResidualEvent_eq_sourceOutputTargetProjectionRelativeEvent
    (target : RealTrigPolynomial) {n r : ℕ} (hn : n ≠ 0) (projectionError : ℝ) :
    initialTargetProjectionRelativeResidualEvent target (n := n) (r := r) projectionError =
      initialSourceOutputTargetProjectionRelativeEvent target (n := n) (r := r)
        projectionError := by
  ext z
  simp only [initialTargetProjectionRelativeResidualEvent,
    initialSourceOutputTargetProjectionRelativeEvent, Set.mem_ofPred_eq]
  rw [target.initialResidualL2_sub_targetL2StarProjection_eq_sourceInitialAmplitudeOutput_sub
    hn z]

end RealTrigPolynomial

end

end MMNNTrain
