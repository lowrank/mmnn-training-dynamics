import MMNNTrain.Initialization.Compression.Spectral.InitializationAmplitudeCompressionApproximation
import MMNNTrain.Initialization.Fields.Residual.InitializationResidualL2Field
import MMNNTrain.Model.Target.TargetL2Finite

/-!
The exact target-projection residual reduction at initialization.

Both the fixed trigonometric target and the output-bias component lie in the
two-dimensional target space.  Consequently only the random output-amplitude
synthesis can contribute to the orthogonal residual used by the high-Gram
entry argument.
-/

namespace MMNNTrain

open MeasureTheory

noncomputable section

namespace RealTrigPolynomial

/-- The component of the population residual orthogonal to `span {1, target}`
is exactly the corresponding component of the outer-feature synthesis.  The
target and output bias cancel algebraically under the target projector. -/
theorem residualL2_sub_targetL2StarProjection_eq_outerFeatureSynthesis_sub_targetL2StarProjection
    (target : RealTrigPolynomial) {n r : ℕ}
    (fixed : FixedParameters n r) (parameters : TrainableParameters n r) :
    residualL2 fixed parameters target.continuous_eval -
        target.targetL2StarProjection (residualL2 fixed parameters target.continuous_eval) =
      outerFeatureSynthesis fixed parameters parameters.outputAmplitude -
        target.targetL2StarProjection
          (outerFeatureSynthesis fixed parameters parameters.outputAmplitude) := by
  rw [residualL2_eq_outputBias_smul_oneL2_add_synthesis_sub_evalL2,
    map_sub, map_add, map_smul, target.targetL2StarProjection_oneL2,
    target.targetL2StarProjection_evalL2]
  abel

/-- Orthogonal projection bounds the raw target-projection residual by the
norm of the outer-feature synthesis alone.  This is the precise entry slot
for a conditional Gaussian amplitude-field estimate. -/
theorem norm_sub_targetL2StarProjection_residualL2_le_outerFeatureSynthesis
    (target : RealTrigPolynomial) {n r : ℕ}
    (fixed : FixedParameters n r) (parameters : TrainableParameters n r) :
    ‖residualL2 fixed parameters target.continuous_eval -
        target.targetL2StarProjection (residualL2 fixed parameters target.continuous_eval)‖ ≤
      ‖outerFeatureSynthesis fixed parameters parameters.outputAmplitude‖ := by
  rw [target.residualL2_sub_targetL2StarProjection_eq_outerFeatureSynthesis_sub_targetL2StarProjection]
  let _ : FiniteDimensional ℝ target.targetL2Subspace :=
    target.finiteDimensional_targetL2Subspace
  let _ : CompleteSpace target.targetL2Subspace :=
    FiniteDimensional.complete ℝ target.targetL2Subspace
  have hprojection :
      target.targetL2StarProjection
          (outerFeatureSynthesis fixed parameters parameters.outputAmplitude) =
        target.targetL2Subspace.starProjection
          (outerFeatureSynthesis fixed parameters parameters.outputAmplitude) := by
    rfl
  rw [hprojection]
  calc
    ‖outerFeatureSynthesis fixed parameters parameters.outputAmplitude -
        target.targetL2Subspace.starProjection
          (outerFeatureSynthesis fixed parameters parameters.outputAmplitude)‖ ≤
        ‖outerFeatureSynthesis fixed parameters parameters.outputAmplitude -
          (0 : target.targetL2Subspace)‖ :=
      norm_sub_starProjection_le target.targetL2Subspace
        (outerFeatureSynthesis fixed parameters parameters.outputAmplitude)
        (0 : target.targetL2Subspace)
    _ = ‖outerFeatureSynthesis fixed parameters parameters.outputAmplitude‖ := by simp

/-- A relative bound for the random outer-feature synthesis implies the exact
relative target-projection condition required by the high-Gram entry route. -/
theorem targetProjection_relativeResidual_of_outerFeatureSynthesis_le
    (target : RealTrigPolynomial) {n r : ℕ}
    (fixed : FixedParameters n r) (parameters : TrainableParameters n r)
    (projectionError : ℝ)
    (houtput :
      ‖outerFeatureSynthesis fixed parameters parameters.outputAmplitude‖ ≤
        projectionError * ‖residualL2 fixed parameters target.continuous_eval‖) :
    ‖residualL2 fixed parameters target.continuous_eval -
        target.targetL2StarProjection (residualL2 fixed parameters target.continuous_eval)‖ ≤
      projectionError * ‖residualL2 fixed parameters target.continuous_eval‖ :=
  (target.norm_sub_targetL2StarProjection_residualL2_le_outerFeatureSynthesis fixed parameters).trans
    houtput

/-- At an actual initialization sample, the preceding residual reduction is
expressed by the environment-first output-amplitude `L²` field. -/
theorem norm_sub_targetL2StarProjection_initialResidualL2_le_initialOutputAmplitudeL2
    (target : RealTrigPolynomial) {n r : ℕ} (z : InitializationCoordinate n r → ℝ) :
    ‖residualL2 (decodeInitialization z).1 (decodeInitialization z).2 target.continuous_eval -
        target.targetL2StarProjection
          (residualL2 (decodeInitialization z).1 (decodeInitialization z).2
            target.continuous_eval)‖ ≤
      ‖initialOutputAmplitudeL2LinearMap (nonAmplitudeEnvironmentTuple n r z)
        (initializationOutputAmplitudeVector n r z)‖ := by
  have houtputAmplitude :
      initializationOutputAmplitudeVector n r z = (decodeInitialization z).2.outputAmplitude := by
    funext k
    rw [initializationOutputAmplitudeVector, decodeInitialization_outputAmplitude]
  rw [initialOutputAmplitudeL2LinearMap_apply_nonAmplitudeEnvironmentTuple z]
  rw [houtputAmplitude]
  exact
    target.norm_sub_targetL2StarProjection_residualL2_le_outerFeatureSynthesis
      (decodeInitialization z).1 (decodeInitialization z).2

/-- The source-amplitude-field relative estimate is sufficient for the exact
raw-residual target-projection premise in the initialized entry theorem. -/
theorem initial_targetProjection_relativeResidual_of_initialOutputAmplitudeL2_le
    (target : RealTrigPolynomial) {n r : ℕ} (z : InitializationCoordinate n r → ℝ)
    (projectionError : ℝ)
    (houtput :
      ‖initialOutputAmplitudeL2LinearMap (nonAmplitudeEnvironmentTuple n r z)
        (initializationOutputAmplitudeVector n r z)‖ ≤
        projectionError * ‖residualL2 (decodeInitialization z).1 (decodeInitialization z).2
          target.continuous_eval‖) :
    ‖residualL2 (decodeInitialization z).1 (decodeInitialization z).2 target.continuous_eval -
        target.targetL2StarProjection
          (residualL2 (decodeInitialization z).1 (decodeInitialization z).2
            target.continuous_eval)‖ ≤
      projectionError * ‖residualL2 (decodeInitialization z).1 (decodeInitialization z).2
        target.continuous_eval‖ :=
  (target.norm_sub_targetL2StarProjection_initialResidualL2_le_initialOutputAmplitudeL2 z).trans
    houtput

end RealTrigPolynomial

end

end MMNNTrain
