import MMNNTrain.Initialization.Reference.InitializationTargetProjectionSourceStandardization

/-!
Events for the source-output version of the initialized target-projection
condition.  The deterministic source-to-residual implication is transferred
to the probability ledger here; estimating the source event itself remains a
separate conditional Gaussian-field problem.
-/

namespace MMNNTrain

open MeasureTheory

noncomputable section

namespace RealTrigPolynomial

/-- The event on which the standardized Euclidean source-output field is
small relative to the initialized population residual. -/
def initialSourceOutputRelativeEvent (target : RealTrigPolynomial) {n r : ℕ}
    (projectionError : ℝ) : Set (InitializationCoordinate n r → ℝ) :=
  {z | ‖sourceInitialAmplitudeOutputL2HilbertEuclideanContinuousLinearMap
      (nonAmplitudeEnvironmentTuple n r z)
      (initializationStandardizedOutputAmplitudeEuclideanVector n r z)‖ ≤
    projectionError * ‖residualL2 (decodeInitialization z).1 (decodeInitialization z).2
      target.continuous_eval‖}

/-- The raw target-projection condition required by the determinant-certified
initialized-entry theorem. -/
def initialTargetProjectionRelativeResidualEvent (target : RealTrigPolynomial) {n r : ℕ}
    (projectionError : ℝ) : Set (InitializationCoordinate n r → ℝ) :=
  {z | ‖residualL2 (decodeInitialization z).1 (decodeInitialization z).2
      target.continuous_eval -
        target.targetL2StarProjection
          (residualL2 (decodeInitialization z).1 (decodeInitialization z).2
            target.continuous_eval)‖ ≤
    projectionError * ‖residualL2 (decodeInitialization z).1 (decodeInitialization z).2
      target.continuous_eval‖}

/-- The relative standardized source-output event implies the target-projection
residual event, with no loss in its threshold. -/
theorem initialSourceOutputRelativeEvent_subset_initialTargetProjectionRelativeResidualEvent
    (target : RealTrigPolynomial) {n r : ℕ} (hn : n ≠ 0) (projectionError : ℝ) :
    initialSourceOutputRelativeEvent target (n := n) (r := r) projectionError ⊆
      initialTargetProjectionRelativeResidualEvent target (n := n) (r := r) projectionError := by
  intro z hz
  exact target.initial_targetProjection_relativeResidual_of_sourceInitialAmplitudeOutput_le
    hn z projectionError hz

/-- Failure of the target-projection residual event is contained in failure of
the relative standardized source-output event. -/
theorem
    compl_initialTargetProjectionRelativeResidualEvent_subset_compl_initialSourceOutputRelativeEvent
    (target : RealTrigPolynomial) {n r : ℕ} (hn : n ≠ 0) (projectionError : ℝ) :
    (initialTargetProjectionRelativeResidualEvent target (n := n) (r := r)
      projectionError)ᶜ ⊆
      (initialSourceOutputRelativeEvent target (n := n) (r := r) projectionError)ᶜ := by
  exact Set.compl_subset_compl.mpr
    (target.initialSourceOutputRelativeEvent_subset_initialTargetProjectionRelativeResidualEvent
      hn projectionError)

/-- The initialized target-projection failure probability is at most the
failure probability of the relative standardized source-output event.  No
measurability or probabilistic estimate is silently assumed in this transfer. -/
theorem measure_compl_initialTargetProjectionRelativeResidualEvent_le
    (target : RealTrigPolynomial) {n r : ℕ} (hn : n ≠ 0) (projectionError : ℝ) :
    (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
      (initialTargetProjectionRelativeResidualEvent target (n := n) (r := r)
        projectionError)ᶜ ≤
      (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
        (initialSourceOutputRelativeEvent target (n := n) (r := r) projectionError)ᶜ :=
  measure_mono
    (target.compl_initialTargetProjectionRelativeResidualEvent_subset_compl_initialSourceOutputRelativeEvent
      hn projectionError)

end RealTrigPolynomial

end

end MMNNTrain
