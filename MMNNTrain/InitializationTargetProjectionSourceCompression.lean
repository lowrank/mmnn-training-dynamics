import MMNNTrain.InitializationTargetProjectionSourceGaussian
import MMNNTrain.InitializationAmplitudeCompressionApproximation

/-!
Deterministic transfer from the full off-target source output to its finite
shifted-Legendre compression and ambient compression error.  This isolates the
analytic tail needed by the target-projection entry condition.
-/

namespace MMNNTrain

open MeasureTheory

noncomputable section

namespace RealTrigPolynomial

/-- Removing the target-space component from the output coordinate is a
contraction of the full amplitude Hilbert field. -/
theorem norm_sourceInitialAmplitudeOffTargetOutputPostcompose_apply_le
    (target : RealTrigPolynomial) {r : ℕ} (field : InitialAmplitudeL2HilbertField r) :
    ‖target.sourceInitialAmplitudeOffTargetOutputPostcompose field‖ ≤ ‖field‖ := by
  let _ : FiniteDimensional ℝ target.targetL2Subspace :=
    target.finiteDimensional_targetL2Subspace
  let _ : CompleteSpace target.targetL2Subspace :=
    FiniteDimensional.complete ℝ target.targetL2Subspace
  change ‖field none - target.targetL2StarProjection (field none)‖ ≤ ‖field‖
  change ‖field none - target.targetL2Subspace.starProjection (field none)‖ ≤ ‖field‖
  rw [← Submodule.starProjection_orthogonal_val]
  exact ((target.targetL2Subspaceᗮ).norm_starProjection_apply_le _).trans
    (PiLp.norm_apply_le field none)

/-- The full off-target source output is bounded by the corresponding finite
compression output plus the ambient source-compression error. -/
theorem norm_sourceInitialAmplitudeOffTargetOutput_apply_le_compression_add_error
    (target : RealTrigPolynomial) {n r : ℕ} (e : NonAmplitudeEnvironment n r)
    (M : ℕ) (xi : InitialAmplitudeEuclideanSpace n) :
    ‖target.sourceInitialAmplitudeOffTargetOutputContinuousLinearMap e xi‖ ≤
      ‖target.sourceInitialAmplitudeOffTargetOutputPostcompose
          (sourceShiftedLegendreL2HilbertEuclideanCompressionAmbient e M xi)‖ +
        ‖sourceInitialAmplitudeL2HilbertEuclideanContinuousLinearMap e xi -
          sourceShiftedLegendreL2HilbertEuclideanCompressionAmbient e M xi‖ := by
  let compression := sourceShiftedLegendreL2HilbertEuclideanCompressionAmbient e M xi
  let source := sourceInitialAmplitudeL2HilbertEuclideanContinuousLinearMap e xi
  change ‖target.sourceInitialAmplitudeOffTargetOutputPostcompose source‖ ≤
    ‖target.sourceInitialAmplitudeOffTargetOutputPostcompose compression‖ + ‖source - compression‖
  calc
    ‖target.sourceInitialAmplitudeOffTargetOutputPostcompose source‖ =
        ‖target.sourceInitialAmplitudeOffTargetOutputPostcompose compression +
          target.sourceInitialAmplitudeOffTargetOutputPostcompose (source - compression)‖ := by
      rw [← map_add]
      congr 1
      abel
    _ ≤ ‖target.sourceInitialAmplitudeOffTargetOutputPostcompose compression‖ +
        ‖target.sourceInitialAmplitudeOffTargetOutputPostcompose (source - compression)‖ :=
      norm_add_le _ _
    _ ≤ ‖target.sourceInitialAmplitudeOffTargetOutputPostcompose compression‖ +
        ‖source - compression‖ := by
      gcongr
      exact target.norm_sourceInitialAmplitudeOffTargetOutputPostcompose_apply_le _

/-- A relative bound for the finite projected compression plus its ambient
error supplies the exact initialized target-projection residual condition. -/
theorem initial_targetProjection_relativeResidual_of_sourceCompression_add_error_le
    (target : RealTrigPolynomial) {n r : ℕ} (hn : n ≠ 0)
    (z : InitializationCoordinate n r → ℝ) (M : ℕ) (projectionError : ℝ)
    (hsource :
      ‖target.sourceInitialAmplitudeOffTargetOutputPostcompose
          (sourceShiftedLegendreL2HilbertEuclideanCompressionAmbient
            (nonAmplitudeEnvironmentTuple n r z) M
            (initializationStandardizedOutputAmplitudeEuclideanVector n r z))‖ +
        ‖sourceInitialAmplitudeL2HilbertEuclideanContinuousLinearMap
            (nonAmplitudeEnvironmentTuple n r z)
            (initializationStandardizedOutputAmplitudeEuclideanVector n r z) -
          sourceShiftedLegendreL2HilbertEuclideanCompressionAmbient
            (nonAmplitudeEnvironmentTuple n r z) M
            (initializationStandardizedOutputAmplitudeEuclideanVector n r z)‖ ≤
        projectionError * ‖residualL2 (decodeInitialization z).1 (decodeInitialization z).2
          target.continuous_eval‖) :
    ‖residualL2 (decodeInitialization z).1 (decodeInitialization z).2 target.continuous_eval -
        target.targetL2StarProjection
          (residualL2 (decodeInitialization z).1 (decodeInitialization z).2
            target.continuous_eval)‖ ≤
      projectionError * ‖residualL2 (decodeInitialization z).1 (decodeInitialization z).2
        target.continuous_eval‖ := by
  rw [target.initialResidualL2_sub_targetL2StarProjection_eq_sourceInitialAmplitudeOutput_sub
    hn z]
  exact (target.norm_sourceInitialAmplitudeOffTargetOutput_apply_le_compression_add_error
    (nonAmplitudeEnvironmentTuple n r z) M
    (initializationStandardizedOutputAmplitudeEuclideanVector n r z)).trans hsource

end RealTrigPolynomial

end

end MMNNTrain
