import MMNNTrain.Initialization.Reference.InitializationTargetProjectionSourceGaussian
import MMNNTrain.Initialization.SourceOutput.InitializationSourceOutputContraction
import MMNNTrain.Initialization.SourceOutput.InitializationSourceOutputCovarianceLowRank

/-!
The off-target output-coordinate form of the finite-rank direct-Taylor high
approximation.  It converts the existing direct-Taylor source error into the
precise target-projection residual condition used at initialized entry.
-/

namespace MMNNTrain

open MeasureTheory

noncomputable section

namespace RealTrigPolynomial

/-- Orthogonal projection onto the complement of the finite target space. -/
noncomputable def targetL2OffProjection (target : RealTrigPolynomial) :
    Lp ℝ 2 normalizedIntervalMeasure →L[ℝ] Lp ℝ 2 normalizedIntervalMeasure :=
  ContinuousLinearMap.id ℝ (Lp ℝ 2 normalizedIntervalMeasure) - target.targetL2StarProjection

/-- The target-space complement projection is contractive in normalized `L²`. -/
theorem norm_targetL2OffProjection_apply_le
    (target : RealTrigPolynomial) (f : Lp ℝ 2 normalizedIntervalMeasure) :
    ‖target.targetL2OffProjection f‖ ≤ ‖f‖ := by
  let _ : FiniteDimensional ℝ target.targetL2Subspace :=
    target.finiteDimensional_targetL2Subspace
  let _ : CompleteSpace target.targetL2Subspace :=
    FiniteDimensional.complete ℝ target.targetL2Subspace
  change ‖f - target.targetL2Subspace.starProjection f‖ ≤ ‖f‖
  rw [← Submodule.starProjection_orthogonal_val]
  exact (target.targetL2Subspaceᗮ).norm_starProjection_apply_le f

/-- The projected output coordinate of the high direct-Taylor approximation. -/
noncomputable def sourceInitialAmplitudeOffTargetOutputDirectTaylorHighApproximation
    (target : RealTrigPolynomial) {n r : ℕ} (e : NonAmplitudeEnvironment n r)
    (M : ℕ) (tau : ℝ) :
    InitialAmplitudeEuclideanSpace n →L[ℝ] Lp ℝ 2 normalizedIntervalMeasure :=
  target.targetL2OffProjection.comp
    (sourceInitialAmplitudeOutputL2HilbertEuclideanDirectTaylorHighApproximation e M tau)

/-- The projected direct-Taylor high approximation is the target complement
of its output coordinate. -/
theorem sourceInitialAmplitudeOffTargetOutputDirectTaylorHighApproximation_apply
    (target : RealTrigPolynomial) {n r : ℕ} (e : NonAmplitudeEnvironment n r)
    (M : ℕ) (tau : ℝ) (xi : InitialAmplitudeEuclideanSpace n) :
    target.sourceInitialAmplitudeOffTargetOutputDirectTaylorHighApproximation e M tau xi =
      sourceInitialAmplitudeOutputL2HilbertEuclideanDirectTaylorHighApproximation e M tau xi -
        target.targetL2StarProjection
          (sourceInitialAmplitudeOutputL2HilbertEuclideanDirectTaylorHighApproximation e M tau xi) := by
  rfl

/-- The projected high approximation retains the polynomial finite-rank
budget of the unprojected output high approximation. -/
theorem finrank_range_sourceInitialAmplitudeOffTargetOutputDirectTaylorHighApproximation_le
    (target : RealTrigPolynomial) {n r : ℕ} (e : NonAmplitudeEnvironment n r)
    (M : ℕ) {tau : ℝ} (htau : 0 < tau) :
    Module.finrank ℝ
        (target.sourceInitialAmplitudeOffTargetOutputDirectTaylorHighApproximation e M tau).range ≤
      (r + 1) * (M + 1) := by
  rw [sourceInitialAmplitudeOffTargetOutputDirectTaylorHighApproximation,
    ContinuousLinearMap.toLinearMap_comp, LinearMap.range_comp]
  exact (Submodule.finrank_map_le _ _).trans
    (finrank_range_sourceInitialAmplitudeOutputL2HilbertEuclideanDirectTaylorHighApproximation_le
      e M htau)

/-- The existing direct-Taylor source error bounds the difference between the
full off-target source output and its projected high approximation. -/
theorem norm_sourceInitialAmplitudeOffTargetOutput_sub_directTaylorHighApproximation_apply_le_of_error
    (target : RealTrigPolynomial) {n r : ℕ} (e : NonAmplitudeEnvironment n r)
    (M : ℕ) {delta tau : ℝ}
    (hdelta : ‖sourceInitialAmplitudeDirectTaylorEuclideanError e M‖ ≤ delta)
    (htau : 0 < tau) (xi : InitialAmplitudeEuclideanSpace n) :
    ‖target.sourceInitialAmplitudeOffTargetOutputContinuousLinearMap e xi -
        target.sourceInitialAmplitudeOffTargetOutputDirectTaylorHighApproximation e M tau xi‖ ≤
      (delta + tau) * ‖xi‖ := by
  change ‖target.targetL2OffProjection
      (sourceInitialAmplitudeOutputL2HilbertEuclideanContinuousLinearMap e xi) -
      target.targetL2OffProjection
        (sourceInitialAmplitudeOutputL2HilbertEuclideanDirectTaylorHighApproximation e M tau xi)‖ ≤ _
  rw [← map_sub]
  have hoperator :
      ‖sourceInitialAmplitudeL2HilbertEuclideanContinuousLinearMap e -
          sourceInitialAmplitudeDirectTaylorHighApproximation e M tau‖ ≤
        delta + tau :=
    opNorm_sourceInitialAmplitudeL2HilbertEuclidean_sub_directTaylorHighApproximation_le
      e M hdelta htau
  have houtput :
      ‖sourceInitialAmplitudeOutputL2HilbertEuclideanContinuousLinearMap e xi -
          sourceInitialAmplitudeOutputL2HilbertEuclideanDirectTaylorHighApproximation e M tau xi‖ ≤
        (delta + tau) * ‖xi‖ :=
    norm_sourceInitialAmplitudeOutputL2HilbertEuclidean_sub_directTaylorHighApproximation_apply_le
      e M tau (delta + tau) hoperator xi
  exact (target.norm_targetL2OffProjection_apply_le _).trans houtput

/-- The literal off-target source output is contractive at nonzero width. -/
theorem norm_sourceInitialAmplitudeOffTargetOutputContinuousLinearMap_apply_le
    (target : RealTrigPolynomial) {n r : ℕ} (hn : n ≠ 0) (e : NonAmplitudeEnvironment n r)
    (xi : InitialAmplitudeEuclideanSpace n) :
    ‖target.sourceInitialAmplitudeOffTargetOutputContinuousLinearMap e xi‖ ≤ ‖xi‖ := by
  rw [target.sourceInitialAmplitudeOffTargetOutputContinuousLinearMap_apply]
  change ‖target.targetL2OffProjection
      (sourceInitialAmplitudeOutputL2HilbertEuclideanContinuousLinearMap e xi)‖ ≤ ‖xi‖
  exact (target.norm_targetL2OffProjection_apply_le _).trans
    (norm_sourceInitialAmplitudeOutputL2HilbertEuclideanContinuousLinearMap_apply_le hn e xi)

/-- The direct-Taylor off-target approximation is bounded by the standardized
amplitude norm and its certified operator error. -/
theorem norm_sourceInitialAmplitudeOffTargetOutputDirectTaylorHighApproximation_apply_le_of_error
    (target : RealTrigPolynomial) {n r : ℕ} (hn : n ≠ 0) (e : NonAmplitudeEnvironment n r)
    (M : ℕ) {delta tau : ℝ}
    (hdelta : ‖sourceInitialAmplitudeDirectTaylorEuclideanError e M‖ ≤ delta)
    (htau : 0 < tau) (xi : InitialAmplitudeEuclideanSpace n) :
    ‖target.sourceInitialAmplitudeOffTargetOutputDirectTaylorHighApproximation e M tau xi‖ ≤
      (1 + delta + tau) * ‖xi‖ := by
  let source := target.sourceInitialAmplitudeOffTargetOutputContinuousLinearMap e xi
  let approximation :=
    target.sourceInitialAmplitudeOffTargetOutputDirectTaylorHighApproximation e M tau xi
  change ‖approximation‖ ≤ (1 + delta + tau) * ‖xi‖
  have happrox : ‖source - approximation‖ ≤ (delta + tau) * ‖xi‖ := by
    exact
      norm_sourceInitialAmplitudeOffTargetOutput_sub_directTaylorHighApproximation_apply_le_of_error
        target e M hdelta htau xi
  have hsource : ‖source‖ ≤ ‖xi‖ := by
    exact
      target.norm_sourceInitialAmplitudeOffTargetOutputContinuousLinearMap_apply_le hn e xi
  calc
    ‖approximation‖ = ‖source - (source - approximation)‖ := by
      congr 1
      abel
    _ ≤ ‖source‖ + ‖source - approximation‖ := norm_sub_le _ _
    _ ≤ ‖xi‖ + (delta + tau) * ‖xi‖ := add_le_add hsource happrox
    _ = (1 + delta + tau) * ‖xi‖ := by ring

/-- A relative bound for the projected direct-Taylor high approximation plus
its explicit source error gives the exact initialized target-projection
residual condition. -/
theorem initial_targetProjection_relativeResidual_of_directTaylorHigh_add_error_le
    (target : RealTrigPolynomial) {n r : ℕ} (hn : n ≠ 0)
    (z : InitializationCoordinate n r → ℝ) (M : ℕ) {delta tau : ℝ}
    (hdelta : ‖sourceInitialAmplitudeDirectTaylorEuclideanError
      (nonAmplitudeEnvironmentTuple n r z) M‖ ≤ delta)
    (htau : 0 < tau) (projectionError : ℝ)
    (hsource :
      ‖target.sourceInitialAmplitudeOffTargetOutputDirectTaylorHighApproximation
          (nonAmplitudeEnvironmentTuple n r z) M tau
          (initializationStandardizedOutputAmplitudeEuclideanVector n r z)‖ +
        (delta + tau) * ‖initializationStandardizedOutputAmplitudeEuclideanVector n r z‖ ≤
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
  let source := target.sourceInitialAmplitudeOffTargetOutputContinuousLinearMap
    (nonAmplitudeEnvironmentTuple n r z)
    (initializationStandardizedOutputAmplitudeEuclideanVector n r z)
  let approximation := target.sourceInitialAmplitudeOffTargetOutputDirectTaylorHighApproximation
    (nonAmplitudeEnvironmentTuple n r z) M tau
    (initializationStandardizedOutputAmplitudeEuclideanVector n r z)
  change ‖source‖ ≤ _
  calc
    ‖source‖ = ‖approximation + (source - approximation)‖ := by
      congr 1
      abel
    _ ≤ ‖approximation‖ + ‖source - approximation‖ := norm_add_le _ _
    _ ≤ ‖approximation‖ +
        (delta + tau) * ‖initializationStandardizedOutputAmplitudeEuclideanVector n r z‖ := by
      gcongr
      exact target.norm_sourceInitialAmplitudeOffTargetOutput_sub_directTaylorHighApproximation_apply_le_of_error
        (nonAmplitudeEnvironmentTuple n r z) M hdelta htau
        (initializationStandardizedOutputAmplitudeEuclideanVector n r z)
    _ ≤ _ := hsource

end RealTrigPolynomial

end

end MMNNTrain
