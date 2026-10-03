import MMNNTrain.Initialization.Reference.InitializationTargetProjectionSourceExact
import MMNNTrain.Initialization.SourceOutput.InitializationSourceAmplitudeGaussianCovariance

/-!
The off-target output coordinate is a fixed continuous linear
postcomposition of the initialized source field.  Its scalar `L²` tests
therefore have exact frozen-environment Gaussian laws and covariances.  The
ambient `Lp` space intentionally has no measurable-space instance here, so
the result is stated for finite scalar observations rather than as an
unjustified `Lp`-valued Gaussian law.
-/

namespace MMNNTrain

open MeasureTheory ProbabilityTheory

noncomputable section

namespace RealTrigPolynomial

/-- Project the output coordinate of an amplitude Hilbert field onto the
orthogonal complement of the two-generator target space. -/
noncomputable def sourceInitialAmplitudeOffTargetOutputPostcompose
    (target : RealTrigPolynomial) {r : ℕ} :
    InitialAmplitudeL2HilbertField r →L[ℝ] Lp ℝ 2 normalizedIntervalMeasure :=
  (ContinuousLinearMap.id ℝ (Lp ℝ 2 normalizedIntervalMeasure) -
    target.targetL2StarProjection).comp
    (PiLp.proj 2 (fun _ : Option (Fin r) => Lp ℝ 2 normalizedIntervalMeasure) none)

/-- The off-target source-output map from Euclidean standardized amplitude
coordinates. -/
noncomputable def sourceInitialAmplitudeOffTargetOutputContinuousLinearMap
    (target : RealTrigPolynomial) {n r : ℕ} (e : NonAmplitudeEnvironment n r) :
    InitialAmplitudeEuclideanSpace n →L[ℝ] Lp ℝ 2 normalizedIntervalMeasure :=
  (target.sourceInitialAmplitudeOffTargetOutputPostcompose).comp
    (sourceInitialAmplitudeL2HilbertEuclideanContinuousLinearMap e)

/-- Applying the off-target source-output map is precisely subtraction of the
target-space projection from the source output coordinate. -/
theorem sourceInitialAmplitudeOffTargetOutputContinuousLinearMap_apply
    (target : RealTrigPolynomial) {n r : ℕ} (e : NonAmplitudeEnvironment n r)
    (xi : InitialAmplitudeEuclideanSpace n) :
    target.sourceInitialAmplitudeOffTargetOutputContinuousLinearMap e xi =
      sourceInitialAmplitudeOutputL2HilbertEuclideanContinuousLinearMap e xi -
        target.targetL2StarProjection
          (sourceInitialAmplitudeOutputL2HilbertEuclideanContinuousLinearMap e xi) := by
  rfl

/-- A scalar `L²` test of the off-target source-output coordinate. -/
noncomputable def sourceInitialAmplitudeOffTargetOutputFunctional
    (target : RealTrigPolynomial) {r : ℕ} (f : Lp ℝ 2 normalizedIntervalMeasure) :
    InitialAmplitudeL2HilbertField r →L[ℝ] ℝ :=
  (innerSL ℝ f).comp target.sourceInitialAmplitudeOffTargetOutputPostcompose

/-- The scalar off-target functional is the usual `L²` pairing against the
projected source-output field. -/
theorem sourceInitialAmplitudeOffTargetOutputFunctional_apply
    (target : RealTrigPolynomial) {r : ℕ} (f : Lp ℝ 2 normalizedIntervalMeasure)
    (field : InitialAmplitudeL2HilbertField r) :
    target.sourceInitialAmplitudeOffTargetOutputFunctional f field =
      inner ℝ f (target.sourceInitialAmplitudeOffTargetOutputPostcompose field) := by
  rfl

/-- On a Euclidean source coordinate, the scalar functional pairs its test
against the off-target source output. -/
theorem sourceInitialAmplitudeOffTargetOutputFunctional_source_apply
    (target : RealTrigPolynomial) {n r : ℕ} (e : NonAmplitudeEnvironment n r)
    (f : Lp ℝ 2 normalizedIntervalMeasure) (xi : InitialAmplitudeEuclideanSpace n) :
    target.sourceInitialAmplitudeOffTargetOutputFunctional f
      (sourceInitialAmplitudeL2HilbertEuclideanContinuousLinearMap e xi) =
      inner ℝ f
        (sourceInitialAmplitudeOutputL2HilbertEuclideanContinuousLinearMap e xi -
          target.targetL2StarProjection
            (sourceInitialAmplitudeOutputL2HilbertEuclideanContinuousLinearMap e xi)) := by
  rfl

/-- With the non-amplitude environment held fixed, every scalar `L²` test of
the off-target source output is Gaussian. -/
theorem hasGaussianLaw_sourceInitialAmplitudeOffTargetOutputFunctional
    (target : RealTrigPolynomial) {n r : ℕ} (e : NonAmplitudeEnvironment n r)
    (f : Lp ℝ 2 normalizedIntervalMeasure) :
    HasGaussianLaw
      (fun z => target.sourceInitialAmplitudeOffTargetOutputFunctional f
        (sourceInitialAmplitudeL2HilbertEuclideanContinuousLinearMap e
          (initializationStandardizedOutputAmplitudeEuclideanVector n r z)))
      (initializationProbabilitySpace n r) :=
  hasGaussianLaw_postcompose_sourceInitialAmplitudeL2HilbertEuclidean e
    (target.sourceInitialAmplitudeOffTargetOutputFunctional f)

/-- The variance of each frozen scalar off-target source test is one third of
the deterministic source Gram quadratic form. -/
theorem covariance_sourceInitialAmplitudeOffTargetOutputFunctional_self
    (target : RealTrigPolynomial) {n r : ℕ} (hn : n ≠ 0)
    (e : NonAmplitudeEnvironment n r) (f : Lp ℝ 2 normalizedIntervalMeasure) :
    cov[fun z => target.sourceInitialAmplitudeOffTargetOutputFunctional f
          (sourceInitialAmplitudeL2HilbertEuclideanContinuousLinearMap e
            (initializationStandardizedOutputAmplitudeEuclideanVector n r z)),
      fun z => target.sourceInitialAmplitudeOffTargetOutputFunctional f
          (sourceInitialAmplitudeL2HilbertEuclideanContinuousLinearMap e
            (initializationStandardizedOutputAmplitudeEuclideanVector n r z));
      initializationProbabilitySpace n r] =
      (1 / 3 : ℝ) * inner ℝ (1 : ℝ)
        ((target.sourceInitialAmplitudeOffTargetOutputFunctional f).comp
          (sourceInitialAmplitudeL2HilbertEuclideanContinuousLinearMap e)
          (ContinuousLinearMap.adjoint
            ((target.sourceInitialAmplitudeOffTargetOutputFunctional f).comp
              (sourceInitialAmplitudeL2HilbertEuclideanContinuousLinearMap e)) 1)) := by
  simpa only [Real.inner_apply, one_mul] using
    (covariance_postcompose_sourceInitialAmplitudeL2HilbertEuclidean
      hn e (target.sourceInitialAmplitudeOffTargetOutputFunctional f) 1 1)

end RealTrigPolynomial

end

end MMNNTrain
