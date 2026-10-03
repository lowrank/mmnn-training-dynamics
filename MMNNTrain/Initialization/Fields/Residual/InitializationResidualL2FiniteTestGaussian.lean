import MMNNTrain.Scaffold.Probability.SmallBall.GaussianHilbertCovarianceFiveSmallBall
import MMNNTrain.Initialization.Fields.Residual.InitializationResidualL2Field
import MMNNTrain.Initialization.SourceOutput.InitializationSourceAmplitudeGaussianCovariance
import MMNNTrain.Initialization.Reference.InitializationTargetProjectionSourceStandardization

/-!
Finite-dimensional Gaussian small balls for the affine initial residual.

The ambient residual lives in normalized `L²`, whose measurable Gaussian law
is deliberately not postulated.  A finite family of continuous tests gives a
measurable Euclidean residual field.  Its deterministic offset is retained,
and the fifth singular-value margin is an explicit analytic certificate.
-/

namespace MMNNTrain

open MeasureTheory ProbabilityTheory

noncomputable section

namespace RealTrigPolynomial

/-- Analyze a normalized `L²` output through finitely many deterministic
tests, using the Euclidean codomain needed by the Gaussian small-ball library. -/
noncomputable def sourceInitialAmplitudeOutputFiniteTestPostcompose {m : ℕ}
    (tests : Fin m → Lp ℝ 2 normalizedIntervalMeasure) :
    Lp ℝ 2 normalizedIntervalMeasure →L[ℝ] EuclideanSpace ℝ (Fin m) :=
  (EuclideanSpace.equiv (Fin m) ℝ).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun j ↦ innerSL ℝ (tests j))

/-- The finite-test output has the expected coordinatewise `L²` pairing. -/
theorem sourceInitialAmplitudeOutputFiniteTestPostcompose_apply {m : ℕ}
    (tests : Fin m → Lp ℝ 2 normalizedIntervalMeasure)
    (f : Lp ℝ 2 normalizedIntervalMeasure) (j : Fin m) :
    sourceInitialAmplitudeOutputFiniteTestPostcompose tests f j = inner ℝ (tests j) f := rfl

/-- Orthonormal normalized-`L²` tests define a contractive finite analysis
map, by Mathlib's finite Bessel inequality. -/
theorem norm_sourceInitialAmplitudeOutputFiniteTestPostcompose_le_of_orthonormal {m : ℕ}
    (tests : Fin m → Lp ℝ 2 normalizedIntervalMeasure) (htests : Orthonormal ℝ tests)
    (f : Lp ℝ 2 normalizedIntervalMeasure) :
    ‖sourceInitialAmplitudeOutputFiniteTestPostcompose tests f‖ ≤ ‖f‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [EuclideanSpace.real_norm_sq_eq]
  calc
    ∑ i, (sourceInitialAmplitudeOutputFiniteTestPostcompose tests f i) ^ 2 =
        ∑ i, ‖inner ℝ (tests i) f‖ ^ 2 := by
      apply Finset.sum_congr rfl
      intro i _
      rw [sourceInitialAmplitudeOutputFiniteTestPostcompose_apply, Real.norm_eq_abs,
        sq_abs]
    _ ≤ ‖f‖ ^ 2 := by simpa using htests.sum_inner_products_le f (s := Finset.univ)

/-- The initial residual expressed in standardized source-amplitude coordinates,
with the complementary environment frozen. -/
def sourceInitialResidualL2Field (target : RealTrigPolynomial) {n r : ℕ}
    (e : NonAmplitudeEnvironment n r) (xi : InitialAmplitudeEuclideanSpace n) :
    Lp ℝ 2 normalizedIntervalMeasure :=
  initialResidualL2Offset e target +
    sourceInitialAmplitudeOutputL2HilbertEuclideanContinuousLinearMap e xi

/-- The finite-test version of the affine standardized initial residual. -/
def sourceInitialResidualL2FiniteTestField (target : RealTrigPolynomial) {m n r : ℕ}
    (e : NonAmplitudeEnvironment n r) (tests : Fin m → Lp ℝ 2 normalizedIntervalMeasure)
    (xi : InitialAmplitudeEuclideanSpace n) : EuclideanSpace ℝ (Fin m) :=
  sourceInitialAmplitudeOutputFiniteTestPostcompose tests
    (target.sourceInitialResidualL2Field e xi)

/-- At an actual initialization sample, the standardized affine residual field
is the literal population residual. -/
theorem sourceInitialResidualL2Field_initialized_eq_residualL2
    (target : RealTrigPolynomial) {n r : ℕ} (hn : n ≠ 0)
    (z : InitializationCoordinate n r → ℝ) :
    target.sourceInitialResidualL2Field (nonAmplitudeEnvironmentTuple n r z)
      (initializationStandardizedOutputAmplitudeEuclideanVector n r z) =
      residualL2 (decodeInitialization z).1 (decodeInitialization z).2 target.continuous_eval := by
  unfold sourceInitialResidualL2Field
  rw [sourceInitialAmplitudeOutputL2HilbertEuclideanContinuousLinearMap_initialized_apply hn z]
  exact initialResidualL2Field_eq_residualL2_decodeInitialization z target

/-- The finite-test standardized residual field agrees with the corresponding
finite tests of the literal residual at initialization. -/
theorem sourceInitialResidualL2FiniteTestField_initialized_eq_residualL2
    (target : RealTrigPolynomial) {m n r : ℕ} (hn : n ≠ 0)
    (tests : Fin m → Lp ℝ 2 normalizedIntervalMeasure)
    (z : InitializationCoordinate n r → ℝ) :
    target.sourceInitialResidualL2FiniteTestField (nonAmplitudeEnvironmentTuple n r z) tests
      (initializationStandardizedOutputAmplitudeEuclideanVector n r z) =
      sourceInitialAmplitudeOutputFiniteTestPostcompose tests
        (residualL2 (decodeInitialization z).1 (decodeInitialization z).2 target.continuous_eval) := by
  unfold sourceInitialResidualL2FiniteTestField
  rw [target.sourceInitialResidualL2Field_initialized_eq_residualL2 hn z]

/-- With the non-amplitude environment frozen, finite tests of the centered
standardized source output are jointly Gaussian. -/
theorem hasGaussianLaw_sourceInitialAmplitudeOutputFiniteTests {m n r : ℕ}
    (e : NonAmplitudeEnvironment n r)
    (tests : Fin m → Lp ℝ 2 normalizedIntervalMeasure) :
    HasGaussianLaw
      (fun z ↦ sourceInitialAmplitudeOutputFiniteTestPostcompose tests
        (sourceInitialAmplitudeOutputL2HilbertEuclideanContinuousLinearMap e
          (initializationStandardizedOutputAmplitudeEuclideanVector n r z)))
      (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)) := by
  exact (initialization_standardizedOutputAmplitudeEuclideanVector_hasGaussianLaw n r).map_fun
    ((sourceInitialAmplitudeOutputFiniteTestPostcompose tests).comp
      (sourceInitialAmplitudeOutputL2HilbertEuclideanContinuousLinearMap e))

/-- The covariance of the finite-test source output is the exact rescaled
deterministic Gram operator. -/
theorem covariance_sourceInitialAmplitudeOutputFiniteTests_eq_gram {m n r : ℕ}
    (hn : n ≠ 0) (e : NonAmplitudeEnvironment n r)
    (tests : Fin m → Lp ℝ 2 normalizedIntervalMeasure)
    (a b : EuclideanSpace ℝ (Fin m)) :
    let H : InitialAmplitudeEuclideanSpace n →ₗ[ℝ] EuclideanSpace ℝ (Fin m) :=
      (Real.sqrt (1 / 3 : ℝ) •
        (sourceInitialAmplitudeOutputFiniteTestPostcompose tests).comp
          (sourceInitialAmplitudeOutputL2HilbertEuclideanContinuousLinearMap e)).toLinearMap
    cov[fun z ↦ inner ℝ a
          (sourceInitialAmplitudeOutputFiniteTestPostcompose tests
            (sourceInitialAmplitudeOutputL2HilbertEuclideanContinuousLinearMap e
              (initializationStandardizedOutputAmplitudeEuclideanVector n r z))),
      fun z ↦ inner ℝ b
          (sourceInitialAmplitudeOutputFiniteTestPostcompose tests
            (sourceInitialAmplitudeOutputL2HilbertEuclideanContinuousLinearMap e
              (initializationStandardizedOutputAmplitudeEuclideanVector n r z)));
      (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))] =
      inner ℝ a ((H ∘ₗ H.adjoint) b) := by
  let L : InitialAmplitudeEuclideanSpace n →L[ℝ] EuclideanSpace ℝ (Fin m) :=
    (sourceInitialAmplitudeOutputFiniteTestPostcompose tests).comp
      (sourceInitialAmplitudeOutputL2HilbertEuclideanContinuousLinearMap e)
  change cov[fun z ↦ inner ℝ a
          (L (initializationStandardizedOutputAmplitudeEuclideanVector n r z)),
      fun z ↦ inner ℝ b
          (L (initializationStandardizedOutputAmplitudeEuclideanVector n r z));
      (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))] =
      inner ℝ a (((Real.sqrt (1 / 3 : ℝ) • L).toLinearMap ∘ₗ
        (Real.sqrt (1 / 3 : ℝ) • L).toLinearMap.adjoint) b)
  rw [covariance_initializationStandardizedOutputAmplitudeEuclidean_inner_comp hn L]
  have hadjoint : (Real.sqrt (1 / 3 : ℝ) • L).toLinearMap.adjoint =
      (Real.sqrt (1 / 3 : ℝ) • ContinuousLinearMap.adjoint L).toLinearMap := by
    rw [ContinuousLinearMap.adjoint_toLinearMap]
    simp
  rw [hadjoint]
  change (1 / 3 : ℝ) * inner ℝ a (L (ContinuousLinearMap.adjoint L b)) =
    inner ℝ a (Real.sqrt (1 / 3 : ℝ) •
      L (Real.sqrt (1 / 3 : ℝ) • ContinuousLinearMap.adjoint L b))
  rw [map_smul, smul_smul, real_inner_smul_right]
  rw [Real.mul_self_sqrt (by norm_num : 0 ≤ (1 / 3 : ℝ))]

/-- A fifth singular-value margin for frozen finite residual tests gives an
explicit small-ball bound for the full affine residual, uniformly in its
deterministic offset. -/
theorem measure_sourceInitialResidualL2FiniteTestField_norm_le
    (target : RealTrigPolynomial) {m n r : ℕ} (hn : n ≠ 0)
    (e : NonAmplitudeEnvironment n r)
    (tests : Fin m → Lp ℝ 2 normalizedIntervalMeasure)
    {sigma u : ℝ} (hsigma : 0 < sigma)
    (hsingular : sigma ≤ LinearMap.singularValues
      ((Real.sqrt (1 / 3 : ℝ) •
        (sourceInitialAmplitudeOutputFiniteTestPostcompose tests).comp
          (sourceInitialAmplitudeOutputL2HilbertEuclideanContinuousLinearMap e)).toLinearMap) 4) :
    (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
      {z | ‖target.sourceInitialResidualL2FiniteTestField e tests
        (initializationStandardizedOutputAmplitudeEuclideanVector n r z)‖ ≤ u} ≤
      (ENNReal.ofReal ((√(2 * Real.pi) * sigma)⁻¹) * ENNReal.ofReal (2 * u)) ^ 5 := by
  simpa only [sourceInitialResidualL2FiniteTestField, sourceInitialResidualL2Field,
    map_add] using measure_norm_const_add_le_of_hilbertGaussian_fifthMargin
      (sourceInitialAmplitudeOutputFiniteTestPostcompose tests (initialResidualL2Offset e target))
      (hasGaussianLaw_sourceInitialAmplitudeOutputFiniteTests e tests)
      ((Real.sqrt (1 / 3 : ℝ) •
        (sourceInitialAmplitudeOutputFiniteTestPostcompose tests).comp
          (sourceInitialAmplitudeOutputL2HilbertEuclideanContinuousLinearMap e)).toLinearMap)
      (fun a b ↦ covariance_sourceInitialAmplitudeOutputFiniteTests_eq_gram hn e tests a b)
      hsigma hsingular

/-- If the selected finite tests are contractive on normalized `L²`, their
affine Gaussian small-ball estimate controls the full frozen residual norm. -/
theorem measure_sourceInitialResidualL2Field_norm_le_of_finiteTests_fifthMargin
    (target : RealTrigPolynomial) {m n r : ℕ} (hn : n ≠ 0)
    (e : NonAmplitudeEnvironment n r)
    (tests : Fin m → Lp ℝ 2 normalizedIntervalMeasure)
    (hcontractive : ∀ f : Lp ℝ 2 normalizedIntervalMeasure,
      ‖sourceInitialAmplitudeOutputFiniteTestPostcompose tests f‖ ≤ ‖f‖)
    {sigma u : ℝ} (hsigma : 0 < sigma)
    (hsingular : sigma ≤ LinearMap.singularValues
      ((Real.sqrt (1 / 3 : ℝ) •
        (sourceInitialAmplitudeOutputFiniteTestPostcompose tests).comp
          (sourceInitialAmplitudeOutputL2HilbertEuclideanContinuousLinearMap e)).toLinearMap) 4) :
    (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
      {z | ‖target.sourceInitialResidualL2Field e
        (initializationStandardizedOutputAmplitudeEuclideanVector n r z)‖ ≤ u} ≤
      (ENNReal.ofReal ((√(2 * Real.pi) * sigma)⁻¹) * ENNReal.ofReal (2 * u)) ^ 5 := by
  calc
    (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
        {z | ‖target.sourceInitialResidualL2Field e
          (initializationStandardizedOutputAmplitudeEuclideanVector n r z)‖ ≤ u} ≤
      (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
        {z | ‖target.sourceInitialResidualL2FiniteTestField e tests
          (initializationStandardizedOutputAmplitudeEuclideanVector n r z)‖ ≤ u} := by
        apply measure_mono
        intro z hz
        exact (hcontractive _).trans hz
    _ ≤ _ := target.measure_sourceInitialResidualL2FiniteTestField_norm_le
      hn e tests hsigma hsingular

/-- The contractivity certificate in the preceding residual small-ball bound
is automatic for an orthonormal finite test family. -/
theorem measure_sourceInitialResidualL2Field_norm_le_of_orthonormal_finiteTests_fifthMargin
    (target : RealTrigPolynomial) {m n r : ℕ} (hn : n ≠ 0)
    (e : NonAmplitudeEnvironment n r)
    (tests : Fin m → Lp ℝ 2 normalizedIntervalMeasure) (htests : Orthonormal ℝ tests)
    {sigma u : ℝ} (hsigma : 0 < sigma)
    (hsingular : sigma ≤ LinearMap.singularValues
      ((Real.sqrt (1 / 3 : ℝ) •
        (sourceInitialAmplitudeOutputFiniteTestPostcompose tests).comp
          (sourceInitialAmplitudeOutputL2HilbertEuclideanContinuousLinearMap e)).toLinearMap) 4) :
    (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
      {z | ‖target.sourceInitialResidualL2Field e
        (initializationStandardizedOutputAmplitudeEuclideanVector n r z)‖ ≤ u} ≤
      (ENNReal.ofReal ((√(2 * Real.pi) * sigma)⁻¹) * ENNReal.ofReal (2 * u)) ^ 5 := by
  exact target.measure_sourceInitialResidualL2Field_norm_le_of_finiteTests_fifthMargin
    hn e tests
    (norm_sourceInitialAmplitudeOutputFiniteTestPostcompose_le_of_orthonormal tests htests)
    hsigma hsingular

end RealTrigPolynomial

end

end MMNNTrain
