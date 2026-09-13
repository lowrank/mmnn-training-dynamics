import MMNNTrain.InitializationTargetProjectionSourceGaussian

/-!
Finite families of scalar tests of the off-target initialized source output.
They provide a finite-dimensional Gaussian replacement for the unavailable
`Lp`-valued measurable law, suitable for the existing singular-value
small-ball machinery.
-/

namespace MMNNTrain

open MeasureTheory ProbabilityTheory

noncomputable section

namespace RealTrigPolynomial

/-- Analyze the off-target output coordinate of an amplitude Hilbert field
against a finite family of deterministic normalized-`L²` tests. -/
noncomputable def sourceInitialAmplitudeOffTargetOutputFiniteTestPostcompose
    (target : RealTrigPolynomial) {m r : ℕ}
    (tests : Fin m → Lp ℝ 2 normalizedIntervalMeasure) :
    InitialAmplitudeL2HilbertField r →L[ℝ] EuclideanSpace ℝ (Fin m) :=
  (EuclideanSpace.equiv (Fin m) ℝ).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun j =>
      target.sourceInitialAmplitudeOffTargetOutputFunctional (tests j))

/-- Each coordinate of the finite test postcomposition is the corresponding
`L²` pairing against the off-target source output. -/
theorem sourceInitialAmplitudeOffTargetOutputFiniteTestPostcompose_apply
    (target : RealTrigPolynomial) {m r : ℕ}
    (tests : Fin m → Lp ℝ 2 normalizedIntervalMeasure)
    (field : InitialAmplitudeL2HilbertField r) (j : Fin m) :
    target.sourceInitialAmplitudeOffTargetOutputFiniteTestPostcompose tests field j =
      inner ℝ (tests j) (target.sourceInitialAmplitudeOffTargetOutputPostcompose field) := by
  rfl

/-- With the complementary environment frozen, any finite family of
off-target source-output tests is jointly Gaussian. -/
theorem hasGaussianLaw_sourceInitialAmplitudeOffTargetOutputFiniteTests
    (target : RealTrigPolynomial) {m n r : ℕ} (e : NonAmplitudeEnvironment n r)
    (tests : Fin m → Lp ℝ 2 normalizedIntervalMeasure) :
    HasGaussianLaw
      (fun z => target.sourceInitialAmplitudeOffTargetOutputFiniteTestPostcompose tests
        (sourceInitialAmplitudeL2HilbertEuclideanContinuousLinearMap e
          (initializationStandardizedOutputAmplitudeEuclideanVector n r z)))
      (initializationProbabilitySpace n r) :=
  hasGaussianLaw_postcompose_sourceInitialAmplitudeL2HilbertEuclidean e
    (target.sourceInitialAmplitudeOffTargetOutputFiniteTestPostcompose tests)

/-- The finite off-target test vector has the exact scaled deterministic Gram
covariance used by finite-dimensional Gaussian small-ball estimates. -/
theorem covariance_sourceInitialAmplitudeOffTargetOutputFiniteTests_eq_gram
    (target : RealTrigPolynomial) {m n r : ℕ} (hn : n ≠ 0)
    (e : NonAmplitudeEnvironment n r)
    (tests : Fin m → Lp ℝ 2 normalizedIntervalMeasure)
    (a b : EuclideanSpace ℝ (Fin m)) :
    let H : InitialAmplitudeEuclideanSpace n →ₗ[ℝ] EuclideanSpace ℝ (Fin m) :=
      (Real.sqrt (1 / 3 : ℝ) •
        (target.sourceInitialAmplitudeOffTargetOutputFiniteTestPostcompose tests).comp
          (sourceInitialAmplitudeL2HilbertEuclideanContinuousLinearMap e)).toLinearMap
    cov[fun z => inner ℝ a
          (target.sourceInitialAmplitudeOffTargetOutputFiniteTestPostcompose tests
            (sourceInitialAmplitudeL2HilbertEuclideanContinuousLinearMap e
              (initializationStandardizedOutputAmplitudeEuclideanVector n r z))),
      fun z => inner ℝ b
          (target.sourceInitialAmplitudeOffTargetOutputFiniteTestPostcompose tests
            (sourceInitialAmplitudeL2HilbertEuclideanContinuousLinearMap e
              (initializationStandardizedOutputAmplitudeEuclideanVector n r z)));
      initializationProbabilitySpace n r] =
      inner ℝ a ((H ∘ₗ H.adjoint) b) := by
  exact covariance_postcompose_sourceInitialAmplitudeL2HilbertEuclidean_eq_gram
    hn e (target.sourceInitialAmplitudeOffTargetOutputFiniteTestPostcompose tests) a b

/-- A fifth singular-value margin for a frozen finite test family gives the
corresponding five-direction Gaussian small-ball certificate.  The theorem
does not establish that deterministic margin or a random-environment event. -/
theorem exists_orthonormal_finFive_projection_smallBall_of_sourceInitialAmplitudeOffTargetOutputFiniteTests
    (target : RealTrigPolynomial) {m n r : ℕ} (hn : n ≠ 0)
    (e : NonAmplitudeEnvironment n r)
    (tests : Fin m → Lp ℝ 2 normalizedIntervalMeasure)
    {sigma u : ℝ} (hsigma : 0 < sigma)
    (hsingular : sigma ≤ LinearMap.singularValues
      ((Real.sqrt (1 / 3 : ℝ) •
        (target.sourceInitialAmplitudeOffTargetOutputFiniteTestPostcompose tests).comp
          (sourceInitialAmplitudeL2HilbertEuclideanContinuousLinearMap e)).toLinearMap)
      4) :
    ∃ a : Fin 5 → EuclideanSpace ℝ (Fin m), Orthonormal ℝ a ∧
      (initializationProbabilitySpace n r)
        {z | ∀ i, |inner ℝ (a i)
          (target.sourceInitialAmplitudeOffTargetOutputFiniteTestPostcompose tests
            (sourceInitialAmplitudeL2HilbertEuclideanContinuousLinearMap e
              (initializationStandardizedOutputAmplitudeEuclideanVector n r z)))| ≤ u} ≤
        (ENNReal.ofReal ((√(2 * Real.pi) * sigma)⁻¹) * ENNReal.ofReal (2 * u)) ^ 5 := by
  exact exists_orthonormal_finFive_projection_smallBall_of_postcompose_sourceAmplitude
    hn e (target.sourceInitialAmplitudeOffTargetOutputFiniteTestPostcompose tests)
    hsigma hsingular

end RealTrigPolynomial

end

end MMNNTrain
