import MMNNTrain.Initialization.Fields.FrozenTaylor.InitializationFrozenHiddenTaylorConditionalResidualSectionAffine

/-!
The affine-Gaussian representation of a fixed frozen residual section.

After the non-amplitude environment and the test section are fixed, the
literal residual-times-section field is affine in the standardized output
amplitude.  This module records that exact representation and transports the
existing finite-dimensional fifth-small-ball theorem.  A fifth singular-value
margin for the displayed deterministic finite-test map remains an explicit
analytic input; no covariance concentration or uniform-in-section result is
claimed here.
-/

namespace MMNNTrain

open MeasureTheory ProbabilityTheory

noncomputable section

/-- The finite-test image of a literal frozen residual section.  The finite codomain is what the
available Gaussian small-ball theorem requires. -/
noncomputable def frozenHiddenTaylorConditionalResidualSectionFiniteTestField
    {m n r M : ℕ} (e : NonAmplitudeEnvironment n r) (target v : ℝ → ℝ)
    (htarget : Continuous target) (hv : Continuous v)
    (tests : Fin m → Lp ℝ 2 normalizedIntervalMeasure) (xi : InitialAmplitudeEuclideanSpace n) :
    EuclideanSpace ℝ (Fin m) :=
  RealTrigPolynomial.sourceInitialAmplitudeOutputFiniteTestPostcompose tests
    (frozenHiddenTaylorConditionalResidualSectionL2 n r M e xi target v htarget hv)

/-- The finite-test field retains the exact affine decomposition of the literal residual section. -/
theorem frozenHiddenTaylorConditionalResidualSectionFiniteTestField_eq_offset_add
    {m n r M : ℕ} (hn : n ≠ 0) (e : NonAmplitudeEnvironment n r)
    (xi : InitialAmplitudeEuclideanSpace n) (target v : ℝ → ℝ)
    (htarget : Continuous target) (hv : Continuous v)
    (tests : Fin m → Lp ℝ 2 normalizedIntervalMeasure) :
    frozenHiddenTaylorConditionalResidualSectionFiniteTestField (M := M) e target v htarget hv
      tests xi =
      frozenHiddenTaylorConditionalResidualSectionFiniteTestField (M := M) e target v htarget hv
        tests 0 +
        RealTrigPolynomial.sourceInitialAmplitudeOutputFiniteTestPostcompose tests
          (frozenHiddenTaylorConditionalResidualSectionAmplitudeLinearMap n r M e v hv xi) := by
  unfold frozenHiddenTaylorConditionalResidualSectionFiniteTestField
  rw [frozenHiddenTaylorConditionalResidualSectionL2_eq_offset_add_amplitudeLinearMap
    hn e xi target v htarget hv, map_add]

/-- Fixed finite tests of the amplitude-linear frozen residual section are jointly Gaussian. -/
theorem hasGaussianLaw_frozenHiddenTaylorConditionalResidualSectionFiniteTests
    {m n r M : ℕ} (e : NonAmplitudeEnvironment n r) (v : ℝ → ℝ) (hv : Continuous v)
    (tests : Fin m → Lp ℝ 2 normalizedIntervalMeasure) :
    HasGaussianLaw
      (fun z ↦ RealTrigPolynomial.sourceInitialAmplitudeOutputFiniteTestPostcompose tests
        (frozenHiddenTaylorConditionalResidualSectionAmplitudeLinearMap n r M e v hv
          (initializationStandardizedOutputAmplitudeEuclideanVector n r z)))
      (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)) := by
  exact (initialization_standardizedOutputAmplitudeEuclideanVector_hasGaussianLaw n r).map_fun
    (RealTrigPolynomial.sourceInitialAmplitudeOutputFiniteTestPostcompose tests |>.comp
      (frozenHiddenTaylorConditionalResidualSectionAmplitudeLinearMap n r M e v hv))

/-- The covariance of the finite-test frozen residual section is the rescaled Gram operator of
its displayed deterministic amplitude-linear map. -/
theorem covariance_frozenHiddenTaylorConditionalResidualSectionFiniteTests_eq_gram
    {m n r M : ℕ} (hn : n ≠ 0) (e : NonAmplitudeEnvironment n r)
    (v : ℝ → ℝ) (hv : Continuous v) (tests : Fin m → Lp ℝ 2 normalizedIntervalMeasure)
    (a b : EuclideanSpace ℝ (Fin m)) :
    let H : InitialAmplitudeEuclideanSpace n →ₗ[ℝ] EuclideanSpace ℝ (Fin m) :=
      (Real.sqrt (1 / 3 : ℝ) •
        (RealTrigPolynomial.sourceInitialAmplitudeOutputFiniteTestPostcompose tests).comp
          (frozenHiddenTaylorConditionalResidualSectionAmplitudeLinearMap n r M e v hv)).toLinearMap
    cov[fun z ↦ inner ℝ a
          (RealTrigPolynomial.sourceInitialAmplitudeOutputFiniteTestPostcompose tests
            (frozenHiddenTaylorConditionalResidualSectionAmplitudeLinearMap n r M e v hv
              (initializationStandardizedOutputAmplitudeEuclideanVector n r z))),
      fun z ↦ inner ℝ b
          (RealTrigPolynomial.sourceInitialAmplitudeOutputFiniteTestPostcompose tests
            (frozenHiddenTaylorConditionalResidualSectionAmplitudeLinearMap n r M e v hv
              (initializationStandardizedOutputAmplitudeEuclideanVector n r z)));
      (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))] =
      inner ℝ a ((H ∘ₗ H.adjoint) b) := by
  let L : InitialAmplitudeEuclideanSpace n →L[ℝ] EuclideanSpace ℝ (Fin m) :=
    (RealTrigPolynomial.sourceInitialAmplitudeOutputFiniteTestPostcompose tests).comp
      (frozenHiddenTaylorConditionalResidualSectionAmplitudeLinearMap n r M e v hv)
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

/-- A fifth singular-value margin for frozen finite residual tests gives a fifth-power small
ball bound for the literal, affine frozen residual section. -/
theorem measure_frozenHiddenTaylorConditionalResidualSectionFiniteTestField_norm_le
    {m n r M : ℕ} (hn : n ≠ 0) (e : NonAmplitudeEnvironment n r)
    (target v : ℝ → ℝ) (htarget : Continuous target) (hv : Continuous v)
    (tests : Fin m → Lp ℝ 2 normalizedIntervalMeasure) {sigma u : ℝ} (hsigma : 0 < sigma)
    (hsingular : sigma ≤ LinearMap.singularValues
      ((Real.sqrt (1 / 3 : ℝ) •
        (RealTrigPolynomial.sourceInitialAmplitudeOutputFiniteTestPostcompose tests).comp
          (frozenHiddenTaylorConditionalResidualSectionAmplitudeLinearMap n r M e v
            hv)).toLinearMap) 4) :
    (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
      {z | ‖frozenHiddenTaylorConditionalResidualSectionFiniteTestField (M := M) e target v
        htarget hv tests (initializationStandardizedOutputAmplitudeEuclideanVector n r z)‖ ≤ u} ≤
      (ENNReal.ofReal ((√(2 * Real.pi) * sigma)⁻¹) * ENNReal.ofReal (2 * u)) ^ 5 := by
  let L := (RealTrigPolynomial.sourceInitialAmplitudeOutputFiniteTestPostcompose tests).comp
    (frozenHiddenTaylorConditionalResidualSectionAmplitudeLinearMap n r M e v hv)
  have hfield (z : InitializationCoordinate n r → ℝ) :
      frozenHiddenTaylorConditionalResidualSectionFiniteTestField (M := M) e target v htarget hv
        tests (initializationStandardizedOutputAmplitudeEuclideanVector n r z) =
        frozenHiddenTaylorConditionalResidualSectionFiniteTestField (M := M) e target v htarget hv
          tests 0 +
          L (initializationStandardizedOutputAmplitudeEuclideanVector n r z) := by
    simpa only [L, ContinuousLinearMap.comp_apply] using
      frozenHiddenTaylorConditionalResidualSectionFiniteTestField_eq_offset_add hn e
        (initializationStandardizedOutputAmplitudeEuclideanVector n r z) target v htarget hv tests
  rw [show {z | ‖frozenHiddenTaylorConditionalResidualSectionFiniteTestField (M := M) e target v
      htarget hv tests (initializationStandardizedOutputAmplitudeEuclideanVector n r z)‖ ≤ u} =
      {z | ‖frozenHiddenTaylorConditionalResidualSectionFiniteTestField (M := M) e target v
        htarget hv tests 0 +
        L (initializationStandardizedOutputAmplitudeEuclideanVector n r z)‖ ≤ u} by
      ext z
      change ‖frozenHiddenTaylorConditionalResidualSectionFiniteTestField (M := M) e target v
        htarget hv tests (initializationStandardizedOutputAmplitudeEuclideanVector n r z)‖ ≤ u ↔
        ‖frozenHiddenTaylorConditionalResidualSectionFiniteTestField (M := M) e target v
          htarget hv tests 0 +
            L (initializationStandardizedOutputAmplitudeEuclideanVector n r z)‖ ≤ u
      rw [hfield z]]
  exact measure_norm_const_add_le_of_hilbertGaussian_fifthMargin
    (frozenHiddenTaylorConditionalResidualSectionFiniteTestField (M := M) e target v
      htarget hv tests 0)
    (by
      simpa only [L, ContinuousLinearMap.comp_apply] using
        hasGaussianLaw_frozenHiddenTaylorConditionalResidualSectionFiniteTests e v hv tests)
    ((Real.sqrt (1 / 3 : ℝ) • L).toLinearMap)
    (by
      intro a b
      simpa only [L, ContinuousLinearMap.comp_apply] using
        covariance_frozenHiddenTaylorConditionalResidualSectionFiniteTests_eq_gram
          hn e v hv tests a b)
    hsigma (by simpa only [L] using hsingular)

/-- Contractive finite tests transfer the fifth-power small ball from the tests to the full
literal frozen residual section. -/
theorem measure_frozenHiddenTaylorConditionalResidualSectionL2_norm_le_of_finiteTests_fifthMargin
    {m n r M : ℕ} (hn : n ≠ 0) (e : NonAmplitudeEnvironment n r)
    (target v : ℝ → ℝ) (htarget : Continuous target) (hv : Continuous v)
    (tests : Fin m → Lp ℝ 2 normalizedIntervalMeasure)
    (hcontractive : ∀ f : Lp ℝ 2 normalizedIntervalMeasure,
      ‖RealTrigPolynomial.sourceInitialAmplitudeOutputFiniteTestPostcompose tests f‖ ≤ ‖f‖)
    {sigma u : ℝ} (hsigma : 0 < sigma)
    (hsingular : sigma ≤ LinearMap.singularValues
      ((Real.sqrt (1 / 3 : ℝ) •
        (RealTrigPolynomial.sourceInitialAmplitudeOutputFiniteTestPostcompose tests).comp
          (frozenHiddenTaylorConditionalResidualSectionAmplitudeLinearMap n r M e v
            hv)).toLinearMap) 4) :
    (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
      {z | ‖frozenHiddenTaylorConditionalResidualSectionL2 n r M e
        (initializationStandardizedOutputAmplitudeEuclideanVector n r z) target v htarget hv‖ ≤
          u} ≤
      (ENNReal.ofReal ((√(2 * Real.pi) * sigma)⁻¹) * ENNReal.ofReal (2 * u)) ^ 5 := by
  calc
    (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
        {z | ‖frozenHiddenTaylorConditionalResidualSectionL2 n r M e
          (initializationStandardizedOutputAmplitudeEuclideanVector n r z) target v htarget hv‖ ≤
            u} ≤
      (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
        {z | ‖frozenHiddenTaylorConditionalResidualSectionFiniteTestField (M := M) e target v
          htarget hv tests
            (initializationStandardizedOutputAmplitudeEuclideanVector n r z)‖ ≤ u} := by
        apply measure_mono
        intro z hz
        exact (hcontractive _).trans hz
    _ ≤ _ := measure_frozenHiddenTaylorConditionalResidualSectionFiniteTestField_norm_le
      hn e target v htarget hv tests hsigma hsingular

/-- Orthonormal finite tests provide the contractivity certificate automatically. -/
theorem measure_frozenHiddenTaylorConditionalResidualSectionL2_norm_le_of_orthonormal_finiteTests
    {m n r M : ℕ} (hn : n ≠ 0) (e : NonAmplitudeEnvironment n r)
    (target v : ℝ → ℝ) (htarget : Continuous target) (hv : Continuous v)
    (tests : Fin m → Lp ℝ 2 normalizedIntervalMeasure) (htests : Orthonormal ℝ tests)
    {sigma u : ℝ} (hsigma : 0 < sigma)
    (hsingular : sigma ≤ LinearMap.singularValues
      ((Real.sqrt (1 / 3 : ℝ) •
        (RealTrigPolynomial.sourceInitialAmplitudeOutputFiniteTestPostcompose tests).comp
          (frozenHiddenTaylorConditionalResidualSectionAmplitudeLinearMap n r M e v
            hv)).toLinearMap) 4) :
    (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
      {z | ‖frozenHiddenTaylorConditionalResidualSectionL2 n r M e
        (initializationStandardizedOutputAmplitudeEuclideanVector n r z) target v htarget hv‖ ≤ u} ≤
      (ENNReal.ofReal ((√(2 * Real.pi) * sigma)⁻¹) * ENNReal.ofReal (2 * u)) ^ 5 := by
  exact measure_frozenHiddenTaylorConditionalResidualSectionL2_norm_le_of_finiteTests_fifthMargin
    hn e target v htarget hv tests
    (RealTrigPolynomial.norm_sourceInitialAmplitudeOutputFiniteTestPostcompose_le_of_orthonormal
      tests htests)
    hsigma hsingular

/-- For a fixed environment and section, the literal residual section is continuous in the
standardized Euclidean amplitude. -/
theorem continuous_frozenHiddenTaylorConditionalResidualSectionL2
    {n r M : ℕ} (hn : n ≠ 0) (e : NonAmplitudeEnvironment n r)
    (target v : ℝ → ℝ) (htarget : Continuous target) (hv : Continuous v) :
    Continuous (fun xi : InitialAmplitudeEuclideanSpace n ↦
      frozenHiddenTaylorConditionalResidualSectionL2 n r M e xi target v htarget hv) := by
  have hfield : (fun xi : InitialAmplitudeEuclideanSpace n ↦
      frozenHiddenTaylorConditionalResidualSectionL2 n r M e xi target v htarget hv) =
      fun xi ↦ frozenHiddenTaylorConditionalResidualSectionL2 n r M e 0 target v htarget hv +
        frozenHiddenTaylorConditionalResidualSectionAmplitudeLinearMap n r M e v hv xi := by
    funext xi
    exact frozenHiddenTaylorConditionalResidualSectionL2_eq_offset_add_amplitudeLinearMap
      hn e xi target v htarget hv
  rw [hfield]
  exact continuous_const.add
    (frozenHiddenTaylorConditionalResidualSectionAmplitudeLinearMap n r M e v hv).continuous

/-- The frozen residual-section norm sublevel is Borel in its Euclidean amplitude coordinate. -/
theorem measurableSet_frozenHiddenTaylorConditionalResidualSectionL2_norm_le
    {n r M : ℕ} (hn : n ≠ 0) (e : NonAmplitudeEnvironment n r)
    (target v : ℝ → ℝ) (htarget : Continuous target) (hv : Continuous v) (u : ℝ) :
    MeasurableSet {xi | ‖frozenHiddenTaylorConditionalResidualSectionL2 n r M e xi
      target v htarget hv‖ ≤ u} := by
  have hcontinuous := continuous_frozenHiddenTaylorConditionalResidualSectionL2 (M := M)
    hn e target v htarget hv
  have hmeas : Measurable (fun xi : InitialAmplitudeEuclideanSpace n ↦
      ‖frozenHiddenTaylorConditionalResidualSectionL2 n r M e xi target v htarget hv‖) :=
    hcontinuous.norm.measurable
  exact measurableSet_le hmeas measurable_const

/-- The finite-test fifth-small-ball bound holds for the exact push-forward standardized
amplitude law used by conditional tail transport. -/
theorem measure_map_frozenHiddenTaylorConditionalResidualSectionL2_norm_le_of_finiteTests
    {m n r M : ℕ} (hn : n ≠ 0) (e : NonAmplitudeEnvironment n r)
    (target v : ℝ → ℝ) (htarget : Continuous target) (hv : Continuous v)
    (tests : Fin m → Lp ℝ 2 normalizedIntervalMeasure)
    (hcontractive : ∀ f : Lp ℝ 2 normalizedIntervalMeasure,
      ‖RealTrigPolynomial.sourceInitialAmplitudeOutputFiniteTestPostcompose tests f‖ ≤ ‖f‖)
    {sigma u : ℝ} (hsigma : 0 < sigma)
    (hsingular : sigma ≤ LinearMap.singularValues
      ((Real.sqrt (1 / 3 : ℝ) •
        (RealTrigPolynomial.sourceInitialAmplitudeOutputFiniteTestPostcompose tests).comp
          (frozenHiddenTaylorConditionalResidualSectionAmplitudeLinearMap n r M e v
            hv)).toLinearMap) 4) :
    ((initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).map
      (initializationStandardizedOutputAmplitudeEuclideanVector n r))
      {xi | ‖frozenHiddenTaylorConditionalResidualSectionL2 n r M e xi target v htarget hv‖ ≤
        u} ≤
      (ENNReal.ofReal ((√(2 * Real.pi) * sigma)⁻¹) * ENNReal.ofReal (2 * u)) ^ 5 := by
  have hamp : Measurable (initializationStandardizedOutputAmplitudeEuclideanVector n r) := by
    have hphysical : Measurable (initializationOutputAmplitudeVector n r) := by
      change Measurable (fun z : InitializationCoordinate n r → ℝ ↦
        fun k ↦ z (.outputAmplitude k))
      exact measurable_pi_lambda _ fun k ↦ measurable_pi_apply _
    exact (EuclideanSpace.equiv (Fin n) ℝ).symm.toContinuousLinearMap.continuous.measurable.comp
      ((initialAmplitudeStandardizationContinuousLinearMap n).continuous.measurable.comp hphysical)
  rw [Measure.map_apply hamp
    (measurableSet_frozenHiddenTaylorConditionalResidualSectionL2_norm_le
      hn e target v htarget hv u)]
  exact measure_frozenHiddenTaylorConditionalResidualSectionL2_norm_le_of_finiteTests_fifthMargin
    hn e target v htarget hv tests hcontractive hsigma hsingular

/-- The exact push-forward conditional-amplitude law now has the two-charge energy tail needed
by the compactified-chord conditional transport. -/
theorem measure_map_frozenHiddenTaylorConditionalCoefficientEnergy_le_of_covariance_lower
    {m n r M : ℕ} (hn : n ≠ 0) (e : NonAmplitudeEnvironment n r)
    (target v : ℝ → ℝ) (htarget : Continuous target) (hv : Continuous v)
    (G : Set (InitialAmplitudeEuclideanSpace n)) (kappa u : ℝ)
    (hkappa : 0 < kappa) (hu : 0 ≤ u)
    (hlower : ∀ xi ∈ G,
      kappa * ‖frozenHiddenTaylorConditionalResidualSectionL2 n r M e xi target v htarget hv‖ ^ 2 ≤
        inner ℝ (frozenHiddenTaylorConditionalStandardizedCosineCovariance n r M e xi
          (frozenHiddenTaylorConditionalResidualSectionL2 n r M e xi target v htarget hv))
          (frozenHiddenTaylorConditionalResidualSectionL2 n r M e xi target v htarget hv))
    (tests : Fin m → Lp ℝ 2 normalizedIntervalMeasure)
    (hcontractive : ∀ f : Lp ℝ 2 normalizedIntervalMeasure,
      ‖RealTrigPolynomial.sourceInitialAmplitudeOutputFiniteTestPostcompose tests f‖ ≤ ‖f‖)
    {sigma : ℝ} (hsigma : 0 < sigma)
    (hsingular : sigma ≤ LinearMap.singularValues
      ((Real.sqrt (1 / 3 : ℝ) •
        (RealTrigPolynomial.sourceInitialAmplitudeOutputFiniteTestPostcompose tests).comp
          (frozenHiddenTaylorConditionalResidualSectionAmplitudeLinearMap n r M e v
            hv)).toLinearMap) 4) :
    ((initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).map
      (initializationStandardizedOutputAmplitudeEuclideanVector n r))
      {xi | frozenHiddenTaylorConditionalCoefficientEnergy n r M e
        (physicalInitialAmplitudeOfEuclidean xi) target v ≤ kappa * u ^ 2} ≤
      ((initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).map
        (initializationStandardizedOutputAmplitudeEuclideanVector n r)) Gᶜ +
        (ENNReal.ofReal ((√(2 * Real.pi) * sigma)⁻¹) * ENNReal.ofReal (2 * u)) ^ 5 := by
  have hsublevel : {xi | kappa * ‖frozenHiddenTaylorConditionalResidualSectionL2 n r M e xi
      target v htarget hv‖ ^ 2 ≤ kappa * u ^ 2} ⊆
      {xi | ‖frozenHiddenTaylorConditionalResidualSectionL2 n r M e xi target v htarget hv‖ ≤
        u} := by
    intro xi hxi
    apply (sq_le_sq₀ (norm_nonneg _) hu).mp
    exact le_of_mul_le_mul_left hxi hkappa
  calc
    ((initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).map
        (initializationStandardizedOutputAmplitudeEuclideanVector n r))
        {xi | frozenHiddenTaylorConditionalCoefficientEnergy n r M e
          (physicalInitialAmplitudeOfEuclidean xi) target v ≤ kappa * u ^ 2} ≤
      ((initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).map
          (initializationStandardizedOutputAmplitudeEuclideanVector n r)) Gᶜ +
        ((initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).map
          (initializationStandardizedOutputAmplitudeEuclideanVector n r))
          {xi | kappa * ‖frozenHiddenTaylorConditionalResidualSectionL2 n r M e xi
            target v htarget hv‖ ^ 2 ≤ kappa * u ^ 2} :=
      measure_frozenHiddenTaylorConditionalCoefficientEnergy_le_of_residual_norm_sq_lower_on
        hn e target v htarget hv _ G kappa hlower
    _ ≤ ((initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).map
          (initializationStandardizedOutputAmplitudeEuclideanVector n r)) Gᶜ +
        ((initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).map
          (initializationStandardizedOutputAmplitudeEuclideanVector n r))
          {xi | ‖frozenHiddenTaylorConditionalResidualSectionL2 n r M e xi target v htarget hv‖ ≤
            u} :=
      add_le_add_right (measure_mono hsublevel) _
    _ ≤ _ := add_le_add_right
      (measure_map_frozenHiddenTaylorConditionalResidualSectionL2_norm_le_of_finiteTests
        hn e target v htarget hv tests hcontractive hsigma hsingular) _

end

end MMNNTrain
