import MMNNTrain.ConditionalKernelTailIntegrationOnEvent
import MMNNTrain.InitializationParametricConditionalLaw
import MMNNTrain.InitializationResidualL2FiniteTestGaussian

/-!
Conditional small-ball transport for the affine initial residual.

The residual is an affine field of the independent standardized output
amplitudes after the non-amplitude environment is frozen.  This file records
the resulting conditional probability ledger without postulating ambient
normalized-`L²` measurability: only its scalar norm is conditioned.
-/

namespace MMNNTrain

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Real

noncomputable section

namespace RealTrigPolynomial

/-- The scalar norm of the affine standardized source residual. -/
@[irreducible]
noncomputable def sourceInitialResidualL2Norm
    (target : RealTrigPolynomial) {n r : ℕ} (e : NonAmplitudeEnvironment n r)
    (xi : InitialAmplitudeEuclideanSpace n) : ℝ :=
  ‖target.sourceInitialResidualL2Field e xi‖

/-- Unfolding lemma for the frozen scalar residual norm. -/
theorem sourceInitialResidualL2Norm_eq
    (target : RealTrigPolynomial) {n r : ℕ} (e : NonAmplitudeEnvironment n r)
    (xi : InitialAmplitudeEuclideanSpace n) :
    target.sourceInitialResidualL2Norm e xi = ‖target.sourceInitialResidualL2Field e xi‖ := by
  with_unfolding_all rfl

/-- At initialization, the scalar source residual norm is the literal
normalized population residual norm. -/
theorem sourceInitialResidualL2Norm_initialized_eq_residualL2_norm
    (target : RealTrigPolynomial) {n r : ℕ} (hn : n ≠ 0)
    (z : InitializationCoordinate n r → ℝ) :
    target.sourceInitialResidualL2Norm (nonAmplitudeEnvironmentTuple n r z)
      (initializationStandardizedOutputAmplitudeEuclideanVector n r z) =
      ‖residualL2 (decodeInitialization z).1 (decodeInitialization z).2
        target.continuous_eval‖ := by
  rw [sourceInitialResidualL2Norm_eq,
    target.sourceInitialResidualL2Field_initialized_eq_residualL2 hn z]

/-- The conditional kernel of the scalar affine residual norm, given the
complete non-amplitude environment. -/
noncomputable def initializationSourceInitialResidualL2NormConditionalKernel
    (target : RealTrigPolynomial) (n r : ℕ) :
    Kernel (NonAmplitudeEnvironment n r) ℝ :=
  ((Kernel.id ×ₖ Kernel.const (NonAmplitudeEnvironment n r)
    ((initializationProbabilitySpace n r :
      Measure (InitializationCoordinate n r → ℝ)).map
      (initializationStandardizedOutputAmplitudeEuclideanVector n r))).map
    (fun ex : NonAmplitudeEnvironment n r × InitialAmplitudeEuclideanSpace n ↦
      target.sourceInitialResidualL2Norm ex.1 ex.2))

/-- A measurable dependence of the frozen scalar residual norm identifies its
literal initialized conditional law. -/
theorem initialization_sourceInitialResidualL2Norm_hasCondDistrib
    (target : RealTrigPolynomial) (n r : ℕ)
    (hresidualMeasurable : Measurable
      (fun ex : NonAmplitudeEnvironment n r × InitialAmplitudeEuclideanSpace n ↦
        target.sourceInitialResidualL2Norm ex.1 ex.2)) :
    HasCondDistrib
      (fun z : InitializationCoordinate n r → ℝ ↦
        target.sourceInitialResidualL2Norm (nonAmplitudeEnvironmentTuple n r z)
          (initializationStandardizedOutputAmplitudeEuclideanVector n r z))
      (nonAmplitudeEnvironmentTuple n r)
      (target.initializationSourceInitialResidualL2NormConditionalKernel n r)
      (initializationProbabilitySpace n r :
        Measure (InitializationCoordinate n r → ℝ)) := by
  have hEnvironment : Measurable (nonAmplitudeEnvironmentTuple n r) := by
    unfold nonAmplitudeEnvironmentTuple
    exact measurable_pi_lambda _ fun j ↦ measurable_pi_apply (j : InitializationCoordinate n r)
  have hPhysical : Measurable (initializationOutputAmplitudeVector n r) := by
    change Measurable (fun z : InitializationCoordinate n r → ℝ ↦ fun k ↦ z (.outputAmplitude k))
    exact measurable_pi_lambda _ fun k ↦ measurable_pi_apply _
  have hStandardized : Measurable (initializationStandardizedOutputAmplitudeVector n r) :=
    (initialAmplitudeStandardizationContinuousLinearMap n).continuous.measurable.comp hPhysical
  have hAmplitude : Measurable (initializationStandardizedOutputAmplitudeEuclideanVector n r) :=
    (EuclideanSpace.equiv (Fin n) ℝ).symm.toContinuousLinearMap.continuous.measurable.comp
      hStandardized
  simpa only [initializationSourceInitialResidualL2NormConditionalKernel] using
    IndepFun.hasCondDistrib_parametric_map
      (initialization_standardizedOutputAmplitudeEuclideanVector_indepFun_nonAmplitudeEnvironmentTuple
        n r)
      hEnvironment hAmplitude
      (fun ex : NonAmplitudeEnvironment n r × InitialAmplitudeEuclideanSpace n ↦
        target.sourceInitialResidualL2Norm ex.1 ex.2)
      hresidualMeasurable

/-- A fifth singular-value margin and contractive residual tests on a
measurable environment event give an unconditional small-residual bound,
charging only the complement of that event. -/
theorem measure_initialization_sourceInitialResidualL2Norm_le_of_on
    (target : RealTrigPolynomial) {m n r : ℕ} (hn : n ≠ 0)
    (tests : Fin m → Lp ℝ 2 normalizedIntervalMeasure)
    (hcontractive : ∀ f : Lp ℝ 2 normalizedIntervalMeasure,
      ‖sourceInitialAmplitudeOutputFiniteTestPostcompose tests f‖ ≤ ‖f‖)
    (E : Set (NonAmplitudeEnvironment n r)) (hE : MeasurableSet E)
    (hresidualMeasurable : Measurable
      (fun ex : NonAmplitudeEnvironment n r × InitialAmplitudeEuclideanSpace n ↦
        target.sourceInitialResidualL2Norm ex.1 ex.2))
    {sigma u : ℝ} (hsigma : 0 < sigma)
    (hsingular : ∀ e ∈ E, sigma ≤ LinearMap.singularValues
      ((Real.sqrt (1 / 3 : ℝ) •
        (sourceInitialAmplitudeOutputFiniteTestPostcompose tests).comp
          (sourceInitialAmplitudeOutputL2HilbertEuclideanContinuousLinearMap e)).toLinearMap) 4) :
    (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
      {z | target.sourceInitialResidualL2Norm (nonAmplitudeEnvironmentTuple n r z)
        (initializationStandardizedOutputAmplitudeEuclideanVector n r z) ≤ u} ≤
      (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).map
        (nonAmplitudeEnvironmentTuple n r) Eᶜ +
      (ENNReal.ofReal ((√(2 * Real.pi) * sigma)⁻¹) * ENNReal.ofReal (2 * u)) ^ 5 := by
  let μ : Measure (InitializationCoordinate n r → ℝ) := initializationProbabilitySpace n r
  let X := nonAmplitudeEnvironmentTuple n r
  let Y := fun z : InitializationCoordinate n r → ℝ ↦
    target.sourceInitialResidualL2Norm (X z)
      (initializationStandardizedOutputAmplitudeEuclideanVector n r z)
  let κ := target.initializationSourceInitialResidualL2NormConditionalKernel n r
  let B : Set ℝ := Set.Iic u
  let c : ℝ≥0∞ :=
    (ENNReal.ofReal ((√(2 * Real.pi) * sigma)⁻¹) * ENNReal.ofReal (2 * u)) ^ 5
  have hAmplitude : Measurable (initializationStandardizedOutputAmplitudeEuclideanVector n r) := by
    have hPhysical : Measurable (initializationOutputAmplitudeVector n r) := by
      change Measurable (fun z : InitializationCoordinate n r → ℝ ↦
        fun k ↦ z (.outputAmplitude k))
      exact measurable_pi_lambda _ fun k ↦ measurable_pi_apply _
    exact (EuclideanSpace.equiv (Fin n) ℝ).symm.toContinuousLinearMap.continuous.measurable.comp
      ((initialAmplitudeStandardizationContinuousLinearMap n).continuous.measurable.comp hPhysical)
  let _ : IsProbabilityMeasure μ := by
    dsimp [μ]
    infer_instance
  let _ : IsProbabilityMeasure
      (μ.map (initializationStandardizedOutputAmplitudeEuclideanVector n r)) :=
    Measure.isProbabilityMeasure_map hAmplitude.aemeasurable
  let _ : IsProbabilityMeasure
      ((initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).map
        (initializationStandardizedOutputAmplitudeEuclideanVector n r)) :=
    Measure.isProbabilityMeasure_map hAmplitude.aemeasurable
  have hcond : HasCondDistrib Y X κ μ := by
    simpa only [Y, X, κ, μ] using
      target.initialization_sourceInitialResidualL2Norm_hasCondDistrib n r hresidualMeasurable
  have hκdef : κ = target.initializationSourceInitialResidualL2NormConditionalKernel n r := rfl
  let _ : IsMarkovKernel κ := by
    rw [hκdef, initializationSourceInitialResidualL2NormConditionalKernel]
    exact Kernel.IsMarkovKernel.map _ hresidualMeasurable
  let _ : IsSFiniteKernel κ := by
    infer_instance
  have hB : MeasurableSet B := measurableSet_Iic
  have hkernel : ∀ e ∈ E, κ e B ≤ c := by
    intro e he
    have hfixedMeasurable : Measurable
        (fun xi : InitialAmplitudeEuclideanSpace n ↦ target.sourceInitialResidualL2Norm e xi) :=
      hresidualMeasurable.comp (measurable_const.prodMk measurable_id)
    change κ e B ≤ c
    rw [hκdef, initializationSourceInitialResidualL2NormConditionalKernel,
      Kernel.map_apply' _ hresidualMeasurable e hB,
      Kernel.id_prod_apply' _ e (hresidualMeasurable hB), Kernel.const_apply]
    change (μ.map (initializationStandardizedOutputAmplitudeEuclideanVector n r))
        ((fun xi ↦ target.sourceInitialResidualL2Norm e xi) ⁻¹' Set.Iic u) ≤ c
    rw [Measure.map_apply hAmplitude (hfixedMeasurable measurableSet_Iic)]
    simp_rw [sourceInitialResidualL2Norm_eq]
    change μ {z | ‖target.sourceInitialResidualL2Field e
      (initializationStandardizedOutputAmplitudeEuclideanVector n r z)‖ ≤ u} ≤ c
    exact target.measure_sourceInitialResidualL2Field_norm_le_of_finiteTests_fifthMargin
      hn e tests hcontractive hsigma (hsingular e he)
  have hmeasure :=
    HasCondDistrib.measure_preimage_le_measure_map_compl_add_of_forall_on hcond hE hB hkernel
  change μ (Y ⁻¹' Set.Iic u) ≤ μ.map X Eᶜ + c at hmeasure
  change μ {z | Y z ≤ u} ≤ μ.map X Eᶜ + c at hmeasure
  simpa only [Y, X, μ, c] using hmeasure

/-- The conditional finite-test bound is a literal lower-residual-shell
estimate for initialized network residuals. -/
theorem measure_initialization_residualL2_norm_le_of_on
    (target : RealTrigPolynomial) {m n r : ℕ} (hn : n ≠ 0)
    (tests : Fin m → Lp ℝ 2 normalizedIntervalMeasure)
    (hcontractive : ∀ f : Lp ℝ 2 normalizedIntervalMeasure,
      ‖sourceInitialAmplitudeOutputFiniteTestPostcompose tests f‖ ≤ ‖f‖)
    (E : Set (NonAmplitudeEnvironment n r)) (hE : MeasurableSet E)
    (hresidualMeasurable : Measurable
      (fun ex : NonAmplitudeEnvironment n r × InitialAmplitudeEuclideanSpace n ↦
        target.sourceInitialResidualL2Norm ex.1 ex.2))
    {sigma u : ℝ} (hsigma : 0 < sigma)
    (hsingular : ∀ e ∈ E, sigma ≤ LinearMap.singularValues
      ((Real.sqrt (1 / 3 : ℝ) •
        (sourceInitialAmplitudeOutputFiniteTestPostcompose tests).comp
          (sourceInitialAmplitudeOutputL2HilbertEuclideanContinuousLinearMap e)).toLinearMap) 4) :
    (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
      {z | ‖residualL2 (decodeInitialization z).1 (decodeInitialization z).2
        target.continuous_eval‖ ≤ u} ≤
      (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).map
        (nonAmplitudeEnvironmentTuple n r) Eᶜ +
      (ENNReal.ofReal ((√(2 * Real.pi) * sigma)⁻¹) * ENNReal.ofReal (2 * u)) ^ 5 := by
  have hsource := target.measure_initialization_sourceInitialResidualL2Norm_le_of_on
    hn tests hcontractive E hE hresidualMeasurable (u := u) hsigma hsingular
  convert hsource using 1
  congr 1
  ext z
  change ‖residualL2 (decodeInitialization z).1 (decodeInitialization z).2
    target.continuous_eval‖ ≤ u ↔
    target.sourceInitialResidualL2Norm (nonAmplitudeEnvironmentTuple n r z)
      (initializationStandardizedOutputAmplitudeEuclideanVector n r z) ≤ u
  rw [← target.sourceInitialResidualL2Norm_initialized_eq_residualL2_norm hn z]

/-- For an orthonormal finite family, the residual lower-shell bound needs no
separate test-contraction certificate. -/
theorem measure_initialization_residualL2_norm_le_of_on_of_orthonormal
    (target : RealTrigPolynomial) {m n r : ℕ} (hn : n ≠ 0)
    (tests : Fin m → Lp ℝ 2 normalizedIntervalMeasure) (htests : Orthonormal ℝ tests)
    (E : Set (NonAmplitudeEnvironment n r)) (hE : MeasurableSet E)
    (hresidualMeasurable : Measurable
      (fun ex : NonAmplitudeEnvironment n r × InitialAmplitudeEuclideanSpace n ↦
        target.sourceInitialResidualL2Norm ex.1 ex.2))
    {sigma u : ℝ} (hsigma : 0 < sigma)
    (hsingular : ∀ e ∈ E, sigma ≤ LinearMap.singularValues
      ((Real.sqrt (1 / 3 : ℝ) •
        (sourceInitialAmplitudeOutputFiniteTestPostcompose tests).comp
          (sourceInitialAmplitudeOutputL2HilbertEuclideanContinuousLinearMap e)).toLinearMap) 4) :
    (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
      {z | ‖residualL2 (decodeInitialization z).1 (decodeInitialization z).2
        target.continuous_eval‖ ≤ u} ≤
      (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).map
        (nonAmplitudeEnvironmentTuple n r) Eᶜ +
      (ENNReal.ofReal ((√(2 * Real.pi) * sigma)⁻¹) * ENNReal.ofReal (2 * u)) ^ 5 := by
  exact target.measure_initialization_residualL2_norm_le_of_on
    hn tests
    (norm_sourceInitialAmplitudeOutputFiniteTestPostcompose_le_of_orthonormal tests htests)
    E hE hresidualMeasurable hsigma hsingular

end RealTrigPolynomial

end

end MMNNTrain
