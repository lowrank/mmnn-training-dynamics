import MMNNTrain.Scaffold.Probability.Conditioning.ConditionalKernelTailIntegrationOnEvent
import MMNNTrain.Initialization.ProbabilityBounds.InitializationParametricConditionalLaw
import MMNNTrain.Initialization.Fields.Residual.InitializationResidualL2FiniteTestGaussian

/-!
Conditional small-ball transport through the finite Euclidean residual-test
field.  Unlike an ambient normalized-`L²` norm, this field has a finite Borel
codomain, so it isolates the measurable object the analytic construction must
actually provide.
-/

namespace MMNNTrain

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Real

noncomputable section

namespace RealTrigPolynomial

/-- The scalar norm of the finite Euclidean test analysis of the affine source
residual. -/
@[irreducible]
noncomputable def sourceInitialResidualL2FiniteTestNorm
    (target : RealTrigPolynomial) {m n r : ℕ} (e : NonAmplitudeEnvironment n r)
    (tests : Fin m → Lp ℝ 2 normalizedIntervalMeasure)
    (xi : InitialAmplitudeEuclideanSpace n) : ℝ :=
  ‖target.sourceInitialResidualL2FiniteTestField e tests xi‖

/-- Unfolding lemma for the finite residual-test norm. -/
theorem sourceInitialResidualL2FiniteTestNorm_eq
    (target : RealTrigPolynomial) {m n r : ℕ} (e : NonAmplitudeEnvironment n r)
    (tests : Fin m → Lp ℝ 2 normalizedIntervalMeasure)
    (xi : InitialAmplitudeEuclideanSpace n) :
    target.sourceInitialResidualL2FiniteTestNorm e tests xi =
      ‖target.sourceInitialResidualL2FiniteTestField e tests xi‖ := by
  with_unfolding_all rfl

/-- At initialization, the finite source residual-test norm is the norm of
the same finite tests of the literal population residual. -/
theorem sourceInitialResidualL2FiniteTestNorm_initialized_eq_residualL2
    (target : RealTrigPolynomial) {m n r : ℕ} (hn : n ≠ 0)
    (tests : Fin m → Lp ℝ 2 normalizedIntervalMeasure)
    (z : InitializationCoordinate n r → ℝ) :
    target.sourceInitialResidualL2FiniteTestNorm (nonAmplitudeEnvironmentTuple n r z) tests
      (initializationStandardizedOutputAmplitudeEuclideanVector n r z) =
      ‖sourceInitialAmplitudeOutputFiniteTestPostcompose tests
        (residualL2 (decodeInitialization z).1 (decodeInitialization z).2
          target.continuous_eval)‖ := by
  rw [sourceInitialResidualL2FiniteTestNorm_eq,
    target.sourceInitialResidualL2FiniteTestField_initialized_eq_residualL2 hn tests z]

/-- The conditional kernel of the finite residual-test norm, given the whole
non-amplitude environment. -/
noncomputable def initializationSourceInitialResidualL2FiniteTestNormConditionalKernel
    (target : RealTrigPolynomial) (m n r : ℕ)
    (tests : Fin m → Lp ℝ 2 normalizedIntervalMeasure) :
    Kernel (NonAmplitudeEnvironment n r) ℝ :=
  ((Kernel.id ×ₖ Kernel.const (NonAmplitudeEnvironment n r)
    ((initializationProbabilitySpace n r :
      Measure (InitializationCoordinate n r → ℝ)).map
      (initializationStandardizedOutputAmplitudeEuclideanVector n r))).map
    (fun ex : NonAmplitudeEnvironment n r × InitialAmplitudeEuclideanSpace n ↦
      target.sourceInitialResidualL2FiniteTestNorm ex.1 tests ex.2))

/-- A jointly measurable finite residual-test norm has its literal
environment-conditioned initialized law. -/
theorem initialization_sourceInitialResidualL2FiniteTestNorm_hasCondDistrib
    (target : RealTrigPolynomial) (m n r : ℕ)
    (tests : Fin m → Lp ℝ 2 normalizedIntervalMeasure)
    (htestMeasurable : Measurable
      (fun ex : NonAmplitudeEnvironment n r × InitialAmplitudeEuclideanSpace n ↦
        target.sourceInitialResidualL2FiniteTestNorm ex.1 tests ex.2)) :
    HasCondDistrib
      (fun z : InitializationCoordinate n r → ℝ ↦
        target.sourceInitialResidualL2FiniteTestNorm (nonAmplitudeEnvironmentTuple n r z) tests
          (initializationStandardizedOutputAmplitudeEuclideanVector n r z))
      (nonAmplitudeEnvironmentTuple n r)
      (target.initializationSourceInitialResidualL2FiniteTestNormConditionalKernel m n r tests)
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
  simpa only [initializationSourceInitialResidualL2FiniteTestNormConditionalKernel] using
    IndepFun.hasCondDistrib_parametric_map
      (initialization_standardizedOutputAmplitudeEuclideanVector_indepFun_nonAmplitudeEnvironmentTuple
        n r)
      hEnvironment hAmplitude
      (fun ex : NonAmplitudeEnvironment n r × InitialAmplitudeEuclideanSpace n ↦
        target.sourceInitialResidualL2FiniteTestNorm ex.1 tests ex.2)
      htestMeasurable

/-- A fifth singular-value margin on a measurable environment event gives a
conditional small-ball bound for the finite residual-test norm. -/
theorem measure_initialization_sourceInitialResidualL2FiniteTestNorm_le_of_on
    (target : RealTrigPolynomial) {m n r : ℕ} (hn : n ≠ 0)
    (tests : Fin m → Lp ℝ 2 normalizedIntervalMeasure)
    (E : Set (NonAmplitudeEnvironment n r)) (hE : MeasurableSet E)
    (htestMeasurable : Measurable
      (fun ex : NonAmplitudeEnvironment n r × InitialAmplitudeEuclideanSpace n ↦
        target.sourceInitialResidualL2FiniteTestNorm ex.1 tests ex.2))
    {sigma u : ℝ} (hsigma : 0 < sigma)
    (hsingular : ∀ e ∈ E, sigma ≤ LinearMap.singularValues
      ((Real.sqrt (1 / 3 : ℝ) •
        (sourceInitialAmplitudeOutputFiniteTestPostcompose tests).comp
          (sourceInitialAmplitudeOutputL2HilbertEuclideanContinuousLinearMap e)).toLinearMap) 4) :
    (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
      {z | target.sourceInitialResidualL2FiniteTestNorm
        (nonAmplitudeEnvironmentTuple n r z) tests
        (initializationStandardizedOutputAmplitudeEuclideanVector n r z) ≤ u} ≤
      (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).map
        (nonAmplitudeEnvironmentTuple n r) Eᶜ +
      (ENNReal.ofReal ((√(2 * Real.pi) * sigma)⁻¹) * ENNReal.ofReal (2 * u)) ^ 5 := by
  let μ : Measure (InitializationCoordinate n r → ℝ) := initializationProbabilitySpace n r
  let X := nonAmplitudeEnvironmentTuple n r
  let Y := fun z : InitializationCoordinate n r → ℝ ↦
    target.sourceInitialResidualL2FiniteTestNorm (X z) tests
      (initializationStandardizedOutputAmplitudeEuclideanVector n r z)
  let κ := target.initializationSourceInitialResidualL2FiniteTestNormConditionalKernel m n r tests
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
      target.initialization_sourceInitialResidualL2FiniteTestNorm_hasCondDistrib
        m n r tests htestMeasurable
  have hκdef : κ =
      target.initializationSourceInitialResidualL2FiniteTestNormConditionalKernel m n r tests := rfl
  let _ : IsMarkovKernel κ := by
    rw [hκdef, initializationSourceInitialResidualL2FiniteTestNormConditionalKernel]
    exact Kernel.IsMarkovKernel.map _ htestMeasurable
  let _ : IsSFiniteKernel κ := by
    infer_instance
  have hB : MeasurableSet B := measurableSet_Iic
  have hkernel : ∀ e ∈ E, κ e B ≤ c := by
    intro e he
    have hfixedMeasurable : Measurable
        (fun xi : InitialAmplitudeEuclideanSpace n ↦
          target.sourceInitialResidualL2FiniteTestNorm e tests xi) :=
      htestMeasurable.comp (measurable_const.prodMk measurable_id)
    change κ e B ≤ c
    rw [hκdef, initializationSourceInitialResidualL2FiniteTestNormConditionalKernel,
      Kernel.map_apply' _ htestMeasurable e hB,
      Kernel.id_prod_apply' _ e (htestMeasurable hB), Kernel.const_apply]
    change (μ.map (initializationStandardizedOutputAmplitudeEuclideanVector n r))
        ((fun xi ↦ target.sourceInitialResidualL2FiniteTestNorm e tests xi) ⁻¹' Set.Iic u) ≤ c
    rw [Measure.map_apply hAmplitude (hfixedMeasurable measurableSet_Iic)]
    simp_rw [sourceInitialResidualL2FiniteTestNorm_eq]
    change μ {z | ‖target.sourceInitialResidualL2FiniteTestField e tests
      (initializationStandardizedOutputAmplitudeEuclideanVector n r z)‖ ≤ u} ≤ c
    exact target.measure_sourceInitialResidualL2FiniteTestField_norm_le
      hn e tests hsigma (hsingular e he)
  have hmeasure :=
    HasCondDistrib.measure_preimage_le_measure_map_compl_add_of_forall_on hcond hE hB hkernel
  change μ (Y ⁻¹' Set.Iic u) ≤ μ.map X Eᶜ + c at hmeasure
  change μ {z | Y z ≤ u} ≤ μ.map X Eᶜ + c at hmeasure
  simpa only [Y, X, μ, c] using hmeasure

/-- Orthonormal finite tests transfer the finite conditional small-ball bound
to the literal initialized residual norm without ambient `L²` measurability. -/
theorem measure_initialization_residualL2_norm_le_of_on_of_orthonormal_finiteTests
    (target : RealTrigPolynomial) {m n r : ℕ} (hn : n ≠ 0)
    (tests : Fin m → Lp ℝ 2 normalizedIntervalMeasure) (htests : Orthonormal ℝ tests)
    (E : Set (NonAmplitudeEnvironment n r)) (hE : MeasurableSet E)
    (htestMeasurable : Measurable
      (fun ex : NonAmplitudeEnvironment n r × InitialAmplitudeEuclideanSpace n ↦
        target.sourceInitialResidualL2FiniteTestNorm ex.1 tests ex.2))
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
  calc
    (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
        {z | ‖residualL2 (decodeInitialization z).1 (decodeInitialization z).2
          target.continuous_eval‖ ≤ u} ≤
      (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
        {z | target.sourceInitialResidualL2FiniteTestNorm
          (nonAmplitudeEnvironmentTuple n r z) tests
          (initializationStandardizedOutputAmplitudeEuclideanVector n r z) ≤ u} := by
        apply measure_mono
        intro z hz
        change target.sourceInitialResidualL2FiniteTestNorm
          (nonAmplitudeEnvironmentTuple n r z) tests
          (initializationStandardizedOutputAmplitudeEuclideanVector n r z) ≤ u
        rw [sourceInitialResidualL2FiniteTestNorm_eq,
          target.sourceInitialResidualL2FiniteTestField_initialized_eq_residualL2 hn tests z]
        exact (norm_sourceInitialAmplitudeOutputFiniteTestPostcompose_le_of_orthonormal
          tests htests _).trans hz
    _ ≤ _ := target.measure_initialization_sourceInitialResidualL2FiniteTestNorm_le_of_on
      hn tests E hE htestMeasurable hsigma hsingular

/-- The initialized lower-residual shell at a prescribed radius. -/
def initializationResidualL2LowerShellEvent
    (target : RealTrigPolynomial) {n r : ℕ} (residualFloor : ℝ) :
    Set (InitializationCoordinate n r → ℝ) :=
  {z | residualFloor ≤ ‖residualL2 (decodeInitialization z).1 (decodeInitialization z).2
    target.continuous_eval‖}

/-- Failure of the lower-residual shell is contained in the corresponding
closed small-residual event. -/
theorem compl_initializationResidualL2LowerShellEvent_subset_norm_le
    (target : RealTrigPolynomial) {n r : ℕ} (residualFloor : ℝ) :
    (initializationResidualL2LowerShellEvent target (n := n) (r := r) residualFloor)ᶜ ⊆
      {z | ‖residualL2 (decodeInitialization z).1 (decodeInitialization z).2
        target.continuous_eval‖ ≤ residualFloor} := by
  intro z hz
  change ¬residualFloor ≤ ‖residualL2 (decodeInitialization z).1
    (decodeInitialization z).2 target.continuous_eval‖ at hz
  exact le_of_lt (lt_of_not_ge hz)

/-- The conditional finite-test bound charges failure of the literal
lower-residual shell by the same good-environment complement and fifth-power
small-ball factor. -/
theorem measure_compl_initializationResidualL2LowerShellEvent_le_of_on_of_orthonormal_finiteTests
    (target : RealTrigPolynomial) {m n r : ℕ} (hn : n ≠ 0)
    (tests : Fin m → Lp ℝ 2 normalizedIntervalMeasure) (htests : Orthonormal ℝ tests)
    (E : Set (NonAmplitudeEnvironment n r)) (hE : MeasurableSet E)
    (htestMeasurable : Measurable
      (fun ex : NonAmplitudeEnvironment n r × InitialAmplitudeEuclideanSpace n ↦
        target.sourceInitialResidualL2FiniteTestNorm ex.1 tests ex.2))
    {sigma residualFloor : ℝ} (hsigma : 0 < sigma)
    (hsingular : ∀ e ∈ E, sigma ≤ LinearMap.singularValues
      ((Real.sqrt (1 / 3 : ℝ) •
        (sourceInitialAmplitudeOutputFiniteTestPostcompose tests).comp
          (sourceInitialAmplitudeOutputL2HilbertEuclideanContinuousLinearMap e)).toLinearMap) 4) :
    (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
      (initializationResidualL2LowerShellEvent target (n := n) (r := r) residualFloor)ᶜ ≤
      (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).map
        (nonAmplitudeEnvironmentTuple n r) Eᶜ +
      (ENNReal.ofReal ((√(2 * Real.pi) * sigma)⁻¹) *
        ENNReal.ofReal (2 * residualFloor)) ^ 5 := by
  calc
    (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
        (initializationResidualL2LowerShellEvent target (n := n) (r := r) residualFloor)ᶜ ≤
      (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
        {z | ‖residualL2 (decodeInitialization z).1 (decodeInitialization z).2
          target.continuous_eval‖ ≤ residualFloor} :=
      measure_mono (target.compl_initializationResidualL2LowerShellEvent_subset_norm_le residualFloor)
    _ ≤ _ := target.measure_initialization_residualL2_norm_le_of_on_of_orthonormal_finiteTests
      hn tests htests E hE htestMeasurable (u := residualFloor) hsigma hsingular

end RealTrigPolynomial

end

end MMNNTrain
