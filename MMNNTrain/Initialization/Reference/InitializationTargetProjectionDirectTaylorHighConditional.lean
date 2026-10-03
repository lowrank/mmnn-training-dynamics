import MMNNTrain.Scaffold.Probability.Conditioning.ConditionalKernelTailIntegrationOnEvent
import MMNNTrain.Initialization.ProbabilityBounds.InitializationParametricConditionalLaw
import MMNNTrain.Initialization.Reference.InitializationTargetProjectionDirectTaylorHighGaussian

/-!
Conditional small-ball transport for the projected direct-Taylor high sector.

The high approximation is finite-dimensional only after its environment is
frozen.  This file therefore works with its scalar norm, and makes the one
missing measurable spectral-selection assertion an explicit hypothesis.  It
then integrates the frozen fifth-singular-value estimate over a measurable
environment event, charging only that event's complement.
-/

namespace MMNNTrain

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Real

noncomputable section

namespace RealTrigPolynomial

/-- The ambient norm of the projected direct-Taylor high approximation.  A
scalar codomain avoids imposing a measurable structure on ambient `Lp`. -/
@[irreducible]
noncomputable def sourceInitialAmplitudeOffTargetOutputDirectTaylorHighNorm
    (target : RealTrigPolynomial) {n r : ℕ} (e : NonAmplitudeEnvironment n r)
    (M : ℕ) (tau : ℝ) (xi : InitialAmplitudeEuclideanSpace n) : ℝ :=
  ‖target.sourceInitialAmplitudeOffTargetOutputDirectTaylorHighApproximation e M tau xi‖

/-- Unfolding lemma for the frozen scalar high norm. -/
theorem sourceInitialAmplitudeOffTargetOutputDirectTaylorHighNorm_eq
    (target : RealTrigPolynomial) {n r : ℕ} (e : NonAmplitudeEnvironment n r)
    (M : ℕ) (tau : ℝ) (xi : InitialAmplitudeEuclideanSpace n) :
    target.sourceInitialAmplitudeOffTargetOutputDirectTaylorHighNorm e M tau xi =
      ‖target.sourceInitialAmplitudeOffTargetOutputDirectTaylorHighApproximation e M tau xi‖ := by
  with_unfolding_all rfl

/-- Freeze the scaled finite-dimensional high map so that conditional-kernel
statements do not unfold its `Lp`-valued construction during elaboration. -/
@[irreducible]
noncomputable def sourceInitialAmplitudeOffTargetOutputDirectTaylorHighScaledRangeLinearMap
    (target : RealTrigPolynomial) {n r : ℕ} (e : NonAmplitudeEnvironment n r)
    (M : ℕ) (tau : ℝ) :
    InitialAmplitudeEuclideanSpace n →ₗ[ℝ]
      (target.sourceInitialAmplitudeOffTargetOutputDirectTaylorHighApproximation e M tau).range :=
  (Real.sqrt (1 / 3 : ℝ) •
    target.sourceInitialAmplitudeOffTargetOutputDirectTaylorHighRangeApproximation
      e M tau).toLinearMap

/-- The conditional kernel of the norm of the projected direct-Taylor high
approximation, given the complete non-amplitude environment. -/
noncomputable def initializationSourceInitialAmplitudeOffTargetOutputDirectTaylorHighNormConditionalKernel
    (target : RealTrigPolynomial) (n r M : ℕ) (tau : ℝ) :
    Kernel (NonAmplitudeEnvironment n r) ℝ :=
  ((Kernel.id ×ₖ Kernel.const (NonAmplitudeEnvironment n r)
    ((initializationProbabilitySpace n r :
      Measure (InitializationCoordinate n r → ℝ)).map
      (initializationStandardizedOutputAmplitudeEuclideanVector n r))).map
    (fun ex : NonAmplitudeEnvironment n r × InitialAmplitudeEuclideanSpace n =>
      target.sourceInitialAmplitudeOffTargetOutputDirectTaylorHighNorm ex.1 M tau ex.2))

/-- A measurable dependence of the scalar high norm on the frozen environment
identifies its literal initialized conditional law. -/
theorem initialization_sourceInitialAmplitudeOffTargetOutputDirectTaylorHighNorm_hasCondDistrib
    (target : RealTrigPolynomial) (n r M : ℕ) (tau : ℝ)
    (hhighMeasurable : Measurable
      (fun ex : NonAmplitudeEnvironment n r × InitialAmplitudeEuclideanSpace n =>
        target.sourceInitialAmplitudeOffTargetOutputDirectTaylorHighNorm ex.1 M tau ex.2)) :
    HasCondDistrib
      (fun z : InitializationCoordinate n r → ℝ =>
        target.sourceInitialAmplitudeOffTargetOutputDirectTaylorHighNorm
          (nonAmplitudeEnvironmentTuple n r z) M tau
          (initializationStandardizedOutputAmplitudeEuclideanVector n r z))
      (nonAmplitudeEnvironmentTuple n r)
      (target.initializationSourceInitialAmplitudeOffTargetOutputDirectTaylorHighNormConditionalKernel
        n r M tau)
      (initializationProbabilitySpace n r :
        Measure (InitializationCoordinate n r → ℝ)) := by
  have hEnvironment : Measurable (nonAmplitudeEnvironmentTuple n r) := by
    unfold nonAmplitudeEnvironmentTuple
    exact measurable_pi_lambda _ fun j => measurable_pi_apply (j : InitializationCoordinate n r)
  have hPhysical : Measurable (initializationOutputAmplitudeVector n r) := by
    change Measurable (fun z : InitializationCoordinate n r → ℝ => fun k => z (.outputAmplitude k))
    exact measurable_pi_lambda _ fun k => measurable_pi_apply _
  have hStandardized : Measurable (initializationStandardizedOutputAmplitudeVector n r) :=
    (initialAmplitudeStandardizationContinuousLinearMap n).continuous.measurable.comp hPhysical
  have hAmplitude : Measurable (initializationStandardizedOutputAmplitudeEuclideanVector n r) :=
    (EuclideanSpace.equiv (Fin n) ℝ).symm.toContinuousLinearMap.continuous.measurable.comp
      hStandardized
  simpa only [initializationSourceInitialAmplitudeOffTargetOutputDirectTaylorHighNormConditionalKernel]
    using IndepFun.hasCondDistrib_parametric_map
      (initialization_standardizedOutputAmplitudeEuclideanVector_indepFun_nonAmplitudeEnvironmentTuple
        n r)
      hEnvironment hAmplitude
      (fun ex : NonAmplitudeEnvironment n r × InitialAmplitudeEuclideanSpace n =>
        target.sourceInitialAmplitudeOffTargetOutputDirectTaylorHighNorm ex.1 M tau ex.2)
      hhighMeasurable

/-- A fifth singular-value margin valid on a measurable environment event
integrates to the literal initialized high-norm small-ball bound, with only
the complement of that environment event charged separately. -/
theorem measure_initialization_sourceInitialAmplitudeOffTargetOutputDirectTaylorHighNorm_le_of_on
    (target : RealTrigPolynomial) {n r : ℕ} (hn : n ≠ 0) (M : ℕ) (tau : ℝ)
    (E : Set (NonAmplitudeEnvironment n r)) (hE : MeasurableSet E)
    (hhighMeasurable : Measurable
      (fun ex : NonAmplitudeEnvironment n r × InitialAmplitudeEuclideanSpace n =>
        target.sourceInitialAmplitudeOffTargetOutputDirectTaylorHighNorm ex.1 M tau ex.2))
    {sigma u : ℝ} (hsigma : 0 < sigma)
    (hsingular : ∀ e ∈ E, sigma ≤ LinearMap.singularValues
      (target.sourceInitialAmplitudeOffTargetOutputDirectTaylorHighScaledRangeLinearMap
        e M tau) 4) :
    (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
      {z | target.sourceInitialAmplitudeOffTargetOutputDirectTaylorHighNorm
        (nonAmplitudeEnvironmentTuple n r z) M tau
        (initializationStandardizedOutputAmplitudeEuclideanVector n r z) ≤ u} ≤
      (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).map
        (nonAmplitudeEnvironmentTuple n r) Eᶜ +
      (ENNReal.ofReal ((√(2 * Real.pi) * sigma)⁻¹) * ENNReal.ofReal (2 * u)) ^ 5 := by
  let μ : Measure (InitializationCoordinate n r → ℝ) := initializationProbabilitySpace n r
  let X := nonAmplitudeEnvironmentTuple n r
  let Y := fun z : InitializationCoordinate n r → ℝ =>
    target.sourceInitialAmplitudeOffTargetOutputDirectTaylorHighNorm (X z) M tau
      (initializationStandardizedOutputAmplitudeEuclideanVector n r z)
  let κ := target.initializationSourceInitialAmplitudeOffTargetOutputDirectTaylorHighNormConditionalKernel
    n r M tau
  let B : Set ℝ := Set.Iic u
  let c : ℝ≥0∞ :=
    (ENNReal.ofReal ((√(2 * Real.pi) * sigma)⁻¹) * ENNReal.ofReal (2 * u)) ^ 5
  have hAmplitude : Measurable (initializationStandardizedOutputAmplitudeEuclideanVector n r) := by
    have hPhysical : Measurable (initializationOutputAmplitudeVector n r) := by
      change Measurable (fun z : InitializationCoordinate n r → ℝ =>
        fun k => z (.outputAmplitude k))
      exact measurable_pi_lambda _ fun k => measurable_pi_apply _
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
      target.initialization_sourceInitialAmplitudeOffTargetOutputDirectTaylorHighNorm_hasCondDistrib
        n r M tau hhighMeasurable
  have hκdef : κ =
      target.initializationSourceInitialAmplitudeOffTargetOutputDirectTaylorHighNormConditionalKernel
        n r M tau := rfl
  let _ : IsMarkovKernel κ := by
    rw [hκdef,
      initializationSourceInitialAmplitudeOffTargetOutputDirectTaylorHighNormConditionalKernel]
    exact Kernel.IsMarkovKernel.map _ hhighMeasurable
  let _ : IsSFiniteKernel κ := by
    infer_instance
  have hB : MeasurableSet B := measurableSet_Iic
  have hkernel : ∀ e ∈ E, κ e B ≤ c := by
    intro e he
    have hfixedMeasurable : Measurable
        (fun xi : InitialAmplitudeEuclideanSpace n =>
          target.sourceInitialAmplitudeOffTargetOutputDirectTaylorHighNorm e M tau xi) :=
      hhighMeasurable.comp (measurable_const.prodMk measurable_id)
    change κ e B ≤ c
    rw [hκdef,
      initializationSourceInitialAmplitudeOffTargetOutputDirectTaylorHighNormConditionalKernel,
      Kernel.map_apply' _ hhighMeasurable e hB,
      Kernel.id_prod_apply' _ e (hhighMeasurable hB), Kernel.const_apply]
    change (μ.map (initializationStandardizedOutputAmplitudeEuclideanVector n r))
        ((fun xi => target.sourceInitialAmplitudeOffTargetOutputDirectTaylorHighNorm
          e M tau xi) ⁻¹' Set.Iic u) ≤ c
    rw [Measure.map_apply hAmplitude (hfixedMeasurable measurableSet_Iic)]
    have hsingularExpanded : sigma ≤ LinearMap.singularValues
        ((Real.sqrt (1 / 3 : ℝ) •
          target.sourceInitialAmplitudeOffTargetOutputDirectTaylorHighRangeApproximation
            e M tau).toLinearMap) 4 := by
      have hmargin := hsingular e he
      rw [sourceInitialAmplitudeOffTargetOutputDirectTaylorHighScaledRangeLinearMap] at hmargin
      exact hmargin
    simp_rw [sourceInitialAmplitudeOffTargetOutputDirectTaylorHighNorm_eq]
    change μ {z |
      ‖target.sourceInitialAmplitudeOffTargetOutputDirectTaylorHighApproximation e M tau
        (initializationStandardizedOutputAmplitudeEuclideanVector n r z)‖ ≤ u} ≤ c
    change (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
      {z | ‖target.sourceInitialAmplitudeOffTargetOutputDirectTaylorHighApproximation e M tau
        (initializationStandardizedOutputAmplitudeEuclideanVector n r z)‖ ≤ u} ≤
      (ENNReal.ofReal ((√(2 * Real.pi) * sigma)⁻¹) * ENNReal.ofReal (2 * u)) ^ 5
    have hsmall := target.measure_sourceInitialAmplitudeOffTargetOutputDirectTaylorHighApproximation_norm_le
      hn e M tau (sigma := sigma) (u := u) hsigma hsingularExpanded
    rw [ProbabilityMeasure.ennreal_coeFn_eq_coeFn_toMeasure] at hsmall
    exact hsmall
  have hmeasure :=
    HasCondDistrib.measure_preimage_le_measure_map_compl_add_of_forall_on hcond hE hB hkernel
  change μ (Y ⁻¹' Set.Iic u) ≤ μ.map X Eᶜ + c at hmeasure
  change μ {z | Y z ≤ u} ≤ μ.map X Eᶜ + c at hmeasure
  simpa only [Y, X, μ, c] using hmeasure

end RealTrigPolynomial

end

end MMNNTrain
