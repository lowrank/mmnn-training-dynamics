import MMNNTrain.Initialization.Fields.Residual.InitializationResidualL2FiniteTestNormConditional

/-!
Conditional transport of an externally supplied finite-test small-ball bound.

The finite residual-test norm has the existing explicit conditional kernel.
This module separates the measure-theoretic integration step from the chosen
analytic mechanism used to bound each frozen environment fiber.
-/

namespace MMNNTrain

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Real

noncomputable section

namespace RealTrigPolynomial

/-- A uniform frozen-environment bound for the measurable finite residual-test
norm integrates over any measurable environment event. -/
theorem measure_initialization_sourceInitialResidualL2FiniteTestNorm_le_of_on_of_fiber_bound
    (target : RealTrigPolynomial) {m n r : ℕ}
    (tests : Fin m → Lp ℝ 2 normalizedIntervalMeasure)
    (E : Set (NonAmplitudeEnvironment n r)) (hE : MeasurableSet E)
    (htestMeasurable : Measurable
      (fun ex : NonAmplitudeEnvironment n r × InitialAmplitudeEuclideanSpace n ↦
        target.sourceInitialResidualL2FiniteTestNorm ex.1 tests ex.2))
    {u : ℝ} (c : ℝ≥0∞)
    (hfiber : ∀ e ∈ E,
      (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
        {z | ‖target.sourceInitialResidualL2FiniteTestField e tests
          (initializationStandardizedOutputAmplitudeEuclideanVector n r z)‖ ≤ u} ≤ c) :
    (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
      {z | target.sourceInitialResidualL2FiniteTestNorm
        (nonAmplitudeEnvironmentTuple n r z) tests
        (initializationStandardizedOutputAmplitudeEuclideanVector n r z) ≤ u} ≤
      (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).map
        (nonAmplitudeEnvironmentTuple n r) Eᶜ + c := by
  let μ : Measure (InitializationCoordinate n r → ℝ) := initializationProbabilitySpace n r
  let X := nonAmplitudeEnvironmentTuple n r
  let Y := fun z : InitializationCoordinate n r → ℝ ↦
    target.sourceInitialResidualL2FiniteTestNorm (X z) tests
      (initializationStandardizedOutputAmplitudeEuclideanVector n r z)
  let κ := target.initializationSourceInitialResidualL2FiniteTestNormConditionalKernel m n r tests
  let B : Set ℝ := Set.Iic u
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
    exact hfiber e he
  have hmeasure :=
    HasCondDistrib.measure_preimage_le_measure_map_compl_add_of_forall_on hcond hE hB hkernel
  change μ (Y ⁻¹' Set.Iic u) ≤ μ.map X Eᶜ + c at hmeasure
  change μ {z | Y z ≤ u} ≤ μ.map X Eᶜ + c at hmeasure
  simpa only [Y, X, μ] using hmeasure

end RealTrigPolynomial

end

end MMNNTrain
