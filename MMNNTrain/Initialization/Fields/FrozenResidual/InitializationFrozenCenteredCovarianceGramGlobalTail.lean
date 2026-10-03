import MMNNTrain.Initialization.Fields.FrozenResidual.InitializationFrozenCenteredCovarianceGramEnergy
import MMNNTrain.Initialization.Fields.FrozenResidual.InitializationFrozenResidualCompactifiedChordAmplitudeCovarianceAdapter
import MMNNTrain.Initialization.Conditioning.Amplitudes.InitializationAmplitudeConditionalLaw
import MMNNTrain.Scaffold.Probability.Conditioning.ConditionalKernelTailIntegrationOnEvent

/-!
# A jointly measurable global covariance-good event

The basis-free Gram formula makes the finite-rank centered-covariance
failure event jointly measurable in the non-amplitude environment and the
standardized output amplitude. Its fibre is the previously bounded
coordinate-energy event, so conditional independence transfers the same
dimension-free Markov charge to full initialization.
-/

namespace MMNNTrain

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Real

noncomputable section

/-- The jointly measurable basis-free centered-covariance bad event. -/
def frozenHiddenTaylorConditionalCenteredCosineGramBadEvent
    (n r M : ℕ) (radius : ℝ) :
    Set (NonAmplitudeEnvironment n r × InitialAmplitudeEuclideanSpace n) :=
  {ex | radius ^ 2 < frozenHiddenTaylorConditionalCenteredCosineGramEnergy
    n r M ex.1 ex.2}

theorem measurableSet_frozenHiddenTaylorConditionalCenteredCosineGramBadEvent
    (n r M : ℕ) (radius : ℝ) :
    MeasurableSet (frozenHiddenTaylorConditionalCenteredCosineGramBadEvent
      n r M radius) := by
  exact measurableSet_lt measurable_const
    measurable_uncurry_frozenHiddenTaylorConditionalCenteredCosineGramEnergy

/-- On every fixed non-amplitude fibre, the Gram bad event is exactly the
coordinate-energy good-event complement. -/
theorem frozenHiddenTaylorConditionalCenteredCosineGramBadEvent_fiber_eq
    {n r M : ℕ} (hn : n ≠ 0) (e : NonAmplitudeEnvironment n r) (radius : ℝ) :
    Prod.mk e ⁻¹' frozenHiddenTaylorConditionalCenteredCosineGramBadEvent n r M radius =
      (frozenResidualCompactifiedChordAmplitudeCovarianceGoodEvent n r M radius e)ᶜ := by
  let _ : FiniteDimensional ℝ
      (frozenHiddenTaylorCosineFeatureSpan n r M
        (outerWeightMatrixEnvironmentTuple n r (nonAmplitudeEnvironmentLift n r e))
        (initializationOuterWeightMatrix n r (nonAmplitudeEnvironmentLift n r e))) :=
    finiteDimensional_frozenHiddenTaylorCosineFeatureSpan n r M
      (outerWeightMatrixEnvironmentTuple n r (nonAmplitudeEnvironmentLift n r e))
      (initializationOuterWeightMatrix n r (nonAmplitudeEnvironmentLift n r e))
  ext xi
  change radius ^ 2 < frozenHiddenTaylorConditionalCenteredCosineGramEnergy n r M e xi ↔
    ¬ xi ∈ frozenResidualCompactifiedChordAmplitudeCovarianceGoodEvent n r M radius e
  rw [frozenHiddenTaylorConditionalCenteredCosineGramEnergy_eq_coordinateEnergy hn e xi]
  change radius ^ 2 < frozenHiddenTaylorConditionalCenteredCosineCoordinateEnergy
    n r M e xi ↔
      ¬ frozenHiddenTaylorConditionalCenteredCosineCoordinateEnergy n r M e xi ≤ radius ^ 2
  exact lt_iff_not_ge

/-- The same width-decaying Markov charge holds globally for the measurable
Gram event, without choosing a jointly measurable basis. -/
theorem measure_frozenHiddenTaylorConditionalCenteredCosineGramBadEvent_le
    {n r M : ℕ} (hn : n ≠ 0) {radius : ℝ} (hradius : 0 < radius) :
    (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
      {z | (nonAmplitudeEnvironmentTuple n r z,
        initializationStandardizedOutputAmplitudeEuclideanVector n r z) ∈
          frozenHiddenTaylorConditionalCenteredCosineGramBadEvent n r M radius} ≤
      ENNReal.ofReal (((2 / 9 : ℝ) * (n : ℝ)⁻¹) / radius ^ 2) := by
  let μ : Measure (InitializationCoordinate n r → ℝ) := initializationProbabilitySpace n r
  let X := nonAmplitudeEnvironmentTuple n r
  let Y := initializationStandardizedOutputAmplitudeEuclideanVector n r
  let E := frozenHiddenTaylorConditionalCenteredCosineGramBadEvent n r M radius
  have hE : MeasurableSet E :=
    measurableSet_frozenHiddenTaylorConditionalCenteredCosineGramBadEvent n r M radius
  have hfiber (e : NonAmplitudeEnvironment n r) :
      (Kernel.const (NonAmplitudeEnvironment n r) (μ.map Y)) e
        (Prod.mk e ⁻¹' E) ≤
        ENNReal.ofReal (((2 / 9 : ℝ) * (n : ℝ)⁻¹) / radius ^ 2) := by
    let _ : FiniteDimensional ℝ
        (frozenHiddenTaylorCosineFeatureSpan n r M
          (outerWeightMatrixEnvironmentTuple n r (nonAmplitudeEnvironmentLift n r e))
          (initializationOuterWeightMatrix n r (nonAmplitudeEnvironmentLift n r e))) :=
      finiteDimensional_frozenHiddenTaylorCosineFeatureSpan n r M
        (outerWeightMatrixEnvironmentTuple n r (nonAmplitudeEnvironmentLift n r e))
        (initializationOuterWeightMatrix n r (nonAmplitudeEnvironmentLift n r e))
    change μ.map Y (Prod.mk e ⁻¹' E) ≤ _
    rw [frozenHiddenTaylorConditionalCenteredCosineGramBadEvent_fiber_eq hn e radius]
    rw [← ofReal_measureReal]
    exact ENNReal.ofReal_le_ofReal
      (measureReal_frozenHiddenTaylorConditionalCenteredCosineCoordinateGoodEvent_compl_le
        n r M hn e hradius)
  have hκ : ∀ᵐ e ∂μ.map X, e ∈ Set.univ →
      (Kernel.const (NonAmplitudeEnvironment n r) (μ.map Y)) e
        (Prod.mk e ⁻¹' E) ≤
        ENNReal.ofReal (((2 / 9 : ℝ) * (n : ℝ)⁻¹) / radius ^ 2) :=
    Filter.Eventually.of_forall (fun e _ ↦ hfiber e)
  have hglobal :=
    HasCondDistrib.measure_preimage_pair_le_measure_map_compl_add_of_ae_on
      (initialization_standardizedOutputAmplitudeEuclideanVector_hasCondDistrib n r)
      MeasurableSet.univ hE hκ
  simpa only [μ, X, Y, E, Set.compl_univ, measure_empty, zero_add,
    Set.mem_ofPred_eq] using hglobal

/-- In the exact event used by the coefficient-energy bridge, the global
covariance-failure charge is the same `2/(9 n radius²)` Markov bound. -/
theorem measure_frozenResidualCompactifiedChordAmplitudeCovarianceGoodEvent_failure_le
    {n r M : ℕ} (hn : n ≠ 0) {radius : ℝ} (hradius : 0 < radius) :
    (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
      {z | initializationStandardizedOutputAmplitudeEuclideanVector n r z ∉
        frozenResidualCompactifiedChordAmplitudeCovarianceGoodEvent n r M radius
          (nonAmplitudeEnvironmentTuple n r z)} ≤
      ENNReal.ofReal (((2 / 9 : ℝ) * (n : ℝ)⁻¹) / radius ^ 2) := by
  have hevent :
      {z : InitializationCoordinate n r → ℝ |
        initializationStandardizedOutputAmplitudeEuclideanVector n r z ∉
          frozenResidualCompactifiedChordAmplitudeCovarianceGoodEvent n r M radius
            (nonAmplitudeEnvironmentTuple n r z)} =
      {z | (nonAmplitudeEnvironmentTuple n r z,
        initializationStandardizedOutputAmplitudeEuclideanVector n r z) ∈
          frozenHiddenTaylorConditionalCenteredCosineGramBadEvent n r M radius} := by
    ext z
    simpa only [Set.mem_compl_iff, Set.mem_preimage, Set.mem_ofPred_eq] using
      (Set.ext_iff.mp (frozenHiddenTaylorConditionalCenteredCosineGramBadEvent_fiber_eq
        hn (nonAmplitudeEnvironmentTuple n r z) radius)
          (initializationStandardizedOutputAmplitudeEuclideanVector n r z)).symm
  rw [hevent]
  exact measure_frozenHiddenTaylorConditionalCenteredCosineGramBadEvent_le hn hradius

end

end MMNNTrain
