import MMNNTrain.Initialization.Fields.FrozenResidual.InitializationFrozenReferenceCosineCompactifiedFieldMeasurability
import MMNNTrain.Initialization.Fields.AdaptedGrids.InitializationKernelAdaptedChordScheduledGoodEnvironment
import MMNNTrain.Initialization.Conditioning.Amplitudes.InitializationAmplitudeConditionalLaw
import MMNNTrain.Scaffold.Probability.Conditioning.ConditionalKernelTailIntegrationOnEvent

/-!
# Conditional-law transport for a finite chord net

The exposed non-amplitude environment can select the weighted field, while the
standardized amplitude retains its unconditional Gaussian law. A measurable
finite endpoint net is enough to transport the fixed-fiber uniform estimate.
-/

namespace MMNNTrain

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Real

noncomputable section

/-- A finite endpoint net has the fixed-fiber cubic small-ball bound on the
scheduled measurable good-environment event. -/
theorem measure_map_frozenReferenceCosineCompactifiedField_finiteNet_le_of_goodEnvironment
    {n r M N : ℕ} (hn : n ≠ 0) (hN : 0 < N)
    (target : RealTrigPolynomial) (nodes : Finset CompactifiedChordEndpoint)
    {delta sigma B D u : ℝ}
    (hdelta : 0 < delta) (hmesh : 1600 / (N : ℝ) ≤ delta / 2)
    (hsigma : 0 < sigma) (hsigmaSq : sigma ^ 2 ≤ (delta / 2) / 5 ^ 4)
    (hB : 0 ≤ B) (hD : 0 ≤ D) (hlog : 1 < Real.log (n : ℝ))
    (hu : 0 < u)
    (huR : u ≤ B + target.coefficientSum + frozenResidualNormLogarithmicRadius n D) :
    (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
      {z | ∃ p ∈ nodes,
        ‖frozenReferenceCosineCompactifiedField n r M (nonAmplitudeEnvironmentTuple n r z)
          target (initializationStandardizedOutputAmplitudeEuclideanVector n r z) p‖ ≤ u} ≤
      ((initializationProbabilitySpace n r :
          Measure (InitializationCoordinate n r → ℝ)).map
        (nonAmplitudeEnvironmentTuple n r))
        (scheduledAdaptedChordGoodEnvironmentEvent n r M N delta B)ᶜ +
      (ENNReal.ofReal (logarithmicTailTolerance n D) +
        ENNReal.ofReal
          (256 * (3 * (√(2 * Real.pi) * sigma)⁻¹) ^ 5 *
            (B + target.coefficientSum + frozenResidualNormLogarithmicRadius n D) ^ 2 *
              u ^ 3)) := by
  let μ : Measure (InitializationCoordinate n r → ℝ) := initializationProbabilitySpace n r
  let X := nonAmplitudeEnvironmentTuple n r
  let Y := initializationStandardizedOutputAmplitudeEuclideanVector n r
  let G := scheduledAdaptedChordGoodEnvironmentEvent n r M N delta B
  let E : Set (NonAmplitudeEnvironment n r × InitialAmplitudeEuclideanSpace n) :=
    {ex | ∃ p ∈ nodes,
      ‖frozenReferenceCosineCompactifiedField n r M ex.1 target ex.2 p‖ ≤ u}
  let c : ENNReal := ENNReal.ofReal (logarithmicTailTolerance n D) +
    ENNReal.ofReal
      (256 * (3 * (√(2 * Real.pi) * sigma)⁻¹) ^ 5 *
        (B + target.coefficientSum + frozenResidualNormLogarithmicRadius n D) ^ 2 * u ^ 3)
  have hE : MeasurableSet E :=
    measurableSet_uncurry_frozenReferenceCosineCompactifiedField_norm_le_finite target nodes u
  have hY : Measurable Y := by
    have hphysical : Measurable (initializationOutputAmplitudeVector n r) := by
      change Measurable (fun z : InitializationCoordinate n r → ℝ ↦
        fun k ↦ z (.outputAmplitude k))
      exact measurable_pi_lambda _ fun k ↦ measurable_pi_apply _
    exact (EuclideanSpace.equiv (Fin n) ℝ).symm.toContinuousLinearMap.continuous.measurable.comp
      ((initialAmplitudeStandardizationContinuousLinearMap n).continuous.measurable.comp
        hphysical)
  have hfiber (e : NonAmplitudeEnvironment n r) (he : e ∈ G) :
      (Kernel.const (NonAmplitudeEnvironment n r) (μ.map Y)) e
        (Prod.mk e ⁻¹' E) ≤ c := by
    have hsection : MeasurableSet (Prod.mk e ⁻¹' E) :=
      hE.preimage (measurable_const.prodMk measurable_id)
    have hgrid : e ∈ frozenHiddenTaylorConditionalCosineKernelAdaptedChordGridDetEvent
        n r M N delta := he.1.1
    have hfreq : e ∈ nonAmplitudeEnvironmentInnerFrequencyUnitEvent n r := he.1.2
    have hbias : |outerWeightMatrixEnvironmentOutputBias n r
        (outerWeightMatrixEnvironmentTuple n r (nonAmplitudeEnvironmentLift n r e))| ≤ B :=
      le_of_lt he.2
    change μ.map Y (Prod.mk e ⁻¹' E) ≤ c
    rw [Measure.map_apply hY hsection]
    calc
      μ (Y ⁻¹' (Prod.mk e ⁻¹' E)) ≤
          μ {z | ∃ p : CompactifiedChordEndpoint,
            ‖frozenReferenceCosineCompactifiedField n r M e target (Y z) p‖ ≤ u} := by
        apply measure_mono
        intro z hz
        rcases hz with ⟨p, _, hp⟩
        exact ⟨p, hp⟩
      _ ≤ c := measure_frozenReferenceCosineCompactifiedField_uniformSmallBall_le_of_fixedGridEvent
        hn hN e hfreq target hdelta hmesh hgrid hsigma hsigmaSq hB hbias hD hlog hu huR
  have hκ : ∀ᵐ e ∂μ.map X, e ∈ G →
      (Kernel.const (NonAmplitudeEnvironment n r) (μ.map Y)) e (Prod.mk e ⁻¹' E) ≤ c :=
    Filter.Eventually.of_forall hfiber
  simpa only [μ, X, Y, G, E, c, Set.mem_ofPred_eq] using
    HasCondDistrib.measure_preimage_pair_le_measure_map_compl_add_of_ae_on
      (initialization_standardizedOutputAmplitudeEuclideanVector_hasCondDistrib n r)
      (measurableSet_scheduledAdaptedChordGoodEnvironmentEvent n r M N delta B) hE hκ

end

end MMNNTrain
