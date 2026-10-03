import MMNNTrain.Initialization.Fields.ChordJets.InitializationFrozenHiddenTaylorChordJetChartKernelProjectionInvariant
import MMNNTrain.Initialization.Fields.ChordJets.InitializationFrozenHiddenTaylorChordJetGridConditionalMeasurability

/-!
# One-charge chart and grid conditional tail

The jointly measurable chart and finite-grid failure events are integrated
together on one exposed phase event. Thus the shared-event complement is
charged once, not once for each Gaussian estimate.
-/

namespace MMNNTrain

open MeasureTheory ProbabilityTheory Set

noncomputable section

/-- The chart and grid failures jointly cost one shared-event complement,
one chart Gaussian tail, and one finite-grid Gaussian tail. -/
theorem measure_initialization_jointChartGridBad_le_sharedComplement_add
    {n r M N : ℕ} (hn : 0 < n) (hr : 0 < r)
    (hN : 0 < N) (hrank : 2 * (M + 3) < r)
    (target : RealTrigPolynomial)
    {energyFloor amplitudeCap residualCap B A W H L K : ℝ}
    (hfloorPositive : 0 < energyFloor) (hR : 0 ≤ residualCap)
    (hK : 0 < K) (hcalibration : 10 * residualCap ^ 2 ≤ 3 * K) :
    let X : (InitializationCoordinate n r → ℝ) →
        OuterWeightMatrixEnvironment n r × (Fin n → Fin r → ℝ) := fun z ↦
      (outerWeightMatrixEnvironmentTuple n r z,
        (initializationOuterWeightMatrixEnvironmentHiddenTaylorProjectionPairFunctional
          n r M z).fst)
    let Y : (InitializationCoordinate n r → ℝ) → (Fin n → Fin r → ℝ) := fun z ↦
      (initializationOuterWeightMatrixEnvironmentHiddenTaylorProjectionPairFunctional
        n r M z).snd
    (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
      {z | 6 * K ≤ chordNodeJointChartEnergy n r M target.eval (X z, Y z) ∨
        ∃ q ∈ compactifiedChordEndpointGrid N,
          ‖chordNodeSampledNormalVector n r M (X z) target.eval q.1 q.2 (Y z)‖ ^ 2 ≤
            energyFloor / 100} ≤
      (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
        (initializationFrozenChordJetSharedTotalAmplitudeEnergyEvent
          n r M target energyFloor amplitudeCap residualCap B A W H L)ᶜ +
      (ENNReal.ofReal (Real.exp (-(r : ℝ))) +
        ((N + 1) ^ 2 : ℕ) * ENNReal.ofReal (Real.exp (-(r : ℝ) / 32))) := by
  intro X Y
  let μ : Measure (InitializationCoordinate n r → ℝ) := initializationProbabilitySpace n r
  let κ := initializationOuterWeightMatrixEnvironmentHiddenTaylorNormalConditionalKernel n r M
  let Achart := frozenChordJetExposedChartBudgetEvent n r M target K
  let Agrid := chordNodePhaseGridEnergyFloorEvent n r M N target energyFloor
  let Aphase := Achart ∩ Agrid
  let C : Set ((OuterWeightMatrixEnvironment n r × (Fin n → Fin r → ℝ)) ×
      (Fin n → Fin r → ℝ)) :=
    {p | 6 * K ≤ chordNodeJointChartEnergy n r M target.eval p}
  let G : Set ((OuterWeightMatrixEnvironment n r × (Fin n → Fin r → ℝ)) ×
      (Fin n → Fin r → ℝ)) :=
    {p | ∃ q ∈ compactifiedChordEndpointGrid N,
      ‖chordNodeSampledNormalVector n r M p.1 target.eval q.1 q.2 p.2‖ ^ 2 ≤
        energyFloor / 100}
  let E := C ∪ G
  letI : IsMarkovKernel κ :=
    initializationOuterWeightMatrixEnvironmentHiddenTaylorNormalConditionalKernel_isMarkovKernel
      n r M
  have hcond : HasCondDistrib Y X κ μ :=
    initializationOuterWeightMatrixEnvironmentHiddenTaylorNormal_hasCondDistrib_given_environment_phase
      n r M
  have hA : MeasurableSet Aphase :=
    (measurableSet_frozenChordJetExposedChartBudgetEvent n r M target K).inter
      (measurableSet_chordNodePhaseGridEnergyFloorEvent n r M N target energyFloor)
  have hC : MeasurableSet C :=
    measurableSet_chordNodeJointChartBad n r M target K
  have hG : MeasurableSet G :=
    measurableSet_chordNode_jointGridBad n r M N target.eval target.continuous_eval energyFloor
  have hE : MeasurableSet E := hC.union hG
  have hκ : ∀ᵐ ep ∂μ.map X, ep ∈ Aphase → κ ep (Prod.mk ep ⁻¹' E) ≤
      ENNReal.ofReal (Real.exp (-(r : ℝ))) +
        ((N + 1) ^ 2 : ℕ) * ENNReal.ofReal (Real.exp (-(r : ℝ) / 32)) := by
    filter_upwards [] with ep
    intro hep
    haveI : IsProbabilityMeasure (κ ep) := by dsimp [κ]; infer_instance
    have hchartSet : MeasurableSet {B : Fin n → Fin r → ℝ |
        6 * K ≤ chordNodeJointChartEnergy n r M target.eval (ep, B)} :=
      hC.preimage (measurable_const.prodMk measurable_id)
    have hchart : κ ep {B : Fin n → Fin r → ℝ |
        6 * K ≤ chordNodeJointChartEnergy n r M target.eval (ep, B)} ≤
        ENNReal.ofReal (Real.exp (-(r : ℝ))) := by
      rw [← MeasureTheory.ofReal_measureReal]
      exact ENNReal.ofReal_le_ofReal
        (measureReal_selectedNormalKernel_jointChartBad_le_of_exposedBudget
          hn hr target hK ep hep.1)
    have hgrid := normalConditionalKernel_chordNode_jointGridBad_le
      hN hrank target hfloorPositive ep hep.2
    change κ ep ({B | 6 * K ≤ chordNodeJointChartEnergy n r M target.eval (ep, B)} ∪
      {B | ∃ q ∈ compactifiedChordEndpointGrid N,
        ‖chordNodeSampledNormalVector n r M ep target.eval q.1 q.2 B‖ ^ 2 ≤
          energyFloor / 100}) ≤ _
    exact (measure_union_le _ _).trans (add_le_add hchart hgrid)
  have hX : Measurable X :=
    (measurable_outerWeightMatrixEnvironmentTuple n r).prodMk
      (measurable_fst.comp
        (measurable_initializationOuterWeightMatrixEnvironmentHiddenTaylorProjectionPairFunctional
          n r M))
  have hsubset : initializationFrozenChordJetSharedTotalAmplitudeEnergyEvent
      n r M target energyFloor amplitudeCap residualCap B A W H L ⊆ X ⁻¹' Aphase := by
    intro z hz
    constructor
    · exact mem_frozenChordJetExposedChartBudgetEvent_of_augmentedSharedEvent
        hn.ne' target hR hcalibration z hz
    · intro q hq
      exact chordNode_coefficient_energy_ge_on_sharedEvent_grid hN target z hz.1 hq
  have hcharge : (μ.map X) Aphaseᶜ ≤
      μ (initializationFrozenChordJetSharedTotalAmplitudeEnergyEvent
        n r M target energyFloor amplitudeCap residualCap B A W H L)ᶜ := by
    rw [Measure.map_apply hX hA.compl]
    apply measure_mono
    intro z hz hshared
    exact hz (hsubset hshared)
  have hbase := HasCondDistrib.measure_preimage_pair_le_measure_map_compl_add_of_ae_on
    hcond hA hE hκ
  change μ _ ≤ (μ.map X) Aphaseᶜ + _ at hbase
  exact hbase.trans (add_le_add hcharge le_rfl)

#print axioms measure_initialization_jointChartGridBad_le_sharedComplement_add

end

end MMNNTrain
