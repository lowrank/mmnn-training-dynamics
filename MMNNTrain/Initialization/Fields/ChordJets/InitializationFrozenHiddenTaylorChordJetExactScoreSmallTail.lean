import MMNNTrain.Initialization.Fields.ChordJets.InitializationFrozenHiddenTaylorChordJetJointChartGridConditionalTail
import MMNNTrain.Initialization.Fields.ChordJets.InitializationFrozenHiddenTaylorChordJetUnconditionalPathwise

/-!
# Exact compactified-score small-event tail from the selected normal chart

The deterministic interpolation theorem turns a shared-event point with
neither chart nor grid failure into a uniform exact-score lower bound.
-/

namespace MMNNTrain

open MeasureTheory ProbabilityTheory Set

noncomputable section

/-- On the augmented shared event, an exact-score small outcome must be a
joint chart or grid failure, provided the score threshold is below the
deterministic lower margin. -/
theorem shared_exactScoreSmall_subset_jointChartGridBad
    {n r M N : ℕ} (target : RealTrigPolynomial)
    {energyFloor amplitudeCap residualCap B A W H L K chartBound margin scoreRadius : ℝ}
    (hn : 0 < n) (hN : 0 < N) (hK : 0 < K) (hL : 1 ≤ L)
    (hcenter : 1 ≤ ((n : ℝ) + 1) * H)
    (hB : 0 ≤ B) (hA : 0 ≤ A) (hW : 0 ≤ W) (hH : 0 ≤ H)
    (hfloor : 0 ≤ energyFloor) (hR : 0 ≤ residualCap)
    (hcalibration : 10 * residualCap ^ 2 ≤ 3 * K)
    (hthreshold : 9 * Real.sqrt (6 * K) ≤ chartBound)
    (hmesh : chartBound * (4 / N) ≤ Real.sqrt (energyFloor / 100) - margin)
    (hscoreRadius : scoreRadius < margin - Real.sqrt (r : ℝ) *
      initializationFullEntryScaledFactorialCauchyHiddenTaylorScoreComparisonEnvelope
        n r M A L W H (B + target.coefficientSum) 1) :
    let X : (InitializationCoordinate n r → ℝ) →
        OuterWeightMatrixEnvironment n r × (Fin n → Fin r → ℝ) := fun z ↦
      (outerWeightMatrixEnvironmentTuple n r z,
        (initializationOuterWeightMatrixEnvironmentHiddenTaylorProjectionPairFunctional
          n r M z).fst)
    let Y : (InitializationCoordinate n r → ℝ) → (Fin n → Fin r → ℝ) := fun z ↦
      (initializationOuterWeightMatrixEnvironmentHiddenTaylorProjectionPairFunctional
        n r M z).snd
    initializationFrozenChordJetSharedTotalAmplitudeEnergyEvent
      n r M target energyFloor amplitudeCap residualCap B A W H L ∩
      compactifiedExactScoreEndpointSmallEvent target scoreRadius ⊆
    {z | 6 * K ≤ chordNodeJointChartEnergy n r M target.eval (X z, Y z) ∨
      ∃ q ∈ compactifiedChordEndpointGrid N,
        ‖chordNodeSampledNormalVector n r M (X z) target.eval q.1 q.2 (Y z)‖ ^ 2 ≤
          energyFloor / 100} := by
  intro X Y z hz
  rcases hz with ⟨hshared, hsmall⟩
  by_contra hbad
  have hnoChart : ¬ 6 * K ≤ chordNodeJointChartEnergy n r M target.eval (X z, Y z) :=
    fun h ↦ hbad (Or.inl h)
  have hnoGrid : ¬ ∃ q ∈ compactifiedChordEndpointGrid N,
      ‖chordNodeSampledNormalVector n r M (X z) target.eval q.1 q.2 (Y z)‖ ^ 2 ≤
        energyFloor / 100 := fun h ↦ hbad (Or.inr h)
  let e := outerWeightMatrixEnvironmentTuple n r z
  let x := outerWeightMatrixEuclideanCoordinates n r (initializationOuterWeightMatrix n r z)
  have hnormal : Y z = outerWeightNormalFlatMap n r M e x := by
    funext k i
    rfl
  have hfixed : outerWeightNormalFlatMap n r M e
      (outerWeightMatrixEuclideanCoordinates n r (Y z)) = Y z := by
    rw [hnormal]
    exact outerWeightNormalFlatMap_idempotent n r M e x
  have hfrequency := (mem_frozenChordJetExposedChartBudgetEvent_of_augmentedSharedEvent
    hn.ne' target hR hcalibration z hshared).1
  have henergy : chordNodeJointChartEnergy n r M target.eval (X z, Y z) =
      ‖frozenChordJetChartSynthesis (M := M)
        (fixedParametersOfUniformFixedBlock (r := r)
          (uniformFixedBlockFromOuterWeightMatrixEnvironment n r e))
        hn hfrequency e (X z).2 target.eval target.continuous_eval
        (outerWeightMatrixEuclideanCoordinates n r (Y z))‖ ^ 2 := by
    rw [chordNodeJointChartEnergy_eq_chartSynthesis_norm_sq hn
      (X z, Y z) target.eval target.continuous_eval hfrequency]
    rw [chordJetNormalSourceProjection_eq_normalFlatMap, hfixed]
  have hchart : Y z ∉ frozenChordJetSelectedNormalMatrixChartBadEvent (M := M)
      hn (X z) hfrequency target K := by
    intro h
    apply hnoChart
    rw [henergy]
    exact h
  have hgrid : ¬ ∃ q ∈ compactifiedChordEndpointGrid N,
      ‖chordNodeSampledNormalVector n r M (X z) target.eval q.1 q.2
        (initializationOuterWeightMatrix n r z)‖ ^ 2 ≤ energyFloor / 100 := by
    intro ⟨q, hq, hqbad⟩
    apply hnoGrid
    refine ⟨q, hq, ?_⟩
    rw [chordNode_actualNormalMatrix_sample_eq_actualOuterMatrix n r M z
      target.eval q.1 q.2]
    exact hqbad
  have hlower := norm_actualCompactifiedChordScore_uniformLower_of_selectedGood
    target hn hN hK hL hcenter hB hA hW hH hfloor hR hcalibration hthreshold hmesh
      z hshared hchart hgrid
  rcases hsmall with ⟨p, hscore⟩
  exact (not_le_of_gt hscoreRadius) ((hlower p).trans hscore)

#print axioms shared_exactScoreSmall_subset_jointChartGridBad

/-- Conditional integration restricted to the exposed phase intersection
has no bad-phase complement charge. -/
theorem measure_initialization_jointChartGridBad_on_exposedPhase_le
    {n r M N : ℕ} (hn : 0 < n) (hr : 0 < r)
    (hN : 0 < N) (hrank : 2 * (M + 3) < r)
    (target : RealTrigPolynomial) {energyFloor K : ℝ}
    (hfloorPositive : 0 < energyFloor) (hK : 0 < K) :
    let X : (InitializationCoordinate n r → ℝ) →
        OuterWeightMatrixEnvironment n r × (Fin n → Fin r → ℝ) := fun z ↦
      (outerWeightMatrixEnvironmentTuple n r z,
        (initializationOuterWeightMatrixEnvironmentHiddenTaylorProjectionPairFunctional
          n r M z).fst)
    let Y : (InitializationCoordinate n r → ℝ) → (Fin n → Fin r → ℝ) := fun z ↦
      (initializationOuterWeightMatrixEnvironmentHiddenTaylorProjectionPairFunctional
        n r M z).snd
    let Aphase := frozenChordJetExposedChartBudgetEvent n r M target K ∩
      chordNodePhaseGridEnergyFloorEvent n r M N target energyFloor
    (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
      {z | X z ∈ Aphase ∧
        (6 * K ≤ chordNodeJointChartEnergy n r M target.eval (X z, Y z) ∨
          ∃ q ∈ compactifiedChordEndpointGrid N,
            ‖chordNodeSampledNormalVector n r M (X z) target.eval q.1 q.2 (Y z)‖ ^ 2 ≤
              energyFloor / 100)} ≤
      ENNReal.ofReal (Real.exp (-(r : ℝ))) +
        ((N + 1) ^ 2 : ℕ) * ENNReal.ofReal (Real.exp (-(r : ℝ) / 32)) := by
  intro X Y Aphase
  let μ : Measure (InitializationCoordinate n r → ℝ) := initializationProbabilitySpace n r
  let κ := initializationOuterWeightMatrixEnvironmentHiddenTaylorNormalConditionalKernel n r M
  let E : Set ((OuterWeightMatrixEnvironment n r × (Fin n → Fin r → ℝ)) ×
      (Fin n → Fin r → ℝ)) :=
    {p | 6 * K ≤ chordNodeJointChartEnergy n r M target.eval p ∨
      ∃ q ∈ compactifiedChordEndpointGrid N,
        ‖chordNodeSampledNormalVector n r M p.1 target.eval q.1 q.2 p.2‖ ^ 2 ≤
          energyFloor / 100}
  let EA : Set ((OuterWeightMatrixEnvironment n r × (Fin n → Fin r → ℝ)) ×
      (Fin n → Fin r → ℝ)) := {p | p.1 ∈ Aphase ∧ p ∈ E}
  letI : IsMarkovKernel κ :=
    initializationOuterWeightMatrixEnvironmentHiddenTaylorNormalConditionalKernel_isMarkovKernel
      n r M
  have hcond : HasCondDistrib Y X κ μ :=
    initializationOuterWeightMatrixEnvironmentHiddenTaylorNormal_hasCondDistrib_given_environment_phase
      n r M
  have hA : MeasurableSet Aphase :=
    (measurableSet_frozenChordJetExposedChartBudgetEvent n r M target K).inter
      (measurableSet_chordNodePhaseGridEnergyFloorEvent n r M N target energyFloor)
  have hE : MeasurableSet E :=
    (measurableSet_chordNodeJointChartBad n r M target K).union
      (measurableSet_chordNode_jointGridBad n r M N target.eval
        target.continuous_eval energyFloor)
  have hEA : MeasurableSet EA := (measurable_fst hA).inter hE
  have hκ : ∀ᵐ ep ∂μ.map X, ep ∈ Aphase → κ ep (Prod.mk ep ⁻¹' E) ≤
      ENNReal.ofReal (Real.exp (-(r : ℝ))) +
        ((N + 1) ^ 2 : ℕ) * ENNReal.ofReal (Real.exp (-(r : ℝ) / 32)) := by
    filter_upwards [] with ep
    intro hep
    haveI : IsProbabilityMeasure (κ ep) := by dsimp [κ]; infer_instance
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
  have hκEA : ∀ᵐ ep ∂μ.map X, ep ∈ (Set.univ : Set
      (OuterWeightMatrixEnvironment n r × (Fin n → Fin r → ℝ))) →
      κ ep (Prod.mk ep ⁻¹' EA) ≤
        ENNReal.ofReal (Real.exp (-(r : ℝ))) +
          ((N + 1) ^ 2 : ℕ) * ENNReal.ofReal (Real.exp (-(r : ℝ) / 32)) := by
    filter_upwards [hκ] with ep hep _
    by_cases hgood : ep ∈ Aphase
    · have heq : Prod.mk ep ⁻¹' EA = Prod.mk ep ⁻¹' E := by
        ext B
        simp [EA, hgood]
      rw [heq]
      exact hep hgood
    · have heq : Prod.mk ep ⁻¹' EA = ∅ := by
        ext B
        simp [EA, hgood]
      rw [heq, measure_empty]
      exact zero_le
  have htail := HasCondDistrib.measure_preimage_pair_le_measure_map_compl_add_of_ae_on
    hcond (A := Set.univ) MeasurableSet.univ hEA hκEA
  change μ _ ≤ (μ.map X) (Set.univ : Set
    (OuterWeightMatrixEnvironment n r × (Fin n → Fin r → ℝ)))ᶜ + _ at htail
  simpa only [EA, E, Set.mem_ofPred_eq, compl_univ, measure_empty, zero_add]
    using htail

#print axioms measure_initialization_jointChartGridBad_on_exposedPhase_le

/-- The exact compactified endpoint-score small event has one shared-event
complement charge and the two rank-dimensional Gaussian tails. -/
theorem measure_compactifiedExactScoreEndpointSmallEvent_le_chordJetRankTail
    {n r M N : ℕ} (target : RealTrigPolynomial)
    {energyFloor amplitudeCap residualCap B A W H L K chartBound margin scoreRadius : ℝ}
    (hn : 0 < n) (hr : 0 < r) (hN : 0 < N) (hrank : 2 * (M + 3) < r)
    (hK : 0 < K) (hL : 1 ≤ L) (hcenter : 1 ≤ ((n : ℝ) + 1) * H)
    (hB : 0 ≤ B) (hA : 0 ≤ A) (hW : 0 ≤ W) (hH : 0 ≤ H)
    (hfloorPositive : 0 < energyFloor) (hR : 0 ≤ residualCap)
    (hcalibration : 10 * residualCap ^ 2 ≤ 3 * K)
    (hthreshold : 9 * Real.sqrt (6 * K) ≤ chartBound)
    (hmesh : chartBound * (4 / N) ≤ Real.sqrt (energyFloor / 100) - margin)
    (hscoreRadius : scoreRadius < margin - Real.sqrt (r : ℝ) *
      initializationFullEntryScaledFactorialCauchyHiddenTaylorScoreComparisonEnvelope
        n r M A L W H (B + target.coefficientSum) 1) :
    (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
      (compactifiedExactScoreEndpointSmallEvent target scoreRadius) ≤
      (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
        (initializationFrozenChordJetSharedTotalAmplitudeEnergyEvent
          n r M target energyFloor amplitudeCap residualCap B A W H L)ᶜ +
      (ENNReal.ofReal (Real.exp (-(r : ℝ))) +
        ((N + 1) ^ 2 : ℕ) * ENNReal.ofReal (Real.exp (-(r : ℝ) / 32))) := by
  let μ : Measure (InitializationCoordinate n r → ℝ) := initializationProbabilitySpace n r
  let X : (InitializationCoordinate n r → ℝ) →
      OuterWeightMatrixEnvironment n r × (Fin n → Fin r → ℝ) := fun z ↦
    (outerWeightMatrixEnvironmentTuple n r z,
      (initializationOuterWeightMatrixEnvironmentHiddenTaylorProjectionPairFunctional
        n r M z).fst)
  let Y : (InitializationCoordinate n r → ℝ) → (Fin n → Fin r → ℝ) := fun z ↦
    (initializationOuterWeightMatrixEnvironmentHiddenTaylorProjectionPairFunctional
      n r M z).snd
  let shared := initializationFrozenChordJetSharedTotalAmplitudeEnergyEvent
    n r M target energyFloor amplitudeCap residualCap B A W H L
  let Aphase := frozenChordJetExposedChartBudgetEvent n r M target K ∩
    chordNodePhaseGridEnergyFloorEvent n r M N target energyFloor
  let bad : Set (InitializationCoordinate n r → ℝ) :=
    {z | 6 * K ≤ chordNodeJointChartEnergy n r M target.eval (X z, Y z) ∨
      ∃ q ∈ compactifiedChordEndpointGrid N,
        ‖chordNodeSampledNormalVector n r M (X z) target.eval q.1 q.2 (Y z)‖ ^ 2 ≤
          energyFloor / 100}
  let localBad := {z | X z ∈ Aphase ∧ z ∈ bad}
  have hdet : shared ∩ compactifiedExactScoreEndpointSmallEvent target scoreRadius ⊆ bad :=
    shared_exactScoreSmall_subset_jointChartGridBad target hn hN hK hL hcenter
      hB hA hW hH hfloorPositive.le hR hcalibration hthreshold hmesh hscoreRadius
  have hphase : shared ⊆ X ⁻¹' Aphase := by
    intro z hz
    constructor
    · exact mem_frozenChordJetExposedChartBudgetEvent_of_augmentedSharedEvent
        hn.ne' target hR hcalibration z hz
    · intro q hq
      exact chordNode_coefficient_energy_ge_on_sharedEvent_grid hN target z hz.1 hq
  have hsubset : compactifiedExactScoreEndpointSmallEvent target scoreRadius ⊆
      sharedᶜ ∪ localBad := by
    intro z hz
    by_cases hshared : z ∈ shared
    · exact Or.inr ⟨hphase hshared, hdet ⟨hshared, hz⟩⟩
    · exact Or.inl hshared
  have hlocal := measure_initialization_jointChartGridBad_on_exposedPhase_le
    hn hr hN hrank target hfloorPositive hK
  change μ localBad ≤ ENNReal.ofReal (Real.exp (-(r : ℝ))) +
    ((N + 1) ^ 2 : ℕ) * ENNReal.ofReal (Real.exp (-(r : ℝ) / 32)) at hlocal
  calc
    μ (compactifiedExactScoreEndpointSmallEvent target scoreRadius) ≤
        μ (sharedᶜ ∪ localBad) := measure_mono hsubset
    _ ≤ μ sharedᶜ + μ localBad := measure_union_le _ _
    _ ≤ μ sharedᶜ + (ENNReal.ofReal (Real.exp (-(r : ℝ))) +
        ((N + 1) ^ 2 : ℕ) * ENNReal.ofReal (Real.exp (-(r : ℝ) / 32))) :=
      add_le_add le_rfl hlocal

#print axioms measure_compactifiedExactScoreEndpointSmallEvent_le_chordJetRankTail

end

end MMNNTrain
