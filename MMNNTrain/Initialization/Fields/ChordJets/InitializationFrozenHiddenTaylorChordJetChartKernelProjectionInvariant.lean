import MMNNTrain.Initialization.Fields.ChordJets.InitializationFrozenHiddenTaylorChordJetChartJointMeasurability
import MMNNTrain.Initialization.Fields.ChordJets.InitializationFrozenHiddenTaylorChordJetExposedChartConditionalTail

/-!
# Projection invariance of the selected normal chart kernel

The selected normal conditional law is carried by matrices fixed by the
rowwise normal projection. This bridges the projected scalar-energy chart
event to the chart-synthesis event used in the conditional tail theorem.
-/

namespace MMNNTrain

open MeasureTheory ProbabilityTheory

noncomputable section

theorem outerWeightNormalFlatMap_idempotent (n r M : ℕ)
    (e : OuterWeightMatrixEnvironment n r)
    (x : EuclideanSpace ℝ (Fin n × Fin r)) :
    outerWeightNormalFlatMap n r M e
      (outerWeightMatrixEuclideanCoordinates n r
        (outerWeightNormalFlatMap n r M e x)) =
    outerWeightNormalFlatMap n r M e x := by
  let V := outerWeightMatrixEnvironmentHiddenTaylorSubspace n r M e
  let Q := outerWeightNormalProjection r V
  funext k i
  have hrow (y : EuclideanSpace ℝ (Fin n × Fin r)) :
      (EuclideanSpace.equiv (Fin r) ℝ).symm
        (outerWeightNormalFlatMap n r M e y k) =
      Q (WithLp.toLp 2 (fun h : Fin r ↦ y (k, h))) := by
    ext h
    exact outerWeightNormalFlatMap_row_eq_projection n r M e y k h
  let y := WithLp.toLp 2 (fun h : Fin r ↦ x (k, h))
  have hmem : Q y ∈ Vᗮ := by
    change (Vᗮ).starProjection _ ∈ Vᗮ
    exact Submodule.starProjection_apply_mem _ _
  have hidem : Q (Q y) = Q y := by
    change (Vᗮ).starProjection ((Vᗮ).starProjection _) = _
    exact Submodule.starProjection_eq_self_iff.mpr hmem
  calc
    outerWeightNormalFlatMap n r M e
        (outerWeightMatrixEuclideanCoordinates n r
          (outerWeightNormalFlatMap n r M e x)) k i =
        Q ((EuclideanSpace.equiv (Fin r) ℝ).symm
          (outerWeightNormalFlatMap n r M e x k)) i := by
      exact congrArg (fun v : OuterWeightRowEuclideanSpace r ↦ v i)
        (hrow (outerWeightMatrixEuclideanCoordinates n r
          (outerWeightNormalFlatMap n r M e x)))
    _ = Q (Q y) i := by rw [hrow x]
    _ = Q y i := congrArg (fun v : OuterWeightRowEuclideanSpace r ↦ v i) hidem
    _ = outerWeightNormalFlatMap n r M e x k i := by
      exact (congrArg (fun v : OuterWeightRowEuclideanSpace r ↦ v i) (hrow x)).symm

#print axioms outerWeightNormalFlatMap_idempotent

/-- Every matrix sampled from the phase-exposed selected-normal kernel is a
fixed point of the normal projector, up to a null set. -/
theorem normalConditionalKernel_ae_normalFlatMap_fixed (n r M : ℕ)
    (ep : OuterWeightMatrixEnvironment n r × (Fin n → Fin r → ℝ)) :
    ∀ᵐ B ∂initializationOuterWeightMatrixEnvironmentHiddenTaylorNormalConditionalKernel
      n r M ep,
      outerWeightNormalFlatMap n r M ep.1
        (outerWeightMatrixEuclideanCoordinates n r B) = B := by
  rw [initialization_hiddenTaylorNormalConditionalKernel_eq_flatGaussian_map]
  let μ : Measure (EuclideanSpace ℝ (Fin n × Fin r)) :=
    (Measure.pi (fun _ : Fin n × Fin r ↦ gaussianReal 0 (outerWeightVariance r))).map
      (WithLp.toLp 2)
  let f := outerWeightNormalFlatMap n r M ep.1
  have hf : Measurable f := measurable_outerWeightNormalFlatMap n r M ep.1
  have hset : MeasurableSet {B : Fin n → Fin r → ℝ |
      outerWeightNormalFlatMap n r M ep.1
        (outerWeightMatrixEuclideanCoordinates n r B) = B} := by
    exact measurableSet_eq_fun (hf.comp
      (outerWeightMatrixEuclideanCoordinates n r).measurable) measurable_id
  change ∀ᵐ B ∂μ.map f,
    outerWeightNormalFlatMap n r M ep.1
      (outerWeightMatrixEuclideanCoordinates n r B) = B
  rw [ae_map_iff hf.aemeasurable hset]
  filter_upwards [] with x
  exact outerWeightNormalFlatMap_idempotent n r M ep.1 x

#print axioms normalConditionalKernel_ae_normalFlatMap_fixed

/-- The measurable scalar-energy chart event and the direct selected-normal
chart event have identical conditional probability. -/
theorem normalConditionalKernel_jointChartBad_measure_eq_direct
    {n r M : ℕ} (hn : 0 < n) (target : RealTrigPolynomial) (K : ℝ)
    (ep : OuterWeightMatrixEnvironment n r × (Fin n → Fin r → ℝ))
    (hfrequency : ∀ j, |(fixedParametersOfUniformFixedBlock (r := r)
      (uniformFixedBlockFromOuterWeightMatrixEnvironment n r ep.1)).innerFrequency j| ≤ 1) :
    (initializationOuterWeightMatrixEnvironmentHiddenTaylorNormalConditionalKernel
      n r M ep).real
      {B : Fin n → Fin r → ℝ |
        6 * K ≤ chordNodeJointChartEnergy n r M target.eval (ep, B)} =
    (initializationOuterWeightMatrixEnvironmentHiddenTaylorNormalConditionalKernel
      n r M ep).real
      (frozenChordJetSelectedNormalMatrixChartBadEvent (M := M)
        hn ep hfrequency target K) := by
  let κ := initializationOuterWeightMatrixEnvironmentHiddenTaylorNormalConditionalKernel
    n r M ep
  apply congrArg ENNReal.toReal
  apply measure_congr
  filter_upwards [normalConditionalKernel_ae_normalFlatMap_fixed n r M ep] with B hB
  apply propext
  change (6 * K ≤ chordNodeJointChartEnergy n r M target.eval (ep, B)) ↔
    (6 * K ≤ ‖frozenChordJetChartSynthesis (M := M)
      (fixedParametersOfUniformFixedBlock (r := r)
        (uniformFixedBlockFromOuterWeightMatrixEnvironment n r ep.1))
      hn hfrequency ep.1 ep.2 target.eval target.continuous_eval
      (outerWeightMatrixEuclideanCoordinates n r B)‖ ^ 2)
  rw [chordNodeJointChartEnergy_eq_chartSynthesis_norm_sq hn
    (ep, B) target.eval target.continuous_eval hfrequency]
  have hproj : chordJetNormalSourceProjection n r M ep.1
      (outerWeightMatrixEuclideanCoordinates n r B) =
      outerWeightMatrixEuclideanCoordinates n r B := by
    rw [chordJetNormalSourceProjection_eq_normalFlatMap, hB]
  rw [hproj]

/-- The joint scalar chart-bad event inherits the selected-normal Chernoff
tail on the exposed coefficient-budget event. -/
theorem measureReal_selectedNormalKernel_jointChartBad_le_of_exposedBudget
    {n r M : ℕ} (hn : 0 < n) (hr : 0 < r)
    (target : RealTrigPolynomial) {K : ℝ} (hK : 0 < K)
    (ep : OuterWeightMatrixEnvironment n r × (Fin n → Fin r → ℝ))
    (hep : ep ∈ frozenChordJetExposedChartBudgetEvent n r M target K) :
    (initializationOuterWeightMatrixEnvironmentHiddenTaylorNormalConditionalKernel
      n r M ep).real
      {B : Fin n → Fin r → ℝ |
        6 * K ≤ chordNodeJointChartEnergy n r M target.eval (ep, B)} ≤
    Real.exp (-(r : ℝ)) := by
  rw [normalConditionalKernel_jointChartBad_measure_eq_direct
    hn target K ep hep.1]
  exact measureReal_selectedNormalKernel_chartBad_le_of_exposedBudget
    hn hr target hK ep hep

#print axioms normalConditionalKernel_jointChartBad_measure_eq_direct
#print axioms measureReal_selectedNormalKernel_jointChartBad_le_of_exposedBudget

/-- Integrating the measurable joint chart event over the exposed environment
charges only the budget-event complement and the Gaussian chart tail. -/
theorem measure_initialization_jointChartBad_le_exposedBudgetComplement_add
    {n r M : ℕ} (hn : 0 < n) (hr : 0 < r)
    (target : RealTrigPolynomial) {K : ℝ} (hK : 0 < K) :
    let X : (InitializationCoordinate n r → ℝ) →
        OuterWeightMatrixEnvironment n r × (Fin n → Fin r → ℝ) := fun z ↦
      (outerWeightMatrixEnvironmentTuple n r z,
        (initializationOuterWeightMatrixEnvironmentHiddenTaylorProjectionPairFunctional
          n r M z).fst)
    let Y : (InitializationCoordinate n r → ℝ) → (Fin n → Fin r → ℝ) := fun z ↦
      (initializationOuterWeightMatrixEnvironmentHiddenTaylorProjectionPairFunctional
        n r M z).snd
    (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
      {z | 6 * K ≤ chordNodeJointChartEnergy n r M target.eval (X z, Y z)} ≤
      ((initializationProbabilitySpace n r :
        Measure (InitializationCoordinate n r → ℝ)).map X)
          (frozenChordJetExposedChartBudgetEvent n r M target K)ᶜ +
        ENNReal.ofReal (Real.exp (-(r : ℝ))) := by
  intro X Y
  let μ : Measure (InitializationCoordinate n r → ℝ) := initializationProbabilitySpace n r
  let κ := initializationOuterWeightMatrixEnvironmentHiddenTaylorNormalConditionalKernel n r M
  let A := frozenChordJetExposedChartBudgetEvent n r M target K
  let E : Set ((OuterWeightMatrixEnvironment n r × (Fin n → Fin r → ℝ)) ×
      (Fin n → Fin r → ℝ)) :=
    {p | 6 * K ≤ chordNodeJointChartEnergy n r M target.eval p}
  letI : IsMarkovKernel κ :=
    initializationOuterWeightMatrixEnvironmentHiddenTaylorNormalConditionalKernel_isMarkovKernel
      n r M
  have hcond : HasCondDistrib Y X κ μ :=
    initializationOuterWeightMatrixEnvironmentHiddenTaylorNormal_hasCondDistrib_given_environment_phase
      n r M
  have hA : MeasurableSet A :=
    measurableSet_frozenChordJetExposedChartBudgetEvent n r M target K
  have hE : MeasurableSet E :=
    measurableSet_chordNodeJointChartBad n r M target K
  have hκ : ∀ᵐ ep ∂μ.map X, ep ∈ A → κ ep (Prod.mk ep ⁻¹' E) ≤
      ENNReal.ofReal (Real.exp (-(r : ℝ))) := by
    filter_upwards [] with ep
    intro hep
    haveI : IsProbabilityMeasure (κ ep) := by dsimp [κ]; infer_instance
    have hset : MeasurableSet {B : Fin n → Fin r → ℝ |
        6 * K ≤ chordNodeJointChartEnergy n r M target.eval (ep, B)} :=
      hE.preimage (measurable_const.prodMk measurable_id)
    change κ ep {B | 6 * K ≤ chordNodeJointChartEnergy n r M target.eval (ep, B)} ≤ _
    rw [← MeasureTheory.ofReal_measureReal]
    exact ENNReal.ofReal_le_ofReal
      (measureReal_selectedNormalKernel_jointChartBad_le_of_exposedBudget
        hn hr target hK ep hep)
  exact HasCondDistrib.measure_preimage_pair_le_measure_map_compl_add_of_ae_on
    hcond hA hE hκ

#print axioms measure_initialization_jointChartBad_le_exposedBudgetComplement_add

end

end MMNNTrain
