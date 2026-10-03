import MMNNTrain.Initialization.Fields.ChordJets.InitializationFrozenHiddenTaylorChordJetGridEuclideanFlatTail
import MMNNTrain.Initialization.Fields.ChordJets.InitializationFrozenHiddenTaylorChordJetActualNormalIdentification
import MMNNTrain.Scaffold.Probability.Conditioning.ConditionalKernelTailIntegrationOnEvent

/-!
# Joint measurability of the phase-exposed normal grid event

The existing conditional integration theorem accepts a measurable event in
the product of exposed environment/phase and normal matrix.  This module
supplies that missing event measurability for the literal sampled chord grid.
-/

namespace MMNNTrain

open MeasureTheory ProbabilityTheory Set

noncomputable section

/-- The rowwise selected normal projection is jointly measurable in the
exposed environment/phase and the supplied matrix. -/
theorem measurable_chordNode_jointNormalFlatMap (n r M : ℕ) :
    Measurable (fun p :
      (OuterWeightMatrixEnvironment n r × (Fin n → Fin r → ℝ)) ×
        (Fin n → Fin r → ℝ) ↦
      outerWeightNormalFlatMap n r M p.1.1
        (outerWeightMatrixEuclideanCoordinates n r p.2)) := by
  have hcoords : Measurable (fun p :
      (OuterWeightMatrixEnvironment n r × (Fin n → Fin r → ℝ)) ×
        (Fin n → Fin r → ℝ) ↦
      outerWeightMatrixEuclideanCoordinates n r p.2) :=
    (outerWeightMatrixEuclideanCoordinates n r).continuous.measurable.comp measurable_snd
  unfold outerWeightNormalFlatMap
  refine measurable_pi_lambda _ fun k ↦ measurable_pi_lambda _ fun i ↦ ?_
  apply Finset.measurable_sum
  intro j _
  have hmatrix : Measurable (fun p :
      (OuterWeightMatrixEnvironment n r × (Fin n → Fin r → ℝ)) ×
        (Fin n → Fin r → ℝ) ↦
      outerWeightMatrixEnvironmentHiddenTaylorNormalProjectionMatrix n r M p.1.1 i j) :=
    (measurable_pi_apply j).comp ((measurable_pi_apply i).comp
      ((measurable_outerWeightMatrixEnvironmentHiddenTaylorNormalProjectionMatrix
        n r M).comp (measurable_fst.comp measurable_fst)))
  have hentry : Measurable (fun p :
      (OuterWeightMatrixEnvironment n r × (Fin n → Fin r → ℝ)) ×
        (Fin n → Fin r → ℝ) ↦
      (outerWeightMatrixEuclideanCoordinates n r p.2) (k, j)) :=
    (by fun_prop)
  exact hmatrix.mul hentry

/-- The literal zeroth sampled normal chord vector is jointly measurable in
the environment/phase and normal matrix. -/
theorem measurable_chordNode_jointSampledNormalVector
    (n r M : ℕ) (target : ℝ → ℝ) (htarget : Continuous target)
    (u v : ℝ) :
    Measurable (fun p :
      (OuterWeightMatrixEnvironment n r × (Fin n → Fin r → ℝ)) ×
        (Fin n → Fin r → ℝ) ↦
      chordNodeSampledNormalVector n r M p.1 target u v p.2) := by
  let F := outerWeightMatrixEnvironmentDependentFrozenHiddenTaylorParametricNormalFamily
    n r M (r * 10) target
    (outerWeightMatrixEnvironmentCompactifiedChordNormalJetSection n r u v)
    (outerWeightNormalJetCoordinateCovectors r 10)
  have hF : Measurable F :=
    measurable_outerWeightMatrixEnvironmentCompactifiedChordNormalJetFamily
      n r M target htarget u v
  have hproj := measurable_chordNode_jointNormalFlatMap n r M
  have hpair : Measurable (fun p :
      (OuterWeightMatrixEnvironment n r × (Fin n → Fin r → ℝ)) ×
        (Fin n → Fin r → ℝ) ↦
      (p.1, outerWeightNormalFlatMap n r M p.1.1
        (outerWeightMatrixEuclideanCoordinates n r p.2))) :=
    measurable_fst.prodMk hproj
  have hselect : Measurable (fun p :
      (OuterWeightMatrixEnvironment n r × (Fin n → Fin r → ℝ)) ×
        (Fin n → Fin r → ℝ) ↦
      WithLp.toLp 2 (fun i : Fin r ↦ F p (finProdFinEquiv (i, (0 : Fin 10))))) := by
    have hcoords : Measurable (fun p :
        (OuterWeightMatrixEnvironment n r × (Fin n → Fin r → ℝ)) ×
          (Fin n → Fin r → ℝ) ↦
        fun i : Fin r ↦ F p (finProdFinEquiv (i, (0 : Fin 10)))) := by
      exact measurable_pi_lambda _ fun i ↦
        (measurable_pi_apply (finProdFinEquiv (i, (0 : Fin 10)))).comp hF
    exact (by fun_prop : Measurable (WithLp.toLp 2 :
      (Fin r → ℝ) → OuterWeightRowEuclideanSpace r)).comp hcoords
  have hvec : Measurable (fun p :
      (OuterWeightMatrixEnvironment n r × (Fin n → Fin r → ℝ)) ×
        (Fin n → Fin r → ℝ) ↦
      WithLp.toLp 2 (fun i : Fin r ↦
        F (p.1, outerWeightNormalFlatMap n r M p.1.1
          (outerWeightMatrixEuclideanCoordinates n r p.2))
          (finProdFinEquiv (i, (0 : Fin 10))))) := by
    exact hselect.comp hpair
  convert hvec using 1
  funext p
  ext i
  exact frozenChordSampledNormalJet_eq_environmentDependentNormalFamily
    p.1.1 p.1.2 target (outerWeightMatrixEuclideanCoordinates n r p.2)
    i 0 u v

/-- A fixed endpoint's literal small-ball event is jointly measurable in
the conditioning pair and the normal matrix. -/
theorem measurableSet_chordNode_jointBadAt
    (n r M : ℕ) (target : ℝ → ℝ) (htarget : Continuous target)
    (energyFloor : ℝ) (q : ℝ × ℝ) :
    MeasurableSet {p :
      (OuterWeightMatrixEnvironment n r × (Fin n → Fin r → ℝ)) ×
        (Fin n → Fin r → ℝ) |
      ‖chordNodeSampledNormalVector n r M p.1 target q.1 q.2 p.2‖ ^ 2 ≤
        energyFloor / 100} :=
  measurableSet_le (by
    exact ((measurable_chordNode_jointSampledNormalVector
      n r M target htarget q.1 q.2).norm.pow_const 2)) measurable_const

/-- The full finite grid-bad event is jointly measurable. -/
theorem measurableSet_chordNode_jointGridBad
    (n r M N : ℕ) (target : ℝ → ℝ) (htarget : Continuous target)
    (energyFloor : ℝ) :
    MeasurableSet {p :
      (OuterWeightMatrixEnvironment n r × (Fin n → Fin r → ℝ)) ×
        (Fin n → Fin r → ℝ) |
      ∃ q ∈ compactifiedChordEndpointGrid N,
        ‖chordNodeSampledNormalVector n r M p.1 target q.1 q.2 p.2‖ ^ 2 ≤
          energyFloor / 100} := by
  have hset : {p :
      (OuterWeightMatrixEnvironment n r × (Fin n → Fin r → ℝ)) ×
        (Fin n → Fin r → ℝ) |
      ∃ q ∈ compactifiedChordEndpointGrid N,
        ‖chordNodeSampledNormalVector n r M p.1 target q.1 q.2 p.2‖ ^ 2 ≤
          energyFloor / 100} =
      ⋃ q ∈ compactifiedChordEndpointGrid N,
        {p | ‖chordNodeSampledNormalVector n r M p.1 target q.1 q.2 p.2‖ ^ 2 ≤
          energyFloor / 100} := by
    ext p
    simp
  rw [hset]
  exact Finset.measurableSet_biUnion _ fun q _ ↦
    measurableSet_chordNode_jointBadAt n r M target htarget energyFloor q

#print axioms measurableSet_chordNode_jointGridBad

/-- A measurable exposed environment/phase event carrying the coefficient
energy floor at every node of the finite endpoint grid. -/
def chordNodePhaseGridEnergyFloorEvent (n r M N : ℕ)
    (target : RealTrigPolynomial) (energyFloor : ℝ) :
    Set (OuterWeightMatrixEnvironment n r × (Fin n → Fin r → ℝ)) :=
  {ep | ∀ q ∈ compactifiedChordEndpointGrid N,
    energyFloor ≤ ∑ k,
      chordNodeCoefficient (M := M) ep.1 ep.2 target.eval q.1 q.2 k ^ 2}

theorem measurableSet_chordNodePhaseGridEnergyFloorEvent
    (n r M N : ℕ) (target : RealTrigPolynomial) (energyFloor : ℝ) :
    MeasurableSet (chordNodePhaseGridEnergyFloorEvent n r M N target energyFloor) := by
  have hnode (q : ℝ × ℝ) : MeasurableSet
      {ep : OuterWeightMatrixEnvironment n r × (Fin n → Fin r → ℝ) |
        energyFloor ≤ ∑ k,
          chordNodeCoefficient (M := M) ep.1 ep.2 target.eval q.1 q.2 k ^ 2} := by
    have hcoeff (k : Fin n) : Measurable
        (fun ep : OuterWeightMatrixEnvironment n r × (Fin n → Fin r → ℝ) ↦
          chordNodeCoefficient (M := M) ep.1 ep.2 target.eval q.1 q.2 k) := by
      have h := measurable_outerWeightMatrixEnvironmentDependentFrozenHiddenTaylorCoefficient
        n r M 10 (outerWeightMatrixEnvironmentCompactifiedChordEndpointJetTest
          n r q.1 q.2) target.continuous_eval
        (measurable_uncurry_outerWeightMatrixEnvironmentCompactifiedChordEndpointJetTest
          n r q.1 q.2) 0 k
      exact h
    exact measurableSet_le measurable_const (Finset.measurable_sum _ fun k _ ↦
      (hcoeff k).pow_const 2)
  change MeasurableSet {ep : OuterWeightMatrixEnvironment n r × (Fin n → Fin r → ℝ) |
    ∀ q ∈ compactifiedChordEndpointGrid N,
      energyFloor ≤ ∑ k,
        chordNodeCoefficient (M := M) ep.1 ep.2 target.eval q.1 q.2 k ^ 2}
  have heq : {ep : OuterWeightMatrixEnvironment n r × (Fin n → Fin r → ℝ) |
      ∀ q ∈ compactifiedChordEndpointGrid N,
        energyFloor ≤ ∑ k,
          chordNodeCoefficient (M := M) ep.1 ep.2 target.eval q.1 q.2 k ^ 2} =
      ⋂ q ∈ compactifiedChordEndpointGrid N,
        {ep | energyFloor ≤ ∑ k,
          chordNodeCoefficient (M := M) ep.1 ep.2 target.eval q.1 q.2 k ^ 2} := by
    ext ep
    simp
  rw [heq]
  exact Finset.measurableSet_biInter _ fun q _ ↦ hnode q

#print axioms measurableSet_chordNodePhaseGridEnergyFloorEvent

/-- On the exposed finite-grid energy-floor event, the selected normal
conditional kernel charges the literal sampled grid-bad event by the
rank-dimensional Gaussian union bound. -/
theorem normalConditionalKernel_chordNode_jointGridBad_le
    {n r M N : ℕ} (hN : 0 < N) (hrank : 2 * (M + 3) < r)
    (target : RealTrigPolynomial) {energyFloor : ℝ}
    (hfloorPositive : 0 < energyFloor)
    (ep : OuterWeightMatrixEnvironment n r × (Fin n → Fin r → ℝ))
    (hep : ep ∈ chordNodePhaseGridEnergyFloorEvent n r M N target energyFloor) :
    (initializationOuterWeightMatrixEnvironmentHiddenTaylorNormalConditionalKernel
      n r M ep)
      {A | ∃ q ∈ compactifiedChordEndpointGrid N,
        ‖chordNodeSampledNormalVector n r M ep target.eval q.1 q.2 A‖ ^ 2 ≤
          energyFloor / 100} ≤
      ((N + 1) ^ 2 : ℕ) * ENNReal.ofReal (Real.exp (-(r : ℝ) / 32)) := by
  let κ := initializationOuterWeightMatrixEnvironmentHiddenTaylorNormalConditionalKernel
    n r M ep
  letI : IsMarkovKernel
      (initializationOuterWeightMatrixEnvironmentHiddenTaylorNormalConditionalKernel
        n r M) :=
    initializationOuterWeightMatrixEnvironmentHiddenTaylorNormalConditionalKernel_isMarkovKernel
      n r M
  haveI : IsProbabilityMeasure κ := by
    dsimp [κ]
    infer_instance
  let bad : ℝ × ℝ → Set (Fin n → Fin r → ℝ) := fun q ↦
    {A | ‖chordNodeSampledNormalVector n r M ep target.eval q.1 q.2 A‖ ^ 2 ≤
      energyFloor / 100}
  have hbad : ∀ q ∈ compactifiedChordEndpointGrid N, MeasurableSet (bad q) := by
    intro q _
    exact measurableSet_le
      ((measurable_chordNodeSampledNormalVector
        n r M ep target.eval q.1 q.2).norm.pow_const 2) measurable_const
  have houter : 0 < (outerWeightVariance r : ℝ) := by
    have hr : 0 < (r : ℝ) := by exact_mod_cast (by omega : 0 < r)
    rw [outerWeightVariance_coe]
    positivity
  have hnode : ∀ q ∈ compactifiedChordEndpointGrid N,
      κ (bad q) ≤ ENNReal.ofReal (Real.exp (-(r : ℝ) / 32)) := by
    intro q hq
    have henergy : energyFloor ≤ ∑ k,
        chordNodeCoefficient (M := M) ep.1 ep.2 target.eval q.1 q.2 k ^ 2 :=
      hep q hq
    let variance : NNReal := ⟨(outerWeightVariance r : ℝ) *
      ∑ k, chordNodeCoefficient (M := M) ep.1 ep.2 target.eval q.1 q.2 k ^ 2,
      le_of_lt (mul_pos houter (hfloorPositive.trans_le henergy))⟩
    have hvariancePositive : 0 < variance := by
      change 0 < (outerWeightVariance r : ℝ) *
        ∑ k, chordNodeCoefficient (M := M) ep.1 ep.2 target.eval q.1 q.2 k ^ 2
      exact mul_pos houter (hfloorPositive.trans_le henergy)
    have htail := measureReal_chordNode_sampledNorm_energyFloor_le
      n r M ep target.eval q.1 q.2 hrank variance hvariancePositive (by rfl)
      energyFloor henergy
    have hsample := measurable_chordNodeSampledNormalVector
      n r M ep target.eval q.1 q.2
    have hset : MeasurableSet {y : OuterWeightRowEuclideanSpace r |
        ‖y‖ ^ 2 ≤ energyFloor / 100} :=
      measurableSet_le (by fun_prop) measurable_const
    change κ ((chordNodeSampledNormalVector n r M ep target.eval q.1 q.2) ⁻¹'
      {y | ‖y‖ ^ 2 ≤ energyFloor / 100}) ≤ _
    rw [← Measure.map_apply hsample hset]
    rw [← MeasureTheory.ofReal_measureReal]
    exact ENNReal.ofReal_le_ofReal htail
  change κ (frozenChordGridNodeBadUnion N bad) ≤ _
  exact measure_frozenChordGridNodeBadUnion_le_exp_rank κ hN bad hbad hnode

#print axioms normalConditionalKernel_chordNode_jointGridBad_le

/-- Integrating the concrete phase-exposed normal-grid small-ball estimate
over initialization leaves only the probability of the exposed energy-floor
event's complement and the quadratic-grid Gaussian charge. -/
theorem measure_initialization_chordNode_gridBad_le_energyFloorComplement_add
    {n r M N : ℕ} (hN : 0 < N) (hrank : 2 * (M + 3) < r)
    (target : RealTrigPolynomial) {energyFloor : ℝ}
    (hfloorPositive : 0 < energyFloor) :
    let X : (InitializationCoordinate n r → ℝ) →
        OuterWeightMatrixEnvironment n r × (Fin n → Fin r → ℝ) := fun z ↦
      (outerWeightMatrixEnvironmentTuple n r z,
        (initializationOuterWeightMatrixEnvironmentHiddenTaylorProjectionPairFunctional
          n r M z).fst)
    let Y : (InitializationCoordinate n r → ℝ) → (Fin n → Fin r → ℝ) := fun z ↦
      (initializationOuterWeightMatrixEnvironmentHiddenTaylorProjectionPairFunctional
        n r M z).snd
    (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
      {z | ∃ q ∈ compactifiedChordEndpointGrid N,
        ‖chordNodeSampledNormalVector n r M (X z) target.eval q.1 q.2 (Y z)‖ ^ 2 ≤
          energyFloor / 100} ≤
      ((initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).map X)
        (chordNodePhaseGridEnergyFloorEvent n r M N target energyFloor)ᶜ +
      ((N + 1) ^ 2 : ℕ) * ENNReal.ofReal (Real.exp (-(r : ℝ) / 32)) := by
  intro X Y
  let μ : Measure (InitializationCoordinate n r → ℝ) := initializationProbabilitySpace n r
  let κ := initializationOuterWeightMatrixEnvironmentHiddenTaylorNormalConditionalKernel n r M
  let A := chordNodePhaseGridEnergyFloorEvent n r M N target energyFloor
  let E : Set ((OuterWeightMatrixEnvironment n r × (Fin n → Fin r → ℝ)) ×
      (Fin n → Fin r → ℝ)) :=
    {p | ∃ q ∈ compactifiedChordEndpointGrid N,
      ‖chordNodeSampledNormalVector n r M p.1 target.eval q.1 q.2 p.2‖ ^ 2 ≤
        energyFloor / 100}
  let _ : IsMarkovKernel κ :=
    initializationOuterWeightMatrixEnvironmentHiddenTaylorNormalConditionalKernel_isMarkovKernel
      n r M
  have hcond : HasCondDistrib Y X κ μ := by
    exact initializationOuterWeightMatrixEnvironmentHiddenTaylorNormal_hasCondDistrib_given_environment_phase
      n r M
  have hA : MeasurableSet A :=
    measurableSet_chordNodePhaseGridEnergyFloorEvent n r M N target energyFloor
  have hE : MeasurableSet E :=
    measurableSet_chordNode_jointGridBad n r M N target.eval target.continuous_eval energyFloor
  have hκ : ∀ᵐ ep ∂μ.map X, ep ∈ A → κ ep (Prod.mk ep ⁻¹' E) ≤
      ((N + 1) ^ 2 : ℕ) * ENNReal.ofReal (Real.exp (-(r : ℝ) / 32)) := by
    filter_upwards [] with ep
    intro hep
    change κ ep {B | ∃ q ∈ compactifiedChordEndpointGrid N,
      ‖chordNodeSampledNormalVector n r M ep target.eval q.1 q.2 B‖ ^ 2 ≤
        energyFloor / 100} ≤ _
    exact normalConditionalKernel_chordNode_jointGridBad_le
      hN hrank target hfloorPositive ep hep
  have hbound :=
    HasCondDistrib.measure_preimage_pair_le_measure_map_compl_add_of_ae_on
      hcond hA hE hκ
  exact hbound

#print axioms measure_initialization_chordNode_gridBad_le_energyFloorComplement_add

/-- The existing shared energy event implies the finite-grid exposed energy
floor, so its single complement charge can replace the abstract conditioning
event's complement in the unconditional estimate. -/
theorem measure_initialization_chordNode_gridBad_le_sharedComplement_add
    {n r M N : ℕ} (hN : 0 < N) (hrank : 2 * (M + 3) < r)
    (target : RealTrigPolynomial)
    {energyFloor amplitudeCap residualCap B A W H L : ℝ}
    (hfloorPositive : 0 < energyFloor) :
    let X : (InitializationCoordinate n r → ℝ) →
        OuterWeightMatrixEnvironment n r × (Fin n → Fin r → ℝ) := fun z ↦
      (outerWeightMatrixEnvironmentTuple n r z,
        (initializationOuterWeightMatrixEnvironmentHiddenTaylorProjectionPairFunctional
          n r M z).fst)
    let Y : (InitializationCoordinate n r → ℝ) → (Fin n → Fin r → ℝ) := fun z ↦
      (initializationOuterWeightMatrixEnvironmentHiddenTaylorProjectionPairFunctional
        n r M z).snd
    (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
      {z | ∃ q ∈ compactifiedChordEndpointGrid N,
        ‖chordNodeSampledNormalVector n r M (X z) target.eval q.1 q.2 (Y z)‖ ^ 2 ≤
          energyFloor / 100} ≤
      (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
        (initializationCompactifiedActualScoreSharedEnergyBandEvent
          n r M target energyFloor amplitudeCap residualCap B A W H L)ᶜ +
      ((N + 1) ^ 2 : ℕ) * ENNReal.ofReal (Real.exp (-(r : ℝ) / 32)) := by
  intro X Y
  let μ : Measure (InitializationCoordinate n r → ℝ) := initializationProbabilitySpace n r
  let Aphase := chordNodePhaseGridEnergyFloorEvent n r M N target energyFloor
  have hX : Measurable X :=
    (measurable_outerWeightMatrixEnvironmentTuple n r).prodMk
      (measurable_fst.comp
        (measurable_initializationOuterWeightMatrixEnvironmentHiddenTaylorProjectionPairFunctional
          n r M))
  have hA : MeasurableSet Aphase :=
    measurableSet_chordNodePhaseGridEnergyFloorEvent n r M N target energyFloor
  have hsubset : initializationCompactifiedActualScoreSharedEnergyBandEvent
      n r M target energyFloor amplitudeCap residualCap B A W H L ⊆ X ⁻¹' Aphase := by
    intro z hz
    intro q hq
    exact chordNode_coefficient_energy_ge_on_sharedEvent_grid hN target z hz hq
  have hcharge : (μ.map X) Aphaseᶜ ≤
      μ (initializationCompactifiedActualScoreSharedEnergyBandEvent
        n r M target energyFloor amplitudeCap residualCap B A W H L)ᶜ := by
    rw [Measure.map_apply hX hA.compl]
    apply measure_mono
    intro z hz hshared
    exact hz (hsubset hshared)
  have hbase := measure_initialization_chordNode_gridBad_le_energyFloorComplement_add
    (n := n) (r := r) (M := M) (N := N) hN hrank target hfloorPositive
  change μ _ ≤ (μ.map X) Aphaseᶜ + _ at hbase
  exact hbase.trans (add_le_add hcharge le_rfl)

#print axioms measure_initialization_chordNode_gridBad_le_sharedComplement_add

/-- The selected normal matrix and original outer matrix drive exactly the
same sampled normal chord vector, pointwise in the initialization outcome. -/
theorem chordNode_actualNormalMatrix_sample_eq_actualOuterMatrix
    (n r M : ℕ) (z : InitializationCoordinate n r → ℝ)
    (target : ℝ → ℝ) (u v : ℝ) :
    let ep : OuterWeightMatrixEnvironment n r × (Fin n → Fin r → ℝ) :=
      (outerWeightMatrixEnvironmentTuple n r z,
        (initializationOuterWeightMatrixEnvironmentHiddenTaylorProjectionPairFunctional
          n r M z).fst)
    chordNodeSampledNormalVector n r M ep target u v
      (initializationOuterWeightMatrixEnvironmentHiddenTaylorProjectionPairFunctional
        n r M z).snd =
    chordNodeSampledNormalVector n r M ep target u v
      (initializationOuterWeightMatrix n r z) := by
  intro ep
  let x := outerWeightMatrixEuclideanCoordinates n r (initializationOuterWeightMatrix n r z)
  have hnormal :
      (initializationOuterWeightMatrixEnvironmentHiddenTaylorProjectionPairFunctional
        n r M z).snd =
      outerWeightNormalFlatMap n r M ep.1 x := by
    funext k i
    rfl
  have hraw : chordNodeFlatMatrix n r x = initializationOuterWeightMatrix n r z := by
    funext k i
    rfl
  rw [hnormal, ← hraw]
  exact chordNodeSampledNormalVector_normalFlatMap_eq_flatMatrix
    n r M ep target u v x

#print axioms chordNode_actualNormalMatrix_sample_eq_actualOuterMatrix

/-- The unconditional small-ball bound for the literal sampled chord vector
driven by the original outer-weight matrix, with one shared-event complement
charge and the exact quadratic grid factor. -/
theorem measure_initialization_actualOuterChordNode_gridBad_le_sharedComplement_add
    {n r M N : ℕ} (hN : 0 < N) (hrank : 2 * (M + 3) < r)
    (target : RealTrigPolynomial)
    {energyFloor amplitudeCap residualCap B A W H L : ℝ}
    (hfloorPositive : 0 < energyFloor) :
    let X : (InitializationCoordinate n r → ℝ) →
        OuterWeightMatrixEnvironment n r × (Fin n → Fin r → ℝ) := fun z ↦
      (outerWeightMatrixEnvironmentTuple n r z,
        (initializationOuterWeightMatrixEnvironmentHiddenTaylorProjectionPairFunctional
          n r M z).fst)
    (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
      {z | ∃ q ∈ compactifiedChordEndpointGrid N,
        ‖chordNodeSampledNormalVector n r M (X z) target.eval q.1 q.2
          (initializationOuterWeightMatrix n r z)‖ ^ 2 ≤ energyFloor / 100} ≤
      (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
        (initializationCompactifiedActualScoreSharedEnergyBandEvent
          n r M target energyFloor amplitudeCap residualCap B A W H L)ᶜ +
      ((N + 1) ^ 2 : ℕ) * ENNReal.ofReal (Real.exp (-(r : ℝ) / 32)) := by
  intro X
  have hbase := measure_initialization_chordNode_gridBad_le_sharedComplement_add
    (n := n) (r := r) (M := M) (N := N) (amplitudeCap := amplitudeCap)
    (residualCap := residualCap) (B := B) (A := A) (W := W) (H := H) (L := L)
    hN hrank target hfloorPositive
  convert hbase using 1
  congr 1
  ext z
  constructor
  · rintro ⟨q, hq, hsmall⟩
    refine ⟨q, hq, ?_⟩
    dsimp only [X] at hsmall ⊢
    rw [chordNode_actualNormalMatrix_sample_eq_actualOuterMatrix
      n r M z target.eval q.1 q.2]
    exact hsmall
  · rintro ⟨q, hq, hsmall⟩
    refine ⟨q, hq, ?_⟩
    dsimp only [X] at hsmall ⊢
    rw [← chordNode_actualNormalMatrix_sample_eq_actualOuterMatrix
      n r M z target.eval q.1 q.2]
    exact hsmall

#print axioms measure_initialization_actualOuterChordNode_gridBad_le_sharedComplement_add

end

end MMNNTrain
