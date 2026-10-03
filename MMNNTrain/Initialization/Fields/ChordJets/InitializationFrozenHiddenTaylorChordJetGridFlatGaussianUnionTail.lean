import MMNNTrain.Initialization.Fields.ChordJets.InitializationFrozenHiddenTaylorChordJetNodeFlatSourceTail
import MMNNTrain.Initialization.Fields.ChordJets.InitializationFrozenHiddenTaylorChordJetGridNodeUnionTail

/-!
# Flat Gaussian small-ball union over the compactified chord grid

For one exposed initialization state in the shared coefficient-energy event,
every endpoint-grid node has the same positive energy floor.  The fixed-node
rank-dimensional lower tail therefore pays only the exact quadratic grid
cardinality.
-/

namespace MMNNTrain

open MeasureTheory ProbabilityTheory Set

noncomputable section

/-- The raw independent Gaussian source event where the literal sampled
normal chord vector is too small at one specified endpoint. -/
def chordNodePiGaussianBadAt (n r M : ℕ)
    (ep : OuterWeightMatrixEnvironment n r × (Fin n → Fin r → ℝ))
    (target : ℝ → ℝ) (energyFloor : ℝ) (q : ℝ × ℝ) :
    Set (Fin n × Fin r → ℝ) :=
  {z | ‖chordNodeSampledNormalVector n r M ep target q.1 q.2
    (chordNodeFlatMatrix n r (WithLp.toLp 2 z))‖ ^ 2 ≤ energyFloor / 100}

theorem measurableSet_chordNodePiGaussianBadAt
    (n r M : ℕ)
    (ep : OuterWeightMatrixEnvironment n r × (Fin n → Fin r → ℝ))
    (target : ℝ → ℝ) (energyFloor : ℝ) (q : ℝ × ℝ) :
    MeasurableSet (chordNodePiGaussianBadAt n r M ep target energyFloor q) := by
  unfold chordNodePiGaussianBadAt
  have htoLp : Measurable (WithLp.toLp 2 :
      (Fin n × Fin r → ℝ) → EuclideanSpace ℝ (Fin n × Fin r)) := by fun_prop
  have hsample : Measurable (fun z : Fin n × Fin r → ℝ ↦
      chordNodeSampledNormalVector n r M ep target q.1 q.2
        (chordNodeFlatMatrix n r (WithLp.toLp 2 z))) :=
    ((measurable_chordNodeSampledNormalVector n r M ep target q.1 q.2).comp
      (measurable_chordNodeFlatMatrix n r)).comp htoLp
  exact measurableSet_le (by fun_prop) measurable_const

/-- For every grid endpoint, the shared event supplies the coefficient
energy floor needed by the fixed-node Gaussian bound. -/
theorem chordNode_coefficient_energy_ge_on_sharedEvent_grid
    {n r M N : ℕ} (hN : 0 < N) (target : RealTrigPolynomial)
    {energyFloor amplitudeCap residualCap B A W H L : ℝ}
    (z : InitializationCoordinate n r → ℝ)
    (hz : z ∈ initializationCompactifiedActualScoreSharedEnergyBandEvent
      n r M target energyFloor amplitudeCap residualCap B A W H L)
    {q : ℝ × ℝ} (hq : q ∈ compactifiedChordEndpointGrid N) :
    energyFloor ≤ ∑ k,
      chordNodeCoefficient (M := M)
        (outerWeightMatrixEnvironmentTuple n r z)
        (initializationOuterWeightMatrixEnvironmentHiddenTaylorProjectionPairFunctional
          n r M z).fst target.eval q.1 q.2 k ^ 2 := by
  let p : CompactifiedChordEndpoint := ⟨q, by
    rcases Finset.mem_product.mp hq with ⟨hq₁, hq₂⟩
    exact ⟨mem_Icc_of_mem_compactifiedChordSourceGrid hN hq₁,
      mem_Icc_of_mem_compactifiedChordSourceGrid hN hq₂⟩⟩
  simpa only [chordNodeCoefficient, p] using
    frozenChordCoefficient_zero_energy_ge_on_sharedEvent target z hz p

#print axioms chordNode_coefficient_energy_ge_on_sharedEvent_grid

/-- The actual raw flat Gaussian source has a quadratic-grid small-ball
charge, with no assumed node tail or law identity. -/
theorem measure_chordNodePiGaussian_gridBadUnion_le_exp_rank
    {n r M N : ℕ} (hN : 0 < N) (hrank : 2 * (M + 3) < r)
    (target : RealTrigPolynomial)
    {energyFloor amplitudeCap residualCap B A W H L : ℝ}
    (hfloorPositive : 0 < energyFloor)
    (z : InitializationCoordinate n r → ℝ)
    (hz : z ∈ initializationCompactifiedActualScoreSharedEnergyBandEvent
      n r M target energyFloor amplitudeCap residualCap B A W H L) :
    let ep : OuterWeightMatrixEnvironment n r × (Fin n → Fin r → ℝ) :=
      (outerWeightMatrixEnvironmentTuple n r z,
        (initializationOuterWeightMatrixEnvironmentHiddenTaylorProjectionPairFunctional
          n r M z).fst)
    (Measure.pi (fun _ : Fin n × Fin r ↦
      gaussianReal 0 (outerWeightVariance r)))
      (frozenChordGridNodeBadUnion N
        (chordNodePiGaussianBadAt n r M ep target.eval energyFloor)) ≤
      ((N + 1) ^ 2 : ℕ) * ENNReal.ofReal (Real.exp (-(r : ℝ) / 32)) := by
  intro ep
  let μ : Measure (Fin n × Fin r → ℝ) :=
    Measure.pi (fun _ : Fin n × Fin r ↦ gaussianReal 0 (outerWeightVariance r))
  let bad := chordNodePiGaussianBadAt n r M ep target.eval energyFloor
  have hbad : ∀ q ∈ compactifiedChordEndpointGrid N, MeasurableSet (bad q) := by
    intro q _
    exact measurableSet_chordNodePiGaussianBadAt n r M ep target.eval energyFloor q
  have hnode : ∀ q ∈ compactifiedChordEndpointGrid N,
      μ (bad q) ≤ ENNReal.ofReal (Real.exp (-(r : ℝ) / 32)) := by
    intro q hq
    have henergy : energyFloor ≤ ∑ k,
        chordNodeCoefficient (M := M) ep.1 ep.2 target.eval q.1 q.2 k ^ 2 := by
      exact chordNode_coefficient_energy_ge_on_sharedEvent_grid
        hN target z hz hq
    have houter : 0 < (outerWeightVariance r : ℝ) := by
      have hr : 0 < (r : ℝ) := by exact_mod_cast (by omega : 0 < r)
      rw [outerWeightVariance_coe]
      positivity
    let variance : NNReal := ⟨(outerWeightVariance r : ℝ) *
      ∑ k, chordNodeCoefficient (M := M) ep.1 ep.2 target.eval q.1 q.2 k ^ 2,
      le_of_lt (mul_pos houter (hfloorPositive.trans_le henergy))⟩
    have hvariancePositive : 0 < variance := by
      change 0 < (outerWeightVariance r : ℝ) *
        ∑ k, chordNodeCoefficient (M := M) ep.1 ep.2 target.eval q.1 q.2 k ^ 2
      exact mul_pos houter (hfloorPositive.trans_le henergy)
    have htail := measureReal_chordNode_piGaussian_sampledNorm_energyFloor_le
      n r M ep target.eval q.1 q.2 hrank variance hvariancePositive (by rfl)
      energyFloor henergy
    have htoLp : Measurable (WithLp.toLp 2 :
        (Fin n × Fin r → ℝ) → EuclideanSpace ℝ (Fin n × Fin r)) := by fun_prop
    have hsample : Measurable (fun z : Fin n × Fin r → ℝ ↦
        chordNodeSampledNormalVector n r M ep target.eval q.1 q.2
          (chordNodeFlatMatrix n r (WithLp.toLp 2 z))) :=
      ((measurable_chordNodeSampledNormalVector n r M ep target.eval q.1 q.2).comp
        (measurable_chordNodeFlatMatrix n r)).comp htoLp
    have hset : MeasurableSet {y : OuterWeightRowEuclideanSpace r |
        ‖y‖ ^ 2 ≤ energyFloor / 100} :=
      measurableSet_le (by fun_prop) measurable_const
    change μ ((fun z ↦ chordNodeSampledNormalVector n r M ep target.eval q.1 q.2
      (chordNodeFlatMatrix n r (WithLp.toLp 2 z))) ⁻¹'
        {y | ‖y‖ ^ 2 ≤ energyFloor / 100}) ≤ _
    rw [← Measure.map_apply hsample hset]
    rw [← MeasureTheory.ofReal_measureReal]
    exact ENNReal.ofReal_le_ofReal htail
  exact measure_frozenChordGridNodeBadUnion_le_exp_rank μ hN bad hbad hnode

#print axioms measure_chordNodePiGaussian_gridBadUnion_le_exp_rank

end

end MMNNTrain
