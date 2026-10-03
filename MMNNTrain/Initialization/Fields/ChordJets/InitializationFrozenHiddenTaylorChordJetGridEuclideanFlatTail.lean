import MMNNTrain.Initialization.Fields.ChordJets.InitializationFrozenHiddenTaylorChordJetGridFlatGaussianUnionTail
import MMNNTrain.Initialization.Fields.ChordJets.InitializationFrozenHiddenTaylorChordJetActualFlatGoodEvent

/-!
# Grid small-ball charge under the Euclidean flat Gaussian law

The grid-bad component of the actual flat good-source event is the image of
the product-Gaussian grid-bad event under the coordinate `ℓ²` equivalence.
-/

namespace MMNNTrain

open MeasureTheory ProbabilityTheory Set

noncomputable section

/-- The literal sampled-normal small-ball event at one Euclidean flat-source
grid node. -/
def chordNodeEuclideanFlatBadAt (n r M : ℕ)
    (ep : OuterWeightMatrixEnvironment n r × (Fin n → Fin r → ℝ))
    (target : ℝ → ℝ) (energyFloor : ℝ) (q : ℝ × ℝ) :
    Set (EuclideanSpace ℝ (Fin n × Fin r)) :=
  {x | ‖chordNodeSampledNormalVector n r M ep target q.1 q.2
    (chordNodeFlatMatrix n r x)‖ ^ 2 ≤ energyFloor / 100}

theorem measurableSet_chordNodeEuclideanFlatBadAt (n r M : ℕ)
    (ep : OuterWeightMatrixEnvironment n r × (Fin n → Fin r → ℝ))
    (target : ℝ → ℝ) (energyFloor : ℝ) (q : ℝ × ℝ) :
    MeasurableSet (chordNodeEuclideanFlatBadAt n r M ep target energyFloor q) := by
  unfold chordNodeEuclideanFlatBadAt
  have hsample : Measurable (fun x ↦ chordNodeSampledNormalVector
      n r M ep target q.1 q.2 (chordNodeFlatMatrix n r x)) :=
    (measurable_chordNodeSampledNormalVector n r M ep target q.1 q.2).comp
      (measurable_chordNodeFlatMatrix n r)
  exact measurableSet_le (by fun_prop) measurable_const

/-- The two grid-union events are exactly related by the coordinate map. -/
theorem preimage_chordNodeEuclideanFlatBadUnion_eq_piGaussianBadUnion
    (n r M N : ℕ)
    (ep : OuterWeightMatrixEnvironment n r × (Fin n → Fin r → ℝ))
    (target : ℝ → ℝ) (energyFloor : ℝ) :
    (WithLp.toLp 2 : (Fin n × Fin r → ℝ) →
      EuclideanSpace ℝ (Fin n × Fin r)) ⁻¹'
        frozenChordGridNodeBadUnion N
          (chordNodeEuclideanFlatBadAt n r M ep target energyFloor) =
      frozenChordGridNodeBadUnion N
        (chordNodePiGaussianBadAt n r M ep target energyFloor) := by
  ext x
  rfl

#print axioms preimage_chordNodeEuclideanFlatBadUnion_eq_piGaussianBadUnion

/-- The exact grid-bad component in the actual flat good-source event is
the Euclidean event defined here. -/
theorem frozenChordJetActualScoreFlatGoodSourceEvent_eq_chart_inter_gridGood
    {n r M : ℕ} (z : InitializationCoordinate n r → ℝ)
    (hn : 0 < n) (hfrequency : ∀ j,
      |(fixedParametersOfUniformFixedBlock (r := r)
        (uniformFixedBlockFromOuterWeightMatrixEnvironment n r
          (outerWeightMatrixEnvironmentTuple n r z))).innerFrequency j| ≤ 1)
    (target : RealTrigPolynomial) (K energyFloor : ℝ) (N : ℕ) :
    let e := outerWeightMatrixEnvironmentTuple n r z
    let projected : Fin n → Fin r → ℝ := fun k ↦
      (outerWeightMatrixEnvironmentHiddenTaylorProjectionMatrix n r M e).mulVec
        (initializationOuterWeightMatrix n r z k)
    let ep : OuterWeightMatrixEnvironment n r × (Fin n → Fin r → ℝ) :=
      (e, projected)
    frozenChordJetActualScoreFlatGoodSourceEvent (M := M) z hn hfrequency
      target K energyFloor N =
    frozenChordJetUniformC1GoodSourceEvent (M := M)
      (fixedParametersOfUniformFixedBlock (r := r)
        (uniformFixedBlockFromOuterWeightMatrixEnvironment n r e)) hn hfrequency
      e projected target.eval target.continuous_eval K ∩
    (frozenChordGridNodeBadUnion N
      (chordNodeEuclideanFlatBadAt n r M ep target.eval energyFloor))ᶜ := by
  intro e projected ep
  rfl

/-- The grid-bad component of the actual flat-source good event has the
quadratic-grid rank-tail charge under the Euclidean flat Gaussian law. -/
theorem measure_chordNodeEuclideanFlat_gridBadUnion_le_exp_rank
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
    (chordNodeFlatGaussianLaw n r)
      (frozenChordGridNodeBadUnion N
        (chordNodeEuclideanFlatBadAt n r M ep target.eval energyFloor)) ≤
      ((N + 1) ^ 2 : ℕ) * ENNReal.ofReal (Real.exp (-(r : ℝ) / 32)) := by
  intro ep
  have hmeas : MeasurableSet (frozenChordGridNodeBadUnion N
      (chordNodeEuclideanFlatBadAt n r M ep target.eval energyFloor)) :=
    measurableSet_frozenChordGridNodeBadUnion N _ (by
      intro q _
      exact measurableSet_chordNodeEuclideanFlatBadAt n r M ep target.eval energyFloor q)
  have htoLp : Measurable (WithLp.toLp 2 :
      (Fin n × Fin r → ℝ) → EuclideanSpace ℝ (Fin n × Fin r)) := by fun_prop
  change ((Measure.pi (fun _ : Fin n × Fin r ↦
    gaussianReal 0 (outerWeightVariance r))).map (WithLp.toLp 2)) _ ≤ _
  rw [Measure.map_apply htoLp hmeas,
    preimage_chordNodeEuclideanFlatBadUnion_eq_piGaussianBadUnion]
  exact measure_chordNodePiGaussian_gridBadUnion_le_exp_rank
    hN hrank target hfloorPositive z hz

#print axioms measure_chordNodeEuclideanFlat_gridBadUnion_le_exp_rank

/-- The same flat-source charge applies when the exposed state lies in the
augmented shared event used by the chart norm estimate. -/
theorem measure_chordNodeEuclideanFlat_gridBadUnion_le_exp_rank_of_augmentedSharedEvent
    {n r M N : ℕ} (hN : 0 < N) (hrank : 2 * (M + 3) < r)
    (target : RealTrigPolynomial)
    {energyFloor amplitudeCap residualCap B A W H L : ℝ}
    (hfloorPositive : 0 < energyFloor)
    (z : InitializationCoordinate n r → ℝ)
    (hz : z ∈ initializationFrozenChordJetSharedTotalAmplitudeEnergyEvent
      n r M target energyFloor amplitudeCap residualCap B A W H L) :
    let ep : OuterWeightMatrixEnvironment n r × (Fin n → Fin r → ℝ) :=
      (outerWeightMatrixEnvironmentTuple n r z,
        (initializationOuterWeightMatrixEnvironmentHiddenTaylorProjectionPairFunctional
          n r M z).fst)
    (chordNodeFlatGaussianLaw n r)
      (frozenChordGridNodeBadUnion N
        (chordNodeEuclideanFlatBadAt n r M ep target.eval energyFloor)) ≤
      ((N + 1) ^ 2 : ℕ) * ENNReal.ofReal (Real.exp (-(r : ℝ) / 32)) := by
  exact measure_chordNodeEuclideanFlat_gridBadUnion_le_exp_rank
    hN hrank target hfloorPositive z hz.1

#print axioms measure_chordNodeEuclideanFlat_gridBadUnion_le_exp_rank_of_augmentedSharedEvent

end

end MMNNTrain
