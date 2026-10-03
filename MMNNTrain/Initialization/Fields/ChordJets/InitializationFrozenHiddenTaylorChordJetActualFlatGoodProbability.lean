import MMNNTrain.Initialization.Fields.ChordJets.InitializationFrozenHiddenTaylorChordJetActualFlatGoodEvent
import MMNNTrain.Initialization.Fields.FrozenTaylor.InitializationFrozenHiddenTaylorCoefficientTangential
import MMNNTrain.Initialization.Fields.ChordJets.InitializationFrozenHiddenTaylorChordJetGridEuclideanFlatTail

/-!
# Conditional probability of the flat-source literal-score good event

The chart upper tail and the concrete grid-node lower tail are charged once
each under the same independent flat Gaussian source law.
-/

namespace MMNNTrain

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

noncomputable section

/-- The frozen residual test, hence the chart energy budget, is unchanged
when the phase matrix is replaced by its hidden-Taylor tangential projection. -/
theorem frozenChordJetChartCoefficientBudget_tangential_eq
    (n r M : ℕ) (e : OuterWeightMatrixEnvironment n r)
    (A : Fin n → Fin r → ℝ) (target : ℝ → ℝ)
    (htarget : Continuous target) :
    frozenChordJetChartCoefficientBudget (M := M) e
      (fun k ↦ (outerWeightMatrixEnvironmentHiddenTaylorProjectionMatrix n r M e).mulVec
        (A k)) target htarget =
      frozenChordJetChartCoefficientBudget (M := M) e A target htarget := by
  have hresidual :
      outerWeightMatrixEnvironmentFrozenHiddenTaylorResidualSectionL2 n r M e
        (fun k ↦ (outerWeightMatrixEnvironmentHiddenTaylorProjectionMatrix n r M e).mulVec
          (A k)) target (fun _ ↦ 1) htarget continuous_const =
      outerWeightMatrixEnvironmentFrozenHiddenTaylorResidualSectionL2 n r M e
        A target (fun _ ↦ 1) htarget continuous_const := by
    apply Lp.ext
    filter_upwards
      [outerWeightMatrixEnvironmentFrozenHiddenTaylorResidualSectionL2_coeFn_ae
        n r M e (fun k ↦
          (outerWeightMatrixEnvironmentHiddenTaylorProjectionMatrix n r M e).mulVec
            (A k)) target (fun _ ↦ 1) htarget continuous_const,
       outerWeightMatrixEnvironmentFrozenHiddenTaylorResidualSectionL2_coeFn_ae
        n r M e A target (fun _ ↦ 1) htarget continuous_const]
      with x hleft hright
    rw [hleft, hright]
    unfold outerWeightMatrixEnvironmentFrozenHiddenTaylorResidualSection
    rw [outerWeightMatrixEnvironmentFrozenHiddenTaylorResidual_tangential_eq]
  unfold frozenChordJetChartCoefficientBudget
  rw [hresidual]

/-- Under the explicit concrete grid-node union charge, the intersection of
chart control and node avoidance fails with the sum of the two Gaussian tails. -/
theorem measure_chordJetActualScoreFlatGoodSourceEvent_compl_le_of_gridUnion
    {n r M N : ℕ} (hn : 0 < n) (hr : 0 < r) (target : RealTrigPolynomial)
    {energyFloor amplitudeCap residualCap B A W H L K : ℝ}
    (hR : 0 ≤ residualCap) (hK : 0 < K)
    (hcalibration : 10 * residualCap ^ 2 ≤ 3 * K)
    (z : InitializationCoordinate n r → ℝ)
    (hz : z ∈ initializationFrozenChordJetSharedTotalAmplitudeEnergyEvent
      n r M target energyFloor amplitudeCap residualCap B A W H L)
    (hnode :
      let e := outerWeightMatrixEnvironmentTuple n r z
      let projected : Fin n → Fin r → ℝ := fun k ↦
        (outerWeightMatrixEnvironmentHiddenTaylorProjectionMatrix n r M e).mulVec
          (initializationOuterWeightMatrix n r z k)
      let ep : OuterWeightMatrixEnvironment n r × (Fin n → Fin r → ℝ) := (e, projected)
      (chordNodeFlatGaussianLaw n r)
        (frozenChordGridNodeBadUnion N (fun q ↦
          {x | ‖chordNodeSampledNormalVector n r M ep target.eval q.1 q.2
            (chordNodeFlatMatrix n r x)‖ ^ 2 ≤ energyFloor / 100})) ≤
        ((N + 1) ^ 2 : ℕ) * ENNReal.ofReal (Real.exp (-(r : ℝ) / 32))) :
    (chordNodeFlatGaussianLaw n r)
      (frozenChordJetActualScoreFlatGoodSourceEvent (M := M) z hn
        (initializationCompactifiedActualScoreSharedEnergyBandEvent_chart_caps
          hn.ne' target z hz.1).1 target K energyFloor N)ᶜ ≤
      ENNReal.ofReal (Real.exp (-(r : ℝ))) +
        ((N + 1) ^ 2 : ℕ) * ENNReal.ofReal (Real.exp (-(r : ℝ) / 32)) := by
  let μ := chordNodeFlatGaussianLaw n r
  have hprob : IsProbabilityMeasure μ := by
    dsimp [μ, chordNodeFlatGaussianLaw]
    exact Measure.isProbabilityMeasure_map (by fun_prop)
  let _ : IsProbabilityMeasure μ := hprob
  let e := outerWeightMatrixEnvironmentTuple n r z
  let A := initializationOuterWeightMatrix n r z
  let projected : Fin n → Fin r → ℝ := fun k ↦
    (outerWeightMatrixEnvironmentHiddenTaylorProjectionMatrix n r M e).mulVec (A k)
  let ep : OuterWeightMatrixEnvironment n r × (Fin n → Fin r → ℝ) := (e, projected)
  let hf := (initializationCompactifiedActualScoreSharedEnergyBandEvent_chart_caps
    hn.ne' target z hz.1).1
  let chart := frozenChordJetUniformC1GoodSourceEvent (M := M)
    (fixedParametersOfUniformFixedBlock (r := r)
      (uniformFixedBlockFromOuterWeightMatrixEnvironment n r e)) hn hf
    e projected target.eval target.continuous_eval K
  let bad := frozenChordGridNodeBadUnion N (fun q ↦
    {x | ‖chordNodeSampledNormalVector n r M ep target.eval q.1 q.2
      (chordNodeFlatMatrix n r x)‖ ^ 2 ≤ energyFloor / 100})
  have hbudget : frozenChordJetChartCoefficientBudget (M := M)
      e projected target.eval target.continuous_eval ≤ 3 * K := by
    rw [frozenChordJetChartCoefficientBudget_tangential_eq n r M e A]
    exact (frozenChordJetChartCoefficientBudget_le_of_sharedTotalAmplitudeEnergyEvent
      hn.ne' target hR z hz).trans hcalibration
  have hchart : μ chartᶜ ≤ ENNReal.ofReal (Real.exp (-(r : ℝ))) := by
    have hreal := frozenChordJetUniformC1GoodSourceEvent_compl_prob_le
      (fixedParametersOfUniformFixedBlock (r := r)
        (uniformFixedBlockFromOuterWeightMatrixEnvironment n r e))
      hn hr hf e projected target.eval target.continuous_eval hK hbudget
    change μ.real chartᶜ ≤ _ at hreal
    rw [← MeasureTheory.ofReal_measureReal (by finiteness)]
    exact ENNReal.ofReal_le_ofReal hreal
  change μ bad ≤ _ at hnode
  change μ (chart ∩ badᶜ)ᶜ ≤ _
  simp only [Set.compl_inter, compl_compl]
  exact (measure_union_le _ _).trans (add_le_add hchart hnode)

/-- For a positive shared coefficient floor and separated normal rank, the
literal flat-source good event has the combined conditional Gaussian charge. -/
theorem measure_chordJetActualScoreFlatGoodSourceEvent_compl_le
    {n r M N : ℕ} (hn : 0 < n) (hr : 0 < r)
    (hN : 0 < N) (hrank : 2 * (M + 3) < r)
    (target : RealTrigPolynomial)
    {energyFloor amplitudeCap residualCap B A W H L K : ℝ}
    (hfloorPositive : 0 < energyFloor)
    (hR : 0 ≤ residualCap) (hK : 0 < K)
    (hcalibration : 10 * residualCap ^ 2 ≤ 3 * K)
    (z : InitializationCoordinate n r → ℝ)
    (hz : z ∈ initializationFrozenChordJetSharedTotalAmplitudeEnergyEvent
      n r M target energyFloor amplitudeCap residualCap B A W H L) :
    (chordNodeFlatGaussianLaw n r)
      (frozenChordJetActualScoreFlatGoodSourceEvent (M := M) z hn
        (initializationCompactifiedActualScoreSharedEnergyBandEvent_chart_caps
          hn.ne' target z hz.1).1 target K energyFloor N)ᶜ ≤
      ENNReal.ofReal (Real.exp (-(r : ℝ))) +
        ((N + 1) ^ 2 : ℕ) * ENNReal.ofReal (Real.exp (-(r : ℝ) / 32)) := by
  have hnode := measure_chordNodeEuclideanFlat_gridBadUnion_le_exp_rank_of_augmentedSharedEvent
    hN hrank target hfloorPositive z hz
  have hep : (initializationOuterWeightMatrixEnvironmentHiddenTaylorProjectionPairFunctional
      n r M z).fst =
      fun k ↦ (outerWeightMatrixEnvironmentHiddenTaylorProjectionMatrix n r M
        (outerWeightMatrixEnvironmentTuple n r z)).mulVec
          (initializationOuterWeightMatrix n r z k) := by
    funext k i
    rfl
  simp only [hep] at hnode
  apply measure_chordJetActualScoreFlatGoodSourceEvent_compl_le_of_gridUnion
    hn hr target hR hK hcalibration z hz
  simpa [chordNodeEuclideanFlatBadAt, frozenChordGridNodeBadUnion] using hnode

end

end MMNNTrain
