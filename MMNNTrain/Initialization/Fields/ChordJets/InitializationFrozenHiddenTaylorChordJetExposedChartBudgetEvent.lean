import MMNNTrain.Initialization.Fields.ChordJets.InitializationFrozenHiddenTaylorChordJetActualFlatGoodProbability
import MMNNTrain.Initialization.Fields.FrozenTaylor.InitializationFrozenHiddenTaylorCoefficientMeasurable

/-!
# Measurable exposed phase event for the chart Gaussian tail

The chart variance budget and frequency cap are placed on the same exposed
environment/tangential-phase pair used by the conditional outer-weight kernel.
-/

namespace MMNNTrain

open MeasureTheory Set

noncomputable section

/-- The exposed phase pair has unit-bounded inner frequencies and the exact
tangential-phase chart coefficient budget required by the Gaussian tail. -/
def frozenChordJetExposedChartBudgetEvent (n r M : ℕ)
    (target : RealTrigPolynomial) (K : ℝ) :
    Set (OuterWeightMatrixEnvironment n r × (Fin n → Fin r → ℝ)) :=
  {ep | (∀ j, |(fixedParametersOfUniformFixedBlock (r := r)
      (uniformFixedBlockFromOuterWeightMatrixEnvironment n r ep.1)).innerFrequency j| ≤ 1) ∧
    frozenChordJetChartCoefficientBudget (M := M) ep.1 ep.2
      target.eval target.continuous_eval ≤ 3 * K}

/-- The squared norm of the exposed frozen residual is the literal normalized
source integral of its squared representative. -/
private theorem frozenChordJet_exposedResidualSectionL2_norm_sq_eq_integral
    (n r M : ℕ) (target : RealTrigPolynomial)
    (ep : OuterWeightMatrixEnvironment n r × (Fin n → Fin r → ℝ)) :
    ‖outerWeightMatrixEnvironmentFrozenHiddenTaylorResidualSectionL2 n r M
      ep.1 ep.2 target.eval (fun _ ↦ 1) target.continuous_eval continuous_const‖ ^ 2 =
      ∫ t, outerWeightMatrixEnvironmentFrozenHiddenTaylorResidual n r M
        ep.1 ep.2 target.eval t ^ 2 ∂normalizedIntervalMeasure := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [outerWeightMatrixEnvironmentFrozenHiddenTaylorResidualSectionL2_coeFn_ae
    n r M ep.1 ep.2 target.eval (fun _ ↦ 1)
    target.continuous_eval continuous_const] with t ht
  rw [ht, Real.inner_apply]
  unfold outerWeightMatrixEnvironmentFrozenHiddenTaylorResidualSection
  ring

/-- The concrete chart coefficient budget is Borel measurable on exposed
environment/phase pairs; no measurable-family instance for `Lp` is needed. -/
theorem measurable_frozenChordJetChartCoefficientBudget_exposed
    (n r M : ℕ) (target : RealTrigPolynomial) :
    Measurable (fun ep : OuterWeightMatrixEnvironment n r × (Fin n → Fin r → ℝ) ↦
      frozenChordJetChartCoefficientBudget (M := M) ep.1 ep.2
        target.eval target.continuous_eval) := by
  let _ : IsFiniteMeasure normalizedIntervalMeasure :=
    ⟨by rw [normalizedIntervalMeasure_univ]; norm_num⟩
  have hraw := measurable_uncurry_outerWeightMatrixEnvironmentFrozenHiddenTaylorResidual
    n r M target.continuous_eval
  have hint : Measurable (fun ep : OuterWeightMatrixEnvironment n r ×
      (Fin n → Fin r → ℝ) ↦
      ∫ t, outerWeightMatrixEnvironmentFrozenHiddenTaylorResidual n r M
        ep.1 ep.2 target.eval t ^ 2 ∂normalizedIntervalMeasure) :=
    (hraw.pow_const 2).stronglyMeasurable.integral_prod_right'.measurable
  have hnormsq : Measurable (fun ep : OuterWeightMatrixEnvironment n r ×
      (Fin n → Fin r → ℝ) ↦
      ‖outerWeightMatrixEnvironmentFrozenHiddenTaylorResidualSectionL2 n r M
        ep.1 ep.2 target.eval (fun _ ↦ 1)
          target.continuous_eval continuous_const‖ ^ 2) := by
    convert hint using 1
    funext ep
    exact frozenChordJet_exposedResidualSectionL2_norm_sq_eq_integral n r M target ep
  have hamp : Measurable (fun ep : OuterWeightMatrixEnvironment n r ×
      (Fin n → Fin r → ℝ) ↦
      ∑ k : Fin n, (outerWeightMatrixEnvironmentOutputAmplitude n r ep.1 k) ^ 2) := by
    apply Finset.measurable_sum
    intro k _
    have hk : Measurable (fun ep : OuterWeightMatrixEnvironment n r ×
        (Fin n → Fin r → ℝ) ↦ outerWeightMatrixEnvironmentOutputAmplitude n r ep.1 k) := by
      unfold outerWeightMatrixEnvironmentOutputAmplitude
      exact (measurable_pi_apply _).comp measurable_fst
    exact hk.pow_const 2
  unfold frozenChordJetChartCoefficientBudget
  exact hamp.mul (measurable_const.mul hnormsq)

/-- The exact exposed chart-budget event is measurable, including its
frequency cap. -/
theorem measurableSet_frozenChordJetExposedChartBudgetEvent
    (n r M : ℕ) (target : RealTrigPolynomial) (K : ℝ) :
    MeasurableSet (frozenChordJetExposedChartBudgetEvent n r M target K) := by
  unfold frozenChordJetExposedChartBudgetEvent
  apply MeasurableSet.inter
  · have hset : {ep : OuterWeightMatrixEnvironment n r × (Fin n → Fin r → ℝ) |
        ∀ j, |(fixedParametersOfUniformFixedBlock (r := r)
          (uniformFixedBlockFromOuterWeightMatrixEnvironment n r ep.1)).innerFrequency j| ≤
            1} = ⋂ j : Fin n, {ep | |(fixedParametersOfUniformFixedBlock (r := r)
              (uniformFixedBlockFromOuterWeightMatrixEnvironment n r ep.1)).innerFrequency j| ≤
                1} := by
      ext ep
      simp
    change MeasurableSet {ep : OuterWeightMatrixEnvironment n r ×
      (Fin n → Fin r → ℝ) | ∀ j, |(fixedParametersOfUniformFixedBlock (r := r)
        (uniformFixedBlockFromOuterWeightMatrixEnvironment n r ep.1)).innerFrequency j| ≤ 1}
    rw [hset]
    refine MeasurableSet.iInter fun j : Fin n ↦ ?_
    have hj : Measurable (fun ep : OuterWeightMatrixEnvironment n r ×
        (Fin n → Fin r → ℝ) ↦
        (fixedParametersOfUniformFixedBlock (r := r)
          (uniformFixedBlockFromOuterWeightMatrixEnvironment n r ep.1)).innerFrequency j) := by
      change Measurable (fun ep : OuterWeightMatrixEnvironment n r ×
        (Fin n → Fin r → ℝ) ↦ ep.1 ⟨.innerFrequency j, by simp
          [initializationOuterWeightCoordinates]⟩)
      exact (measurable_pi_apply _).comp measurable_fst
    exact measurableSet_le
      ((by fun_prop : Measurable (fun x : ℝ ↦ |x|)).comp hj) measurable_const
  · exact measurableSet_le
      (measurable_frozenChordJetChartCoefficientBudget_exposed n r M target)
      measurable_const

/-- Every realized augmented-shared sample yields an exposed pair satisfying
both the chart frequency cap and the calibrated tangential-phase budget. -/
theorem mem_frozenChordJetExposedChartBudgetEvent_of_augmentedSharedEvent
    {n r M : ℕ} (hn : n ≠ 0) (target : RealTrigPolynomial)
    {energyFloor amplitudeCap residualCap B A W H L K : ℝ}
    (hR : 0 ≤ residualCap) (hcalibration : 10 * residualCap ^ 2 ≤ 3 * K)
    (z : InitializationCoordinate n r → ℝ)
    (hz : z ∈ initializationFrozenChordJetSharedTotalAmplitudeEnergyEvent
      n r M target energyFloor amplitudeCap residualCap B A W H L) :
    (outerWeightMatrixEnvironmentTuple n r z,
      (initializationOuterWeightMatrixEnvironmentHiddenTaylorProjectionPairFunctional
        n r M z).fst) ∈ frozenChordJetExposedChartBudgetEvent n r M target K := by
  constructor
  · exact (initializationCompactifiedActualScoreSharedEnergyBandEvent_chart_caps
      hn target z hz.1).1
  · have hep : (initializationOuterWeightMatrixEnvironmentHiddenTaylorProjectionPairFunctional
        n r M z).fst = fun k ↦
          (outerWeightMatrixEnvironmentHiddenTaylorProjectionMatrix n r M
            (outerWeightMatrixEnvironmentTuple n r z)).mulVec
              (initializationOuterWeightMatrix n r z k) := by
      funext k i
      rfl
    rw [hep, frozenChordJetChartCoefficientBudget_tangential_eq]
    exact (frozenChordJetChartCoefficientBudget_le_of_sharedTotalAmplitudeEnergyEvent
      hn target hR z hz).trans hcalibration

end

end MMNNTrain
