import MMNNTrain.Initialization.Fields.ChordJets.InitializationFrozenHiddenTaylorChordJetExposedChartBudgetEvent

/-!
# Pointwise selected normal-kernel chart tail on the exposed budget event

The chart norm failure is an event on the selected normal matrix, so the
conditional estimate can later be integrated over measurable exposed pairs.
-/

namespace MMNNTrain

open MeasureTheory ProbabilityTheory Set

noncomputable section

/-- The selected normal matrix produces a chart `L²` field above the
Gaussian Chernoff threshold. -/
def frozenChordJetSelectedNormalMatrixChartBadEvent
    {n r M : ℕ} (hn : 0 < n)
    (ep : OuterWeightMatrixEnvironment n r × (Fin n → Fin r → ℝ))
    (hfrequency : ∀ j, |(fixedParametersOfUniformFixedBlock (r := r)
      (uniformFixedBlockFromOuterWeightMatrixEnvironment n r ep.1)).innerFrequency j| ≤ 1)
    (target : RealTrigPolynomial) (K : ℝ) : Set (Fin n → Fin r → ℝ) :=
  {B | 6 * K ≤ ‖frozenChordJetChartSynthesis (M := M)
    (fixedParametersOfUniformFixedBlock (r := r)
      (uniformFixedBlockFromOuterWeightMatrixEnvironment n r ep.1))
    hn hfrequency ep.1 ep.2 target.eval target.continuous_eval
      (outerWeightMatrixEuclideanCoordinates n r B)‖ ^ 2}

/-- A fixed exposed pair's normal-matrix chart-bad event is Borel. -/
theorem measurableSet_frozenChordJetSelectedNormalMatrixChartBadEvent
    {n r M : ℕ} (hn : 0 < n)
    (ep : OuterWeightMatrixEnvironment n r × (Fin n → Fin r → ℝ))
    (hfrequency : ∀ j, |(fixedParametersOfUniformFixedBlock (r := r)
      (uniformFixedBlockFromOuterWeightMatrixEnvironment n r ep.1)).innerFrequency j| ≤ 1)
    (target : RealTrigPolynomial) (K : ℝ) :
    MeasurableSet (frozenChordJetSelectedNormalMatrixChartBadEvent
      (M := M) hn ep hfrequency target K) := by
  unfold frozenChordJetSelectedNormalMatrixChartBadEvent
  have hF : Measurable (fun B : Fin n → Fin r → ℝ ↦
      frozenChordJetChartSynthesis (M := M)
        (fixedParametersOfUniformFixedBlock (r := r)
          (uniformFixedBlockFromOuterWeightMatrixEnvironment n r ep.1))
        hn hfrequency ep.1 ep.2 target.eval target.continuous_eval
          (outerWeightMatrixEuclideanCoordinates n r B)) :=
    (frozenChordJetChartSynthesis (M := M)
      (fixedParametersOfUniformFixedBlock (r := r)
        (uniformFixedBlockFromOuterWeightMatrixEnvironment n r ep.1))
      hn hfrequency ep.1 ep.2 target.eval target.continuous_eval).measurable.comp
        (outerWeightMatrixEuclideanCoordinates n r).measurable
  exact measurableSet_le measurable_const (hF.norm.pow_const 2)

/-- Each exposed pair in the measurable chart-budget event has the selected
normal conditional-kernel chart failure charge `exp (-r)`. -/
theorem measureReal_selectedNormalKernel_chartBad_le_of_exposedBudget
    {n r M : ℕ} (hn : 0 < n) (hr : 0 < r)
    (target : RealTrigPolynomial) {K : ℝ} (hK : 0 < K)
    (ep : OuterWeightMatrixEnvironment n r × (Fin n → Fin r → ℝ))
    (hep : ep ∈ frozenChordJetExposedChartBudgetEvent n r M target K) :
    (initializationOuterWeightMatrixEnvironmentHiddenTaylorNormalConditionalKernel
      n r M ep).real
        (frozenChordJetSelectedNormalMatrixChartBadEvent (M := M)
          hn ep hep.1 target K) ≤ Real.exp (-(r : ℝ)) := by
  let fixed := fixedParametersOfUniformFixedBlock (r := r)
    (uniformFixedBlockFromOuterWeightMatrixEnvironment n r ep.1)
  let F : (Fin n → Fin r → ℝ) → FrozenChordJetChartL2 r := fun B ↦
    frozenChordJetChartSynthesis (M := M) fixed hn hep.1 ep.1 ep.2
      target.eval target.continuous_eval (outerWeightMatrixEuclideanCoordinates n r B)
  have hF : Measurable F :=
    (frozenChordJetChartSynthesis (M := M) fixed hn hep.1 ep.1 ep.2
      target.eval target.continuous_eval).measurable.comp
        (outerWeightMatrixEuclideanCoordinates n r).measurable
  have hset : MeasurableSet {x : FrozenChordJetChartL2 r | 6 * K ≤ ‖x‖ ^ 2} :=
    measurableSet_le measurable_const (by fun_prop)
  have htail := actualFrozenChordJetChartL2ConditionalLaw_norm_sq_tail_of_budget
    fixed hn hr hep.1 ep.1 ep.2 target.eval target.continuous_eval hK hep.2
  change (((initializationOuterWeightMatrixEnvironmentHiddenTaylorNormalConditionalKernel
    n r M ep).map F) {x | 6 * K ≤ ‖x‖ ^ 2}).toReal ≤ _ at htail
  rw [Measure.map_apply hF hset] at htail
  exact htail

end

end MMNNTrain
