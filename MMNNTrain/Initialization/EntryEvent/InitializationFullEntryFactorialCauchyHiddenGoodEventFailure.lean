import MMNNTrain.Initialization.EntryEvent.InitializationFullEntryFactorialProbabilityCalibration

/-!
Measurability and failure-budget consequences of the full-entry factorial
Cauchy hidden good event.  The probability estimate itself is inherited from
the existing real lower bound; this file only supplies the measurable-complement
conversion needed by ENNReal small-ball estimates.
-/

namespace MMNNTrain

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

noncomputable section

/-- The finite compact-support event for the uniform fixed block is measurable. -/
theorem measurableSet_allUniformFixedBlockEvent (n r : ℕ) :
    MeasurableSet (allUniformFixedBlockEvent n r) := by
  have hunit : MeasurableSet (Icc (-1 : ℝ) 1) := measurableSet_Icc
  have hperiod : MeasurableSet (Icc (-Real.pi) Real.pi) := measurableSet_Icc
  have hfrequency : MeasurableSet
      {z : InitializationCoordinate n r → ℝ |
        ∀ j : Fin n, z (InitializationCoordinate.innerFrequency j) ∈ Icc (-1 : ℝ) 1} := by
    rw [show {z : InitializationCoordinate n r → ℝ |
        ∀ j : Fin n, z (InitializationCoordinate.innerFrequency j) ∈ Icc (-1 : ℝ) 1} =
        ⋂ j : Fin n, (fun z : InitializationCoordinate n r → ℝ ↦
          z (InitializationCoordinate.innerFrequency j)) ⁻¹' Icc (-1 : ℝ) 1 by
      ext z
      simp]
    exact MeasurableSet.iInter fun j : Fin n =>
      hunit.preimage
        (show Measurable (fun z : InitializationCoordinate n r → ℝ ↦
          z (InitializationCoordinate.innerFrequency j)) from measurable_pi_apply _)
  have hphase : MeasurableSet
      {z : InitializationCoordinate n r → ℝ |
        ∀ j : Fin n, z (InitializationCoordinate.innerPhase j) ∈ Icc (-1 : ℝ) 1} := by
    rw [show {z : InitializationCoordinate n r → ℝ |
        ∀ j : Fin n, z (InitializationCoordinate.innerPhase j) ∈ Icc (-1 : ℝ) 1} =
        ⋂ j : Fin n, (fun z : InitializationCoordinate n r → ℝ ↦
          z (InitializationCoordinate.innerPhase j)) ⁻¹' Icc (-1 : ℝ) 1 by
      ext z
      simp]
    exact MeasurableSet.iInter fun j : Fin n =>
      hunit.preimage
        (show Measurable (fun z : InitializationCoordinate n r → ℝ ↦
          z (InitializationCoordinate.innerPhase j)) from measurable_pi_apply _)
  have houterBias : MeasurableSet
      {z : InitializationCoordinate n r → ℝ |
        ∀ k : Fin n, z (InitializationCoordinate.outerBias k) ∈ Icc (-Real.pi) Real.pi} := by
    rw [show {z : InitializationCoordinate n r → ℝ |
        ∀ k : Fin n, z (InitializationCoordinate.outerBias k) ∈ Icc (-Real.pi) Real.pi} =
        ⋂ k : Fin n, (fun z : InitializationCoordinate n r → ℝ ↦
          z (InitializationCoordinate.outerBias k)) ⁻¹' Icc (-Real.pi) Real.pi by
      ext z
      simp]
    exact MeasurableSet.iInter fun k : Fin n =>
      hperiod.preimage
        (show Measurable (fun z : InitializationCoordinate n r → ℝ ↦
          z (InitializationCoordinate.outerBias k)) from measurable_pi_apply _)
  exact hfrequency.inter (hphase.inter houterBias)

/-- The full-entry event is measurable, including its probability-one compact support factor. -/
theorem measurableSet_fullEntryEvent (n r : ℕ) (B A W H : ℝ) :
    MeasurableSet (fullEntryEvent n r B A W H) := by
  rw [fullEntryEvent, basicEntryUniformSupportEvent, basicEntryEvent_eq_compl_badEvent]
  exact ((measurableSet_basicEntryBadEvent n r B A W).compl.inter
    (measurableSet_allUniformFixedBlockEvent n r)).inter
      (measurableSet_remainingTrainableAbsTailEvent n r H).compl

/-- The countable all-positive-order decoded hidden-derivative tail event is measurable. -/
theorem
    measurableSet_initializationAllPositiveOrderHiddenTaylorTailEvent
    (n r : ℕ) (τ : ℕ → ℝ) :
    MeasurableSet
  (initializationUniformFixedBlockHiddenTaylorDerivativeAllPositiveOrderThresholdFamilyAbsTailEvent
    n r τ) := by
  rw [
    initializationUniformFixedBlockHiddenTaylorDerivativeAllPositiveOrderThresholdFamilyAbsTailEvent
  ]
  apply MeasurableSet.iUnion
  rintro ⟨i, m⟩
  have heq :
      {z : InitializationCoordinate n r → ℝ | τ m ≤ |iteratedDerivWithin m
        (sourceTaylorRescaled (hiddenCoordinate (decodeInitialization z).1
          (decodeInitialization z).2 i)) (Icc 0 1) 0|} =
      {z | τ m ≤ |uniformFixedBlockHiddenTaylorLinearFunctional n r
        (initializationUniformFixedBlock n r z)
          (initializationHiddenWeightRowVector n r i z) m|} := by
    ext z
    simp only [Set.mem_ofPred_eq]
    rw [uniformFixedBlockHiddenTaylorLinearFunctional_eq_iteratedDerivWithin i z m m.2]
  rw [heq]
  apply measurableSet_le measurable_const
  have hrow : Measurable (initializationHiddenWeightRowVector n r i) := by
    unfold initializationHiddenWeightRowVector
    exact measurable_pi_lambda _ fun j => measurable_pi_apply _
  exact continuous_abs.measurable.comp
    ((measurable_uniformFixedBlockHiddenTaylorLinearFunctional n r m).comp
      ((measurable_initializationUniformFixedBlock n r).prodMk hrow))

/-- The complete full-entry factorial Cauchy hidden event is measurable. -/
theorem measurableSet_initializationFullEntryFactorialCauchyHiddenGoodEvent
    (n r : ℕ) (B A W H : ℝ) :
    MeasurableSet (initializationFullEntryFactorialCauchyHiddenGoodEvent n r B A W H) := by
  rw [initializationFullEntryFactorialCauchyHiddenGoodEvent]
  apply (measurableSet_fullEntryEvent n r B A W H).inter
  exact
    (measurableSet_initializationAllPositiveOrderHiddenTaylorTailEvent
      n r factorialCauchyThreshold).compl

/-- Any real lower bound for the factorial good event converts to a real upper bound for its
failure event. -/
theorem initialization_fullEntryFactorialCauchyHiddenGoodEvent_compl_real_measure_le_of_lower
    (n r : ℕ) (B A W H lower : ℝ)
    (hlower : lower ≤
      (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).real
        (initializationFullEntryFactorialCauchyHiddenGoodEvent n r B A W H)) :
    (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).real
      (initializationFullEntryFactorialCauchyHiddenGoodEvent n r B A W H)ᶜ ≤ 1 - lower := by
  let μ : Measure (InitializationCoordinate n r → ℝ) := initializationProbabilitySpace n r
  have hμprob : IsProbabilityMeasure μ := by
    dsimp [μ]
    infer_instance
  have hcomplement :
      μ.real (initializationFullEntryFactorialCauchyHiddenGoodEvent n r B A W H) +
        μ.real (initializationFullEntryFactorialCauchyHiddenGoodEvent n r B A W H)ᶜ = 1 :=
    probReal_add_probReal_compl
      (measurableSet_initializationFullEntryFactorialCauchyHiddenGoodEvent n r B A W H)
  change μ.real (initializationFullEntryFactorialCauchyHiddenGoodEvent n r B A W H)ᶜ ≤ 1 - lower
  linarith

/-- The calibrated real lower bound yields the explicit real factorial-good-event failure
budget. -/
theorem initialization_fullEntryFactorialCauchyHiddenGoodEvent_compl_real_measure_le_calibrated
    (n r : ℕ) (B A W H : ℝ) (hn : n ≠ 0)
    (hB : 0 ≤ B) (hA : 0 ≤ A) (hW : 0 ≤ W) (hH : 0 ≤ H) :
    (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).real
      (initializationFullEntryFactorialCauchyHiddenGoodEvent n r B A W H)ᶜ ≤
      fullEntryGaussianFailureBudget n r B A W H +
        (∑' p : Fin r × {m : ℕ // 0 < m}, factorialCauchyThresholdTail p.2).toReal := by
  have hlower := initialization_fullEntryFactorialCauchyHiddenGoodEvent_measure_lower_calibrated
    n r B A W H hn hB hA hW hH
  have hfailure :=
    initialization_fullEntryFactorialCauchyHiddenGoodEvent_compl_real_measure_le_of_lower
      n r B A W H
      (1 - (fullEntryGaussianFailureBudget n r B A W H +
        (∑' p : Fin r × {m : ℕ // 0 < m}, factorialCauchyThresholdTail p.2).toReal)) hlower
  convert hfailure using 1
  ring

/-- The calibrated real failure budget is also an ENNReal upper bound, ready for the exact
five-score anti-concentration transfer. -/
theorem initialization_fullEntryFactorialCauchyHiddenGoodEvent_compl_measure_le_calibrated
    (n r : ℕ) (B A W H : ℝ) (hn : n ≠ 0)
    (hB : 0 ≤ B) (hA : 0 ≤ A) (hW : 0 ≤ W) (hH : 0 ≤ H) :
    (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
      (initializationFullEntryFactorialCauchyHiddenGoodEvent n r B A W H)ᶜ ≤
      ENNReal.ofReal (fullEntryGaussianFailureBudget n r B A W H +
        (∑' p : Fin r × {m : ℕ // 0 < m}, factorialCauchyThresholdTail p.2).toReal) := by
  have hreal :=
    initialization_fullEntryFactorialCauchyHiddenGoodEvent_compl_real_measure_le_calibrated
      n r B A W H hn hB hA hW hH
  have hfinite :
      (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
        (initializationFullEntryFactorialCauchyHiddenGoodEvent n r B A W H)ᶜ ≠ ∞ :=
    MeasureTheory.measure_ne_top _ _
  rw [← ENNReal.ofReal_toReal hfinite]
  exact ENNReal.ofReal_le_ofReal (by simpa only [Measure.real] using hreal)

end

end MMNNTrain
