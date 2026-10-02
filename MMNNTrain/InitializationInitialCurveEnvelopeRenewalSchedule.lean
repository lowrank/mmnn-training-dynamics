import MMNNTrain.InitializationInitialCurveEnvelopeTailBridge
import MMNNTrain.InitializationUniformFixedHiddenTaylorFixedPointTail
import MMNNTrain.InitializationUniformFixedHiddenTaylorConditionalTail
import MMNNTrain.InitializationUniformFixedHiddenTaylorKernelUniformTail
import MMNNTrain.InitializationUnconditionalHiddenZeroTaylorTail
import MMNNTrain.InitializationAllHiddenWeightRowEnergyTail
import MMNNTrain.InitializationFullEntryFactorialCauchyHiddenGoodEventFailure
import MMNNTrain.InitializationUnitIntervalMesh

/-!
# Paper-scale initialized-curve envelope schedule for renewal

This adapter exposes the already established initial-curve good event at the
thresholds used by the renewal route. The event's failure charge is inherited
from the log-power envelope theorem; its complement charge is converted using
the measurable-set result below. The scalar shell comparison is the existing
calibrated threshold bound.
-/

namespace MMNNTrain

open MeasureTheory Filter Set

noncomputable section

private theorem measurableSet_initializationSourceGridHiddenTaylorDerivativeAbsTailEvent
    (n r : ℕ) (sites : Finset ℝ) (orders : Finset ℕ) (nodeBound : ℝ)
    (hsites : ∀ t ∈ sites, t ∈ Icc (0 : ℝ) 1)
    (horders : ∀ m ∈ orders, 0 < m) :
    MeasurableSet (initializationSourceGridHiddenTaylorDerivativeAbsTailEvent
      n r sites orders nodeBound) := by
  rw [initializationSourceGridHiddenTaylorDerivativeAbsTailEvent]
  apply MeasurableSet.biUnion (Finset.countable_toSet sites)
  intro t ht
  apply MeasurableSet.iUnion
  intro i
  apply MeasurableSet.iUnion
  intro m
  apply measurableSet_le measurable_const
  have hrow : Measurable (initializationHiddenWeightRowVector n r i) := by
    unfold initializationHiddenWeightRowVector
    exact measurable_pi_lambda _ fun j => measurable_pi_apply _
  have hderiv : Measurable (fun z : InitializationCoordinate n r → ℝ =>
      iteratedDerivWithin m.1
        (sourceTaylorRescaled (hiddenCoordinate (decodeInitialization z).1
          (decodeInitialization z).2 i)) (Icc 0 1) t) := by
    rw [show (fun z : InitializationCoordinate n r → ℝ =>
        iteratedDerivWithin m.1
          (sourceTaylorRescaled (hiddenCoordinate (decodeInitialization z).1
            (decodeInitialization z).2 i)) (Icc 0 1) t) =
      fun z => uniformFixedBlockHiddenTaylorAtLinearFunctional n r t
        (initializationUniformFixedBlock n r z)
        (initializationHiddenWeightRowVector n r i z) m.1 by
      funext z
      exact initialization_sourceRescaledHiddenTaylorDerivativeAt_eq_uniformFixedBlockRow
        n r i m.1 (horders m.1 m.2) t (hsites t ht) z]
    exact (measurable_uniformFixedBlockHiddenTaylorAtLinearFunctional n r m.1 t).comp
      ((measurable_initializationUniformFixedBlock n r).prodMk hrow)
  exact continuous_abs.measurable.comp hderiv

private theorem measurableSet_allHiddenWeightRowEnergyTailEvent
    (n r : ℕ) (energyBound : ℝ) :
    MeasurableSet (allHiddenWeightRowEnergyTailEvent n r energyBound) := by
  rw [allHiddenWeightRowEnergyTailEvent]
  apply MeasurableSet.iUnion
  intro i
  rw [hiddenWeightRowEnergyTailEvent]
  apply measurableSet_le measurable_const
  apply Finset.measurable_sum
  intro j _
  exact (measurable_pi_apply _).pow_const 2

private theorem measurableSet_initializationHiddenZeroTaylorAbsTailEvent
    (n r : ℕ) (anchorBound : ℝ) :
    MeasurableSet (initializationHiddenZeroTaylorAbsTailEvent n r anchorBound) := by
  rw [initializationHiddenZeroTaylorAbsTailEvent]
  apply MeasurableSet.iUnion
  intro i
  have hrow : Measurable (initializationHiddenWeightRowVector n r i) := by
    unfold initializationHiddenWeightRowVector
    exact measurable_pi_lambda _ fun j => measurable_pi_apply _
  have hzero : Measurable (fun z : InitializationCoordinate n r → ℝ =>
      iteratedDerivWithin 0
        (sourceTaylorRescaled (hiddenCoordinate (decodeInitialization z).1
          (decodeInitialization z).2 i)) (Icc 0 1) 0) := by
    rw [show (fun z : InitializationCoordinate n r → ℝ =>
        iteratedDerivWithin 0
          (sourceTaylorRescaled (hiddenCoordinate (decodeInitialization z).1
            (decodeInitialization z).2 i)) (Icc 0 1) 0) =
      fun z => z (.hiddenBias i) +
        uniformFixedBlockHiddenTaylorLinearFunctional n r
          (initializationUniformFixedBlock n r z)
          (initializationHiddenWeightRowVector n r i z) 0 by
      funext z
      exact initialization_zeroSourceRescaledHiddenTaylorDerivative_eq_hiddenBias_add_uniformRow
        n r i z]
    exact (measurable_pi_apply _).add
      ((measurable_uniformFixedBlockHiddenTaylorLinearFunctional n r 0).comp
        ((measurable_initializationUniformFixedBlock n r).prodMk hrow))
  exact measurableSet_le measurable_const (continuous_abs.measurable.comp hzero)

/-- The initialized-curve envelope event is measurable. Positive-order mesh
derivatives are pulled back to the existing measurable row-linear functional;
the zeroth-order anchor uses the hidden-bias-plus-row identity. -/
theorem measurableSet_initializationInitialCurveEnvelopeGoodEvent
    (n r N : ℕ) (nodeBound energyBound anchorBound : ℝ) (hN : 0 < N) :
    MeasurableSet (initializationInitialCurveEnvelopeGoodEvent
      n r N nodeBound energyBound anchorBound) := by
  rw [initializationInitialCurveEnvelopeGoodEvent,
    initializationUnitIntervalMeshEnergyGoodEvent]
  have hsupp : MeasurableSet
      {z : InitializationCoordinate n r → ℝ |
        initializationUniformFixedBlock n r z ∈ uniformFixedBlockInnerFrequencyUnitEvent n} :=
    (measurableSet_uniformFixedBlockInnerFrequencyUnitEvent n).preimage
      (measurable_initializationUniformFixedBlock n r)
  have hbad : MeasurableSet (initializationSourceGridEnergyMeshBadEvent
      n r (unitIntervalMesh N) initializationInitialCurveEnvelopeMeshOrders
        nodeBound energyBound) := by
    rw [initializationSourceGridEnergyMeshBadEvent]
    exact (measurableSet_initializationSourceGridHiddenTaylorDerivativeAbsTailEvent
      n r (unitIntervalMesh N) initializationInitialCurveEnvelopeMeshOrders nodeBound
      (fun t ht => mem_Icc_of_mem_unitIntervalMesh hN ht)
      (fun m hm => initializationInitialCurveEnvelopeMeshOrders_pos hm)).union
      (measurableSet_allHiddenWeightRowEnergyTailEvent n r energyBound)
  have hmesh : MeasurableSet
      (initializationUnitIntervalMeshEnergyGoodEvent n r N
        initializationInitialCurveEnvelopeMeshOrders nodeBound energyBound) :=
    hsupp.inter hbad.compl
  exact hmesh.inter
    (measurableSet_initializationHiddenZeroTaylorAbsTailEvent n r anchorBound).compl

/-- The initialized-curve envelope event is scheduled at the exact mesh,
energy, and anchor thresholds used in its polynomial-failure proof. Its
probability is at least `1 - logarithmicTailTolerance n D`, while its derived
order-zero envelope threshold fits the paper's polylogarithmic shell scale.
The result also includes the corresponding real complement charge, so callers
need no separate envelope-tail assumption. -/
theorem eventually_initializationInitialCurveEnvelopeRenewalSchedule
    {R D : ℝ} (hR : 0 < R) (hD : 0 < D) :
    ∀ᶠ n : ℕ in atTop,
      let r := logarithmicHiddenRank R n
      let N := n ^ 2
      let δ := initializationInitialCurveEnvelopeFailureAllocation n D
      let nodeBound := initializationUnitIntervalMeshEnergyNodeThreshold N r
        initializationInitialCurveEnvelopeMeshOrders.card 11 δ
      let energyBound := initializationUnitIntervalMeshEnergyRowThreshold n r δ
      let anchorBound := initializationHiddenZeroTaylorThreshold r δ
      let s := (Real.log (n : ℝ)) ^ (D / 3 + 3 / 4)
      let μ : Measure (InitializationCoordinate n r → ℝ) :=
        initializationProbabilitySpace n r
      let envelope := initializationInitialCurveEnvelopeGoodEvent n r N
        nodeBound energyBound anchorBound
      1 - logarithmicTailTolerance n D ≤ μ.real envelope ∧
        μ.real envelopeᶜ ≤ logarithmicTailTolerance n D ∧
        anchorBound + nodeBound +
          (Real.sqrt energyBound * Real.sqrt ((n : ℝ) * (4 : ℝ) ^ 11)) *
            (1 / (N : ℝ)) ≤ s ∧
        2 ≤ s := by
  have hlogPower := eventually_initializationInitialCurveEnvelopeGoodEvent_logPower hR hD
  have hcalibrated :=
    eventually_initializationInitialCurveEnvelope_calibratedBound_le_log_power hR hD
  have hlog : Tendsto (fun n : ℕ ↦ Real.log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hsEventually : ∀ᶠ n : ℕ in atTop,
      2 ≤ (Real.log (n : ℝ)) ^ (D / 3 + 3 / 4) := by
    have hpower : Tendsto (fun n : ℕ ↦
        (Real.log (n : ℝ)) ^ (D / 3 + 3 / 4)) atTop atTop :=
      (tendsto_rpow_atTop (by linarith : 0 < D / 3 + 3 / 4)).comp hlog
    exact hpower.eventually (eventually_ge_atTop 2)
  filter_upwards [hlogPower, hcalibrated, hsEventually, eventually_gt_atTop (0 : ℕ)]
    with n hlogPower hcalibrated hs hn
  let r := logarithmicHiddenRank R n
  let N := n ^ 2
  let δ := initializationInitialCurveEnvelopeFailureAllocation n D
  let nodeBound := initializationUnitIntervalMeshEnergyNodeThreshold N r
    initializationInitialCurveEnvelopeMeshOrders.card 11 δ
  let energyBound := initializationUnitIntervalMeshEnergyRowThreshold n r δ
  let anchorBound := initializationHiddenZeroTaylorThreshold r δ
  let s := (Real.log (n : ℝ)) ^ (D / 3 + 3 / 4)
  let μ : Measure (InitializationCoordinate n r → ℝ) :=
    initializationProbabilitySpace n r
  let envelope := initializationInitialCurveEnvelopeGoodEvent n r N
    nodeBound energyBound anchorBound
  have hEnvelopeMeas : MeasurableSet envelope := by
    dsimp only [envelope, N]
    exact measurableSet_initializationInitialCurveEnvelopeGoodEvent
      n r (n ^ 2) nodeBound energyBound anchorBound (by positivity)
  have hcomplSum : μ.real envelope + μ.real envelopeᶜ = 1 := by
    simpa only [μ] using probReal_add_probReal_compl hEnvelopeMeas
  have hlower : 1 - logarithmicTailTolerance n D ≤ μ.real envelope := by
    simpa only [r, N, δ, nodeBound, energyBound, anchorBound, μ, envelope] using
      hlogPower.1
  have hcomplement : μ.real envelopeᶜ ≤ logarithmicTailTolerance n D := by
    linarith
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact hlower
  · exact hcomplement
  · simpa only [r, N, δ, nodeBound, energyBound, anchorBound, s, Nat.cast_pow] using
      hcalibrated
  · simpa only [s] using hs

end

end MMNNTrain
