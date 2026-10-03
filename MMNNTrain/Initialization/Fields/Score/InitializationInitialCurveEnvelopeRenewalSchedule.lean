import MMNNTrain.Initialization.Fields.Score.InitializationInitialCurveEnvelopeTailBridge
import MMNNTrain.Initialization.Fields.Uniform.InitializationUniformFixedHiddenTaylorFixedPointTail
import MMNNTrain.Initialization.Fields.Uniform.InitializationUniformFixedHiddenTaylorConditionalTail
import MMNNTrain.Initialization.Fields.Uniform.InitializationUniformFixedHiddenTaylorKernelUniformTail
import MMNNTrain.Initialization.Fields.Uniform.InitializationUnconditionalHiddenZeroTaylorTail
import MMNNTrain.Initialization.EntryEvent.InitializationAllHiddenWeightRowEnergyTail
import MMNNTrain.Initialization.EntryEvent.InitializationFullEntryFactorialCauchyHiddenGoodEventFailure
import MMNNTrain.Initialization.SourceOutput.InitializationUnitIntervalMesh
import MMNNTrain.Initialization.Fields.Score.InitializationCompactifiedExactScoreUniformPostKickUpper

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

/-- The existing initialized-curve envelope controls the actual compactified
chord, not just distinct-point differences. No entrywise weight cap is used. -/
theorem initializationInitialCurveEnvelopeGoodEvent_compactifiedChord_norm_le
    {n r N : ℕ} {nodeBound energyBound anchorBound : ℝ}
    {z : InitializationCoordinate n r → ℝ}
    (hN : 0 < N) (henergy : 0 ≤ energyBound) (hnode : 0 ≤ nodeBound)
    (hz : z ∈ initializationInitialCurveEnvelopeGoodEvent
      n r N nodeBound energyBound anchorBound) (k : CompactifiedChordEndpoint) :
    ‖hiddenCurveCompactifiedDividedDifferenceEuclideanVector (decodeInitialization z).1
      (decodeInitialization z).2 k.1.1 k.1.2‖ ≤
      Real.sqrt (r : ℝ) * (nodeBound +
        (Real.sqrt energyBound * Real.sqrt ((n : ℝ) * (4 : ℝ) ^ 11)) * (1 / N)) := by
  apply initializedCompactifiedChordNorm_le_of_derivativeBound
    (decodeInitialization z).1 (decodeInitialization z).2 (by positivity)
  intro i x hx
  have ht : (x + 1) / 2 ∈ Icc (0 : ℝ) 1 := by
    constructor <;> linarith [hx.1, hx.2]
  have h := initializationInitialCurveEnvelopeGoodEvent_positiveDerivative_abs_le_common
    hN henergy hz (m := 1) (by norm_num) (by norm_num) i ht
  rw [iteratedDerivWithin_sourceTaylorRescaled_hiddenCoordinate_eq_pow_mul_physical
    (decodeInitialization z).1 (decodeInitialization z).2 i 1 hx] at h
  have hwithin : iteratedDerivWithin 1
      (hiddenCoordinate (decodeInitialization z).1 (decodeInitialization z).2 i)
      (Icc (-1 : ℝ) 1) x =
      deriv (hiddenCoordinate (decodeInitialization z).1 (decodeInitialization z).2 i) x := by
    rw [iteratedDerivWithin_one]
    exact ((hasDerivAt_hiddenCoordinate (decodeInitialization z).1
      (decodeInitialization z).2 i x).differentiableAt).derivWithin
      (uniqueDiffOn_Icc (by norm_num : (-1 : ℝ) < 1) x hx)
  rw [hwithin, pow_one, abs_mul] at h
  norm_num only [abs_of_pos (by norm_num : (0 : ℝ) < 2)] at h
  linarith [abs_nonneg (deriv
    (hiddenCoordinate (decodeInitialization z).1 (decodeInitialization z).2 i) x)]

/-- The initialized chord's confidence charge is independent of the
chosen envelope exponent, provided that exponent is above one half. -/
theorem eventually_measureReal_initializedCompactifiedChord_norm_bad_le_of_half_lt
    {R D p : ℝ} (hR : 0 < R) (hD : 0 < D) (hp : (1 / 2 : ℝ) < p) :
    ∀ᶠ n : ℕ in atTop,
      let r := logarithmicHiddenRank R n
      (initializationProbabilitySpace n r :
        Measure (InitializationCoordinate n r → ℝ)).real
        {z | ∃ k : CompactifiedChordEndpoint,
          Real.sqrt (r : ℝ) * (Real.log (n : ℝ)) ^ p <
            ‖hiddenCurveCompactifiedDividedDifferenceEuclideanVector (decodeInitialization z).1
              (decodeInitialization z).2 k.1.1 k.1.2‖} ≤ logarithmicTailTolerance n D := by
  filter_upwards [eventually_initializationInitialCurveEnvelopeRenewalSchedule hR hD,
    eventually_initializationInitialCurveEnvelope_calibratedBound_le_log_power_of_half_lt
      hR hD hp, eventually_gt_atTop (0 : ℕ),
    (tendsto_logarithmicHiddenRank_atTop hR).eventually (eventually_ge_atTop 1)]
    with n hs hbound hn hr
  let r := logarithmicHiddenRank R n
  let N := n ^ 2
  let δ := initializationInitialCurveEnvelopeFailureAllocation n D
  let nodeBound := initializationUnitIntervalMeshEnergyNodeThreshold N r
    initializationInitialCurveEnvelopeMeshOrders.card 11 δ
  let energyBound := initializationUnitIntervalMeshEnergyRowThreshold n r δ
  let anchorBound := initializationHiddenZeroTaylorThreshold r δ
  let envelope := initializationInitialCurveEnvelopeGoodEvent n r N
    nodeBound energyBound anchorBound
  have hnreal : 1 ≤ (n : ℝ) := by exact_mod_cast hn
  have hrreal : 1 ≤ (r : ℝ) := by exact_mod_cast hr
  have hδpos : 0 < δ := by
    dsimp [δ, initializationInitialCurveEnvelopeFailureAllocation]
    positivity
  have hδle : δ ≤ 1 := by
    have hp := Real.rpow_le_one_of_one_le_of_nonpos hnreal
      (show -(D + 8) ≤ 0 by linarith)
    dsimp [δ, initializationInitialCurveEnvelopeFailureAllocation]
    linarith
  have henergy : 0 ≤ energyBound :=
    initializationUnitIntervalMeshEnergy_rowThreshold_nonneg n r
      (Nat.ne_of_gt hn) (by dsimp [r]; omega) hδpos
      (hδle.trans (by nlinarith))
  have hsub : {z | ∃ k : CompactifiedChordEndpoint,
      Real.sqrt (r : ℝ) * (Real.log (n : ℝ)) ^ p <
        ‖hiddenCurveCompactifiedDividedDifferenceEuclideanVector (decodeInitialization z).1
          (decodeInitialization z).2 k.1.1 k.1.2‖} ⊆ envelopeᶜ := by
    rintro z ⟨k, hk⟩ hz
    have hcap := initializationInitialCurveEnvelopeGoodEvent_compactifiedChord_norm_le
      (by dsimp [N]; positivity)
      henergy
      (show 0 ≤ nodeBound by
        dsimp [nodeBound, initializationUnitIntervalMeshEnergyNodeThreshold]; positivity)
      hz k
    have hshell := mul_le_mul_of_nonneg_left hbound (Real.sqrt_nonneg (r : ℝ))
    have hanchor : 0 ≤ anchorBound := by
      dsimp [anchorBound, initializationHiddenZeroTaylorThreshold]; positivity
    have hfull : nodeBound + (Real.sqrt energyBound *
        Real.sqrt ((n : ℝ) * (4 : ℝ) ^ 11)) * (1 / N) ≤
        anchorBound + nodeBound + (Real.sqrt energyBound *
          Real.sqrt ((n : ℝ) * (4 : ℝ) ^ 11)) * (1 / N) := by linarith
    exact (not_lt_of_ge (hcap.trans
      ((mul_le_mul_of_nonneg_left hfull (Real.sqrt_nonneg _)).trans
        (by simpa only [r, N, δ, anchorBound, nodeBound, energyBound, Nat.cast_pow]
          using hshell)))) hk
  exact (measureReal_mono hsub).trans hs.2.1


/-- The initialized compactified-chord cap inherits the existing envelope's
inverse-log failure charge at the literal logarithmic-rank schedule. -/
theorem eventually_measureReal_initializedCompactifiedChord_norm_bad_le
    {R D : ℝ} (hR : 0 < R) (hD : 0 < D) :
    ∀ᶠ n : ℕ in atTop,
      let r := logarithmicHiddenRank R n
      (initializationProbabilitySpace n r :
        Measure (InitializationCoordinate n r → ℝ)).real
        {z | ∃ k : CompactifiedChordEndpoint,
          Real.sqrt (r : ℝ) * (Real.log (n : ℝ)) ^ (D / 3 + 3 / 4) <
            ‖hiddenCurveCompactifiedDividedDifferenceEuclideanVector (decodeInitialization z).1
              (decodeInitialization z).2 k.1.1 k.1.2‖} ≤ logarithmicTailTolerance n D := by
  exact eventually_measureReal_initializedCompactifiedChord_norm_bad_le_of_half_lt
    hR hD (by linarith)

end

end MMNNTrain
