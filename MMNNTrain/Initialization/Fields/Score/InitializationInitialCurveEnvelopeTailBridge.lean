import MMNNTrain.Initialization.Fields.Uniform.InitializationUniformFixedBlockUnitIntervalMeshEnergyGoodEvent
import MMNNTrain.Initialization.SourceOutput.InitializationUnitIntervalMeshEnergyGoodEventCalibration
import MMNNTrain.Initialization.Compression.Taylor.InitializationHiddenZeroTaylorThresholdCalibration
import MMNNTrain.Initialization.EntryKick.Fields.InitializationPostKickFiniteDerivativeShellPhysical
import MMNNTrain.Dynamics.Schedules.LogarithmicHiddenRank
import MMNNTrain.Dynamics.Schedules.LogarithmicHiddenRankTailRate
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Finite-mesh initialized hidden-curve envelope

This bridge uses only the actual Gaussian hidden-row tails, the unit-interval
mesh interpolation event, and one zero-order anchor.  Positive derivatives
are controlled through order eleven on an `n⁻²` mesh, so orders one through ten
extend to the full source interval.  The order-zero curve is recovered from
its value at the left endpoint and the already controlled first derivative.
No full-entry coordinate cap is used.

The final probability ledger is explicit in two failure allocations.  A
schedule adapter may set each allocation to half of `n^(-(D+8))`; proving that
the calibrated thresholds fit the manuscript envelope is kept as a separate
scalar asymptotic step.
-/

namespace MMNNTrain

open MeasureTheory ProbabilityTheory Set
open Filter
open scoped ENNReal

noncomputable section

/-- The extra mesh order needed to interpolate all displayed derivatives
through order ten. -/
def initializationInitialCurveEnvelopeMeshOrders : Finset ℕ := Finset.Icc 1 11

theorem initializationInitialCurveEnvelopeMeshOrders_nonempty :
    initializationInitialCurveEnvelopeMeshOrders.Nonempty := by
  refine ⟨1, ?_⟩
  simp [initializationInitialCurveEnvelopeMeshOrders]

theorem initializationInitialCurveEnvelopeMeshOrders_pos
    {m : ℕ} (hm : m ∈ initializationInitialCurveEnvelopeMeshOrders) : 0 < m := by
  simp only [initializationInitialCurveEnvelopeMeshOrders, Finset.mem_Icc] at hm
  omega

theorem initializationInitialCurveEnvelopeMeshOrders_le_eleven
    {m : ℕ} (hm : m ∈ initializationInitialCurveEnvelopeMeshOrders) : m ≤ 11 := by
  simp only [initializationInitialCurveEnvelopeMeshOrders, Finset.mem_Icc] at hm
  omega

/-- The good event combines the positive-order finite mesh/row-energy event
with the existing unconditional zeroth-order anchor event. -/
def initializationInitialCurveEnvelopeGoodEvent
    (n r N : ℕ) (nodeBound energyBound anchorBound : ℝ) :
    Set (InitializationCoordinate n r → ℝ) :=
  initializationUnitIntervalMeshEnergyGoodEvent n r N
    initializationInitialCurveEnvelopeMeshOrders nodeBound energyBound ∩
  (initializationHiddenZeroTaylorAbsTailEvent n r anchorBound)ᶜ

/-- Exact calibrated finite-event ledger: the two independently allocated
failure charges add, with no hidden full-entry or coordinate-cap event. -/
theorem initializationInitialCurveEnvelopeGoodEvent_measureReal_lower_calibrated
    (n r N : ℕ) (hn : n ≠ 0) (hr : r ≠ 0) (hN : 0 < N)
    {δmesh δanchor : ℝ} (hδmesh : 0 < δmesh) (hδanchor : 0 < δanchor)
    (hmeshNode : δmesh < 4 * ((N + 1 : ℕ) : ℝ) * (r : ℝ) *
      (initializationInitialCurveEnvelopeMeshOrders.card : ℝ))
    (hmeshEnergy : δmesh ≤ 4 * (r : ℝ) * (n : ℝ)) :
    1 - δmesh - δanchor ≤
      (initializationProbabilitySpace n r :
        Measure (InitializationCoordinate n r → ℝ)).real
        (initializationInitialCurveEnvelopeGoodEvent n r N
          (initializationUnitIntervalMeshEnergyNodeThreshold N r
            initializationInitialCurveEnvelopeMeshOrders.card 11 δmesh)
          (initializationUnitIntervalMeshEnergyRowThreshold n r δmesh)
          (initializationHiddenZeroTaylorThreshold r δanchor)) := by
  let μ : Measure (InitializationCoordinate n r → ℝ) := initializationProbabilitySpace n r
  have hmesh : 1 - δmesh ≤ μ.real
      (initializationUnitIntervalMeshEnergyGoodEvent n r N
        initializationInitialCurveEnvelopeMeshOrders
        (initializationUnitIntervalMeshEnergyNodeThreshold N r
          initializationInitialCurveEnvelopeMeshOrders.card 11 δmesh)
        (initializationUnitIntervalMeshEnergyRowThreshold n r δmesh)) := by
    simpa only [μ] using
      initializationUnitIntervalMeshEnergyGoodEvent_measureReal_lower_calibrated
        n r N 11 initializationInitialCurveEnvelopeMeshOrders hn hr hN
        initializationInitialCurveEnvelopeMeshOrders_nonempty
        (by
          intro m hm
          exact initializationInitialCurveEnvelopeMeshOrders_pos hm)
        hδmesh hmeshNode hmeshEnergy (by
          intro m hm
          exact initializationInitialCurveEnvelopeMeshOrders_le_eleven hm)
  have hanchor : μ.real (initializationHiddenZeroTaylorAbsTailEvent n r
      (initializationHiddenZeroTaylorThreshold r δanchor)) ≤ δanchor := by
    simpa only [μ] using
      initialization_hiddenZeroTaylorFiniteUnion_absTail_measure_le_calibrated
        n r hn hr hδanchor
  simpa only [μ, initializationInitialCurveEnvelopeGoodEvent] using
    measureReal_inter_compl_lower_of_measure_le μ
      (initializationUnitIntervalMeshEnergyGoodEvent n r N
        initializationInitialCurveEnvelopeMeshOrders
        (initializationUnitIntervalMeshEnergyNodeThreshold N r
          initializationInitialCurveEnvelopeMeshOrders.card 11 δmesh)
        (initializationUnitIntervalMeshEnergyRowThreshold n r δmesh))
      (initializationHiddenZeroTaylorAbsTailEvent n r
        (initializationHiddenZeroTaylorThreshold r δanchor)) hmesh hanchor

/-- Polynomial-width failure allocation for the initialized curve envelope.
The mesh event and zero-order anchor each receive half the target charge. -/
noncomputable def initializationInitialCurveEnvelopeFailureAllocation
    (n : ℕ) (D : ℝ) : ℝ :=
  ((n : ℝ) ^ (-(D + 8))) / 2

/-- The initialized envelope event has the manuscript's polynomial-width
failure charge on the explicit `N = n^2` mesh.  Its threshold bounds are kept
in their exact calibrated form for the pointwise envelope theorem below. -/
theorem eventually_initializationInitialCurveEnvelopeGoodEvent_measureReal_lower_polynomialSchedule
    {R D : ℝ} (hR : 0 < R) (hD : 0 < D) :
    ∀ᶠ n : ℕ in atTop,
      let r := logarithmicHiddenRank R n
      let δ := initializationInitialCurveEnvelopeFailureAllocation n D
      1 - (n : ℝ) ^ (-(D + 8)) ≤
        (initializationProbabilitySpace n r :
          Measure (InitializationCoordinate n r → ℝ)).real
          (initializationInitialCurveEnvelopeGoodEvent n r (n ^ 2)
            (initializationUnitIntervalMeshEnergyNodeThreshold (n ^ 2) r
              initializationInitialCurveEnvelopeMeshOrders.card 11 δ)
            (initializationUnitIntervalMeshEnergyRowThreshold n r δ)
            (initializationHiddenZeroTaylorThreshold r δ)) := by
  have hrank : ∀ᶠ n : ℕ in atTop, 1 ≤ logarithmicHiddenRank R n :=
    (tendsto_logarithmicHiddenRank_atTop hR).eventually (eventually_ge_atTop 1)
  filter_upwards [eventually_gt_atTop 1, hrank] with n hn hrank
  let r := logarithmicHiddenRank R n
  let N := n ^ 2
  let δ := initializationInitialCurveEnvelopeFailureAllocation n D
  have hn0 : n ≠ 0 := by omega
  have hr0 : r ≠ 0 := by dsimp only [r]; omega
  have hN : 0 < N := by dsimp only [N]; positivity
  have hnReal : 1 ≤ (n : ℝ) := by exact_mod_cast (Nat.one_le_of_lt hn)
  have hrReal : 1 ≤ (r : ℝ) := by exact_mod_cast hrank
  have hpow : (n : ℝ) ^ (-(D + 8)) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos hnReal (by linarith)
  have hδpos : 0 < δ := by
    dsimp [δ, initializationInitialCurveEnvelopeFailureAllocation]
    positivity
  have hδle : δ ≤ 1 := by
    dsimp [δ, initializationInitialCurveEnvelopeFailureAllocation]
    nlinarith
  have hcard :
      (initializationInitialCurveEnvelopeMeshOrders.card : ℝ) = 11 := by
    simp [initializationInitialCurveEnvelopeMeshOrders]
  have hmeshNode : δ < 4 * ((N + 1 : ℕ) : ℝ) * (r : ℝ) *
      (initializationInitialCurveEnvelopeMeshOrders.card : ℝ) := by
    have hNReal : 1 ≤ ((N + 1 : ℕ) : ℝ) := by
      exact_mod_cast (show 1 ≤ N + 1 by omega)
    rw [hcard]
    nlinarith
  have hmeshEnergy : δ ≤ 4 * (r : ℝ) * (n : ℝ) := by
    nlinarith
  have hbase := initializationInitialCurveEnvelopeGoodEvent_measureReal_lower_calibrated
    n r N hn0 hr0 hN hδpos hδpos hmeshNode hmeshEnergy
  have hcharge :
      1 - (n : ℝ) ^ (-(D + 8)) = 1 - δ - δ := by
    dsimp [δ, initializationInitialCurveEnvelopeFailureAllocation]
    ring
  simpa only [r, N, δ, hcharge] using hbase

set_option maxHeartbeats 800000 in
/-- The calibrated initialized envelope fits any fixed log power strictly
above one half, independently of its confidence exponent. -/
theorem eventually_initializationInitialCurveEnvelope_calibratedBound_le_log_power_of_half_lt
    {R D p : ℝ} (hR : 0 < R) (hD : 0 < D) (hp : (1 / 2 : ℝ) < p) :
    ∀ᶠ n : ℕ in atTop,
      initializationHiddenZeroTaylorThreshold (logarithmicHiddenRank R n)
          (initializationInitialCurveEnvelopeFailureAllocation n D) +
        initializationUnitIntervalMeshEnergyNodeThreshold (n ^ 2)
          (logarithmicHiddenRank R n)
          initializationInitialCurveEnvelopeMeshOrders.card 11
          (initializationInitialCurveEnvelopeFailureAllocation n D) +
        (Real.sqrt (initializationUnitIntervalMeshEnergyRowThreshold n
          (logarithmicHiddenRank R n)
          (initializationInitialCurveEnvelopeFailureAllocation n D)) *
          Real.sqrt ((n : ℝ) * (4 : ℝ) ^ 11)) * (1 / (n ^ 2 : ℝ)) ≤
        (Real.log (n : ℝ)) ^ (p) := by
  have hlog : Tendsto (fun n : ℕ ↦ Real.log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hlogPower : Tendsto (fun n : ℕ ↦
      (Real.log (n : ℝ)) ^ (p - 1 / 2)) atTop atTop :=
    (tendsto_rpow_atTop (by linarith : 0 < p - 1 / 2)).comp hlog
  have hlogOne : ∀ᶠ n : ℕ in atTop, 1 ≤ Real.log (n : ℝ) :=
    hlog.eventually (eventually_ge_atTop 1)
  have hrankOne : ∀ᶠ n : ℕ in atTop, 1 ≤ (logarithmicHiddenRank R n : ℝ) := by
    filter_upwards [
      (tendsto_logarithmicHiddenRank_atTop hR).eventually (eventually_ge_atTop 1)]
      with n hn
    exact_mod_cast hn
  let cLog := D + 720
  let cNode := 2 * (4 : ℝ) ^ 11 / 3
  let cAnchor := (8 / 3 : ℝ)
  let cRow := (2 / 3 : ℝ) * cLog
  let cScale := (4 : ℝ) ^ 11
  let cTotal := Real.sqrt (cNode * cLog) + Real.sqrt (cAnchor * cLog) +
    Real.sqrt (cRow * cScale)
  have hcLog : 0 < cLog := by dsimp [cLog]; linarith
  have hcNode : 0 < cNode := by dsimp [cNode]; positivity
  have hcAnchor : 0 < cAnchor := by dsimp [cAnchor]; norm_num
  have hcRow : 0 < cRow := by dsimp [cRow]; positivity
  have hcScale : 0 < cScale := by dsimp [cScale]; positivity
  have hcTotal : 0 ≤ cTotal := by dsimp [cTotal]; positivity
  have hlargeTotal : ∀ᶠ n : ℕ in atTop,
      cTotal ≤ (Real.log (n : ℝ)) ^ (p - 1 / 2) :=
    hlogPower.eventually (eventually_ge_atTop cTotal)
  filter_upwards [eventually_ge_atTop 2,
    eventually_logarithmicHiddenRank_cast_le_two_mul (R := R), hlargeTotal,
    hlogOne, hrankOne] with n hn hrank hlargeTotal hlogOne hrankOne
  let z := (n : ℝ)
  let r := logarithmicHiddenRank R n
  let δ := initializationInitialCurveEnvelopeFailureAllocation n D
  let N := n ^ 2
  have hnReal : 1 ≤ z := by
    have hn' : (2 : ℝ) ≤ z := by
      dsimp [z]
      exact_mod_cast hn
    linarith
  have hnPos : 0 < z := by linarith
  have hlogOne' : 1 ≤ Real.log z := by simpa only [z] using hlogOne
  have hrankBound : (r : ℝ) ≤ 2 * z := by simpa only [r, z] using hrank
  have hrankOne' : 1 ≤ (r : ℝ) := by simpa only [r] using hrankOne
  have hδpos : 0 < δ := by
    dsimp [δ, initializationInitialCurveEnvelopeFailureAllocation]
    positivity
  have hδle : δ ≤ 1 / 2 := by
    have hpow : z ^ (-(D + 8)) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos hnReal (by linarith)
    dsimp [δ, initializationInitialCurveEnvelopeFailureAllocation]
    nlinarith
  have hδinv : δ⁻¹ = 2 * z ^ (D + 8) := by
    dsimp [δ, initializationInitialCurveEnvelopeFailureAllocation]
    rw [Real.rpow_neg hnPos.le]
    field_simp [Real.rpow_pos_of_pos hnPos]
  have hNadd : ((n ^ 2 + 1 : ℕ) : ℝ) ≤ 2 * z ^ 2 := by
    push_cast
    nlinarith [sq_nonneg (z - 1)]
  have hpower : z ^ 2 * z * z ^ (D + 8) = z ^ (D + 11) := by
    calc
      z ^ 2 * z * z ^ (D + 8) = z ^ 3 * z ^ (D + 8) := by ring
      _ = z ^ (3 : ℝ) * z ^ (D + 8) := by
        exact congrArg (fun x : ℝ => x * z ^ (D + 8))
          (Real.rpow_natCast z 3).symm
      _ = z ^ ((3 : ℝ) + (D + 8)) :=
        (Real.rpow_add hnPos (3 : ℝ) (D + 8)).symm
      _ = z ^ (D + 11) := by congr 1; ring
  let nodeArg := 4 * ((N + 1 : ℕ) : ℝ) * (r : ℝ) * 11 / δ
  let rowArg := 4 * (r : ℝ) * z / δ
  let anchorArg := 4 * (r : ℝ) / δ
  have hnodeArgPos : 0 < nodeArg := by dsimp [nodeArg]; positivity
  have hrowArgPos : 0 < rowArg := by dsimp [rowArg]; positivity
  have hanchorArgPos : 0 < anchorArg := by dsimp [anchorArg]; positivity
  have hnodeArgBound : nodeArg ≤ 704 * z ^ (D + 11) := by
    dsimp [nodeArg, N]
    rw [div_eq_mul_inv, hδinv]
    calc
      4 * ((n ^ 2 + 1 : ℕ) : ℝ) * (r : ℝ) * 11 *
          (2 * z ^ (D + 8)) ≤
        4 * (2 * z ^ 2) * (2 * z) * 11 * (2 * z ^ (D + 8)) := by
          gcongr
      _ = 352 * z ^ (D + 11) := by
        calc
          _ = 352 * (z ^ 2 * z * z ^ (D + 8)) := by ring
          _ = 352 * z ^ (D + 11) := by rw [hpower]
      _ ≤ 704 * z ^ (D + 11) :=
        mul_le_mul_of_nonneg_right (by norm_num : (352 : ℝ) ≤ 704)
          (Real.rpow_nonneg hnPos.le _)
  have hrowArgLe : rowArg ≤ nodeArg := by
    have hnrow : z ≤ 11 * ((n ^ 2 + 1 : ℕ) : ℝ) := by
      push_cast
      nlinarith [sq_nonneg (z - 1)]
    have hnum : 4 * (r : ℝ) * z ≤
        4 * ((n ^ 2 + 1 : ℕ) : ℝ) * (r : ℝ) * 11 := by
      calc
        4 * (r : ℝ) * z ≤ 4 * (r : ℝ) *
            (11 * ((n ^ 2 + 1 : ℕ) : ℝ)) :=
          mul_le_mul_of_nonneg_left hnrow (by positivity)
        _ = 4 * ((n ^ 2 + 1 : ℕ) : ℝ) * (r : ℝ) * 11 := by ring
    change (4 * (r : ℝ) * z) / δ ≤
      (4 * ((N + 1 : ℕ) : ℝ) * (r : ℝ) * 11) / δ
    exact div_le_div_of_nonneg_right hnum hδpos.le
  have hanchorArgLe : anchorArg ≤ rowArg := by
    have hnum : 4 * (r : ℝ) ≤ 4 * (r : ℝ) * z := by
      calc
        4 * (r : ℝ) = (4 * (r : ℝ)) * 1 := by ring
        _ ≤ (4 * (r : ℝ)) * z :=
          mul_le_mul_of_nonneg_left hnReal (by positivity)
    change (4 * (r : ℝ)) / δ ≤ (4 * (r : ℝ) * z) / δ
    exact div_le_div_of_nonneg_right hnum hδpos.le
  have hlogNode : Real.log nodeArg ≤ cLog * Real.log z := by
    have hbasePos : 0 < 704 * z ^ (D + 11) := by positivity
    have hlogBase : Real.log (704 * z ^ (D + 11)) =
        Real.log 704 + (D + 11) * Real.log z := by
      rw [Real.log_mul (by norm_num) (Real.rpow_pos_of_pos hnPos _).ne',
        Real.log_rpow hnPos]
    have hlog704 : Real.log (704 : ℝ) ≤ 704 :=
      Real.log_le_self (by norm_num)
    calc
      Real.log nodeArg ≤ Real.log (704 * z ^ (D + 11)) :=
        Real.log_le_log hnodeArgPos hnodeArgBound
      _ = Real.log 704 + (D + 11) * Real.log z := hlogBase
      _ ≤ cLog * Real.log z := by
        dsimp [cLog]
        nlinarith [mul_nonneg (by norm_num : (0 : ℝ) ≤ 704)
          (sub_nonneg.mpr hlogOne')]
  have hlogRow : Real.log rowArg ≤ cLog * Real.log z :=
    (Real.log_le_log hrowArgPos hrowArgLe).trans hlogNode
  have hlogAnchor : Real.log anchorArg ≤ cLog * Real.log z :=
    (Real.log_le_log hanchorArgPos hanchorArgLe).trans hlogRow
  have hrowArgOne : 1 ≤ rowArg := by
    apply (le_div_iff₀ hδpos).2
    have hprod : 1 ≤ (r : ℝ) * z := one_le_mul_of_one_le_of_one_le
      hrankOne' hnReal
    nlinarith [hδle]
  have hnodeArgOne : 1 ≤ nodeArg := by
    apply (le_div_iff₀ hδpos).2
    have hNatNonzero : n ^ 2 + 1 ≠ 0 := by omega
    have hNone : (1 : ℝ) ≤ ((n ^ 2 + 1 : ℕ) : ℝ) := by
      exact_mod_cast (Nat.one_le_iff_ne_zero.mpr hNatNonzero)
    have hcoeff : 1 ≤ ((n ^ 2 + 1 : ℕ) : ℝ) * (r : ℝ) * 11 := by
      exact one_le_mul_of_one_le_of_one_le
        (one_le_mul_of_one_le_of_one_le hNone hrankOne') (by norm_num)
    nlinarith [hδle]
  have hanchorArgOne : 1 ≤ anchorArg := by
    apply (le_div_iff₀ hδpos).2
    nlinarith [hδle, hrankOne']
  have hrowLogNonneg : 0 ≤ Real.log rowArg := Real.log_nonneg hrowArgOne
  have hnodeLogNonneg : 0 ≤ Real.log nodeArg := Real.log_nonneg hnodeArgOne
  have hanchorLogNonneg : 0 ≤ Real.log anchorArg := Real.log_nonneg hanchorArgOne
  have hnodeBound :
      initializationUnitIntervalMeshEnergyNodeThreshold N r
        initializationInitialCurveEnvelopeMeshOrders.card 11 δ ≤
        Real.sqrt (cNode * cLog) * Real.sqrt (Real.log z) := by
    have hcard : initializationInitialCurveEnvelopeMeshOrders.card = 11 := by
      simp [initializationInitialCurveEnvelopeMeshOrders]
    have hrad :
        (2 * (4 : ℝ) ^ 11 / 3) * Real.log nodeArg ≤
          (cNode * cLog) * Real.log z := by
      calc
        _ ≤ (2 * (4 : ℝ) ^ 11 / 3) * (cLog * Real.log z) :=
          mul_le_mul_of_nonneg_left hlogNode (by positivity)
        _ = (cNode * cLog) * Real.log z := by dsimp [cNode]; ring
    unfold initializationUnitIntervalMeshEnergyNodeThreshold
    rw [hcard]
    have hargEq :
        4 * ((N + 1 : ℕ) : ℝ) * (r : ℝ) * ((11 : ℕ) : ℝ) / δ = nodeArg := by
      simp [nodeArg]
    rw [hargEq]
    calc
      Real.sqrt ((2 * (4 : ℝ) ^ 11 / 3) * Real.log nodeArg) ≤
          Real.sqrt ((cNode * cLog) * Real.log z) := Real.sqrt_le_sqrt hrad
      _ = Real.sqrt (cNode * cLog) * Real.sqrt (Real.log z) :=
        Real.sqrt_mul (by positivity : 0 ≤ cNode * cLog) (Real.log z)
  have hanchorBound :
      initializationHiddenZeroTaylorThreshold r δ ≤
        Real.sqrt (cAnchor * cLog) * Real.sqrt (Real.log z) := by
    have hrad :
        (8 / 3 : ℝ) * Real.log anchorArg ≤
          (cAnchor * cLog) * Real.log z := by
      calc
        _ ≤ (8 / 3 : ℝ) * (cLog * Real.log z) :=
          mul_le_mul_of_nonneg_left hlogAnchor (by norm_num)
        _ = (cAnchor * cLog) * Real.log z := by dsimp [cAnchor]; ring
    unfold initializationHiddenZeroTaylorThreshold
    have hargEq : 4 * (r : ℝ) / δ = anchorArg := by rfl
    rw [hargEq]
    calc
      Real.sqrt ((8 / 3 : ℝ) * Real.log anchorArg) ≤
          Real.sqrt ((cAnchor * cLog) * Real.log z) := Real.sqrt_le_sqrt hrad
      _ = Real.sqrt (cAnchor * cLog) * Real.sqrt (Real.log z) :=
        Real.sqrt_mul (by positivity : 0 ≤ cAnchor * cLog) (Real.log z)
  have henergyBound :
      initializationUnitIntervalMeshEnergyRowThreshold n r δ ≤ cRow * Real.log z := by
    unfold initializationUnitIntervalMeshEnergyRowThreshold
    calc
      (2 / 3 : ℝ) * Real.log rowArg ≤
          (2 / 3 : ℝ) * (cLog * Real.log z) :=
        mul_le_mul_of_nonneg_left hlogRow (by norm_num)
      _ = cRow * Real.log z := by dsimp [cRow]; ring
  have henergyNonneg : 0 ≤ initializationUnitIntervalMeshEnergyRowThreshold n r δ := by
    change 0 ≤ (2 / 3 : ℝ) * Real.log rowArg
    exact mul_nonneg (by norm_num) hrowLogNonneg
  have hscale :
      Real.sqrt (z * cScale) * (1 / (n ^ 2 : ℝ)) ≤ Real.sqrt cScale := by
    have hden : 0 < z ^ 2 := pow_pos hnPos _
    have hsqrt : Real.sqrt (z * cScale) ≤ z ^ 2 * Real.sqrt cScale := by
      apply Real.sqrt_le_iff.mpr
      constructor
      · positivity
      · calc
          z * cScale ≤ z ^ 4 * cScale := by
            exact mul_le_mul_of_nonneg_right
              (by
                calc
                  z = 1 * z := by ring
                  _ ≤ z ^ 3 * z := by
                    exact mul_le_mul_of_nonneg_right (one_le_pow₀ hnReal) hnPos.le
                  _ = z ^ 4 := by ring) (by positivity)
          _ = (z ^ 2 * Real.sqrt cScale) ^ 2 := by
            rw [mul_pow, Real.sq_sqrt (by positivity : 0 ≤ cScale)]
            ring
    have hratio : Real.sqrt (z * cScale) / z ^ 2 ≤ Real.sqrt cScale :=
      (div_le_iff₀ hden).2 (by simpa only [mul_comm] using hsqrt)
    simpa [div_eq_mul_inv, z, Nat.cast_pow] using hratio
  have hinterp :
      (Real.sqrt (initializationUnitIntervalMeshEnergyRowThreshold n r δ) *
        Real.sqrt (z * cScale)) * (1 / (n ^ 2 : ℝ)) ≤
        Real.sqrt (cRow * cScale) * Real.sqrt (Real.log z) := by
    have hroot :
        Real.sqrt (initializationUnitIntervalMeshEnergyRowThreshold n r δ) ≤
          Real.sqrt (cRow * Real.log z) := Real.sqrt_le_sqrt henergyBound
    calc
      (Real.sqrt (initializationUnitIntervalMeshEnergyRowThreshold n r δ) *
          Real.sqrt (z * cScale)) * (1 / (n ^ 2 : ℝ)) ≤
        Real.sqrt (cRow * Real.log z) * Real.sqrt cScale := by
          rw [mul_assoc]
          exact mul_le_mul hroot hscale (by positivity) (by positivity)
      _ = Real.sqrt (cRow * cScale) * Real.sqrt (Real.log z) := by
        calc
          _ = Real.sqrt ((cRow * Real.log z) * cScale) :=
            (Real.sqrt_mul
              (mul_nonneg (by positivity)
                (le_trans (by norm_num) hlogOne'))
              cScale).symm
          _ = Real.sqrt ((cRow * cScale) * Real.log z) := by congr 1; ring
          _ = _ := Real.sqrt_mul (by positivity : 0 ≤ cRow * cScale) (Real.log z)
  have hsum :
      initializationHiddenZeroTaylorThreshold r δ +
        initializationUnitIntervalMeshEnergyNodeThreshold N r
          initializationInitialCurveEnvelopeMeshOrders.card 11 δ +
        (Real.sqrt (initializationUnitIntervalMeshEnergyRowThreshold n r δ) *
          Real.sqrt (z * cScale)) * (1 / (n ^ 2 : ℝ)) ≤
        cTotal * Real.sqrt (Real.log z) := by
    calc
      _ ≤ (Real.sqrt (cAnchor * cLog) * Real.sqrt (Real.log z) +
          Real.sqrt (cNode * cLog) * Real.sqrt (Real.log z)) +
          Real.sqrt (cRow * cScale) * Real.sqrt (Real.log z) :=
        add_le_add (add_le_add hanchorBound hnodeBound) hinterp
      _ = cTotal * Real.sqrt (Real.log z) := by dsimp [cTotal]; ring
  have hlogRoot : 0 ≤ Real.sqrt (Real.log z) := Real.sqrt_nonneg _
  have hfinal : cTotal * Real.sqrt (Real.log z) ≤
      (Real.log z) ^ (p) := by
    have hlogPos : 0 < Real.log z := by linarith
    rw [show p = (1 / 2 : ℝ) + (p - 1 / 2) by ring,
      Real.rpow_add hlogPos, ← Real.sqrt_eq_rpow]
    simpa [mul_comm] using mul_le_mul_of_nonneg_right hlargeTotal hlogRoot
  have hcard : initializationInitialCurveEnvelopeMeshOrders.card = 11 := by
    simp [initializationInitialCurveEnvelopeMeshOrders]
  simpa [r, δ, N, z, cScale, hcard] using hsum.trans hfinal


/-- The exact mesh and anchor thresholds from the polynomial failure
allocation fit below the paper's shell envelope when we choose the permitted
slack `δ_exp = 3/4`.  The mesh interpolation error is included. -/
theorem eventually_initializationInitialCurveEnvelope_calibratedBound_le_log_power
    {R D : ℝ} (hR : 0 < R) (hD : 0 < D) :
    ∀ᶠ n : ℕ in atTop,
      initializationHiddenZeroTaylorThreshold (logarithmicHiddenRank R n)
          (initializationInitialCurveEnvelopeFailureAllocation n D) +
        initializationUnitIntervalMeshEnergyNodeThreshold (n ^ 2)
          (logarithmicHiddenRank R n)
          initializationInitialCurveEnvelopeMeshOrders.card 11
          (initializationInitialCurveEnvelopeFailureAllocation n D) +
        (Real.sqrt (initializationUnitIntervalMeshEnergyRowThreshold n
          (logarithmicHiddenRank R n)
          (initializationInitialCurveEnvelopeFailureAllocation n D)) *
          Real.sqrt ((n : ℝ) * (4 : ℝ) ^ 11)) * (1 / (n ^ 2 : ℝ)) ≤
        (Real.log (n : ℝ)) ^ (D / 3 + 3 / 4) := by
  exact eventually_initializationInitialCurveEnvelope_calibratedBound_le_log_power_of_half_lt
    hR hD (by linarith)

/-- Every positive derivative through order ten has an all-source bound on
the finite-mesh good event.  The displayed interpolation term is the exact
one supplied by the reusable source-mesh theorem. -/
theorem initializationInitialCurveEnvelopeGoodEvent_positiveDerivative_abs_le
    {n r N : ℕ} {nodeBound energyBound anchorBound : ℝ}
    {z : InitializationCoordinate n r → ℝ}
    (hN : 0 < N)
    (hz : z ∈ initializationInitialCurveEnvelopeGoodEvent
      n r N nodeBound energyBound anchorBound)
    {m : ℕ} (hm : 1 ≤ m) (hm10 : m ≤ 10)
    (i : Fin r) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    |iteratedDerivWithin m
      (sourceTaylorRescaled (hiddenCoordinate (decodeInitialization z).1
        (decodeInitialization z).2 i)) (Icc 0 1) t| ≤
      nodeBound + (Real.sqrt energyBound *
        Real.sqrt ((n : ℝ) * (4 : ℝ) ^ (m + 1))) * (1 / N) := by
  have hmOrders : m ∈ initializationInitialCurveEnvelopeMeshOrders := by
    simp only [initializationInitialCurveEnvelopeMeshOrders, Finset.mem_Icc]
    omega
  exact initializationUnitIntervalMeshEnergyGoodEvent_derivative_bound
    N initializationInitialCurveEnvelopeMeshOrders m nodeBound hN hmOrders hz.1 i ht

/-- A convenient common interpolation error for all requested positive
orders. -/
theorem initializationInitialCurveEnvelopeGoodEvent_positiveDerivative_abs_le_common
    {n r N : ℕ} {nodeBound energyBound anchorBound : ℝ}
    {z : InitializationCoordinate n r → ℝ}
    (hN : 0 < N) (_hτ : 0 ≤ energyBound)
    (hz : z ∈ initializationInitialCurveEnvelopeGoodEvent
      n r N nodeBound energyBound anchorBound)
    {m : ℕ} (hm : 1 ≤ m) (hm10 : m ≤ 10)
    (i : Fin r) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    |iteratedDerivWithin m
      (sourceTaylorRescaled (hiddenCoordinate (decodeInitialization z).1
        (decodeInitialization z).2 i)) (Icc 0 1) t| ≤
      nodeBound + (Real.sqrt energyBound *
        Real.sqrt ((n : ℝ) * (4 : ℝ) ^ 11)) * (1 / N) := by
  have hbase := initializationInitialCurveEnvelopeGoodEvent_positiveDerivative_abs_le
    hN hz hm hm10 i ht
  have hpow : (4 : ℝ) ^ (m + 1) ≤ (4 : ℝ) ^ 11 := by
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  have hsqrt : Real.sqrt ((n : ℝ) * (4 : ℝ) ^ (m + 1)) ≤
      Real.sqrt ((n : ℝ) * (4 : ℝ) ^ 11) := by
    apply Real.sqrt_le_sqrt
    exact mul_le_mul_of_nonneg_left hpow (Nat.cast_nonneg n)
  have hcoef : 0 ≤ Real.sqrt energyBound *
      (Real.sqrt ((n : ℝ) * (4 : ℝ) ^ (m + 1))) := by positivity
  have hNreal : 0 < (N : ℝ) := by exact_mod_cast hN
  calc
    |iteratedDerivWithin m
      (sourceTaylorRescaled (hiddenCoordinate (decodeInitialization z).1
        (decodeInitialization z).2 i)) (Icc 0 1) t| ≤
      nodeBound + (Real.sqrt energyBound *
        Real.sqrt ((n : ℝ) * (4 : ℝ) ^ (m + 1))) * (1 / N) := hbase
    _ ≤ nodeBound + (Real.sqrt energyBound *
        Real.sqrt ((n : ℝ) * (4 : ℝ) ^ 11)) * (1 / N) := by
      gcongr

/-- The anchor event controls the actual zero-order source-rescaled curve at
the left endpoint, separately for every hidden coordinate. -/
theorem initializationInitialCurveEnvelopeGoodEvent_anchor_abs_le
    {n r N : ℕ} {nodeBound energyBound anchorBound : ℝ}
    {z : InitializationCoordinate n r → ℝ}
    (hz : z ∈ initializationInitialCurveEnvelopeGoodEvent
      n r N nodeBound energyBound anchorBound) (i : Fin r) :
    |iteratedDerivWithin 0
      (sourceTaylorRescaled (hiddenCoordinate (decodeInitialization z).1
        (decodeInitialization z).2 i)) (Icc 0 1) 0| < anchorBound := by
  have hnot : ¬ anchorBound ≤ |iteratedDerivWithin 0
      (sourceTaylorRescaled (hiddenCoordinate (decodeInitialization z).1
        (decodeInitialization z).2 i)) (Icc 0 1) 0| := by
    intro hle
    apply hz.2
    exact Set.mem_iUnion.mpr ⟨i, hle⟩
  exact lt_of_not_ge hnot

/-- The first-derivative continuum bound propagates the order-zero anchor to
the whole rescaled source interval by the one-dimensional mean-value theorem. -/
theorem abs_sourceTaylorRescaled_hiddenCoordinate_le_of_anchor_and_derivative
    {n r : ℕ} (fixed : FixedParameters n r) (trainable : TrainableParameters n r)
    (i : Fin r) {A B : ℝ} (_hA : 0 ≤ A) (hB : 0 ≤ B)
    (hanchor : |iteratedDerivWithin 0
      (sourceTaylorRescaled (hiddenCoordinate fixed trainable i))
      (Icc 0 1) 0| ≤ A)
    (hderiv : ∀ t ∈ Icc (0 : ℝ) 1,
      |iteratedDerivWithin 1
        (sourceTaylorRescaled (hiddenCoordinate fixed trainable i))
        (Icc 0 1) t| ≤ B)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    |iteratedDerivWithin 0
      (sourceTaylorRescaled (hiddenCoordinate fixed trainable i))
      (Icc 0 1) t| ≤ A + B := by
  let f := sourceTaylorRescaled (hiddenCoordinate fixed trainable i)
  have hf : ContDiff ℝ 1 f := by
    dsimp [f]
    exact contDiff_sourceTaylorRescaled_hiddenCoordinate 1 fixed trainable i
  have hfd : Differentiable ℝ f := hf.differentiable (by norm_num)
  have hderiv' : ∀ x ∈ Icc (0 : ℝ) 1, ‖deriv f x‖ ≤ B := by
    intro x hx
    have hwithin := hderiv x hx
    have hiter : iteratedDerivWithin 1 f (Icc (0 : ℝ) 1) x = deriv f x := by
      rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc (by norm_num))
        hf.contDiffAt hx, iteratedDeriv_one]
    rw [← hiter, Real.norm_eq_abs]
    exact hwithin
  have hvariation := Convex.norm_image_sub_le_of_norm_deriv_le
    (f := f) (s := Icc (0 : ℝ) 1)
    (fun x _ => hfd x)
    (fun x hx => hderiv' x hx)
    (convex_Icc (0 : ℝ) 1)
    (show (0 : ℝ) ∈ Icc (0 : ℝ) 1 by norm_num) ht
  have hvariation' : |f t - f 0| ≤ B * |t - 0| := by
    simpa only [Real.norm_eq_abs] using hvariation
  have hdist : |t - 0| ≤ 1 := by
    rw [sub_zero, abs_of_nonneg ht.1]
    exact ht.2
  have hvariation'' : |f t - f 0| ≤ B := by
    simpa only [mul_one] using
      hvariation'.trans (mul_le_mul_of_nonneg_left hdist hB)
  have h0 : |f 0| ≤ A := by
    simpa only [f, iteratedDerivWithin_zero] using hanchor
  have hgoal : |f t| ≤ A + B := by
    calc
      |f t| = |f 0 + (f t - f 0)| := by congr 1; ring
      _ ≤ |f 0| + |f t - f 0| := abs_add_le _ _
      _ ≤ A + B := add_le_add h0 hvariation''
  simpa only [f, iteratedDerivWithin_zero] using hgoal

/-- On the combined good event, order zero is bounded over the full source
interval by the anchor threshold plus the order-one mesh envelope. -/
theorem initializationInitialCurveEnvelopeGoodEvent_orderZero_abs_le
    {n r N : ℕ} {nodeBound energyBound anchorBound : ℝ}
    {z : InitializationCoordinate n r → ℝ}
    (hN : 0 < N) (hτ : 0 ≤ energyBound)
    (hz : z ∈ initializationInitialCurveEnvelopeGoodEvent
      n r N nodeBound energyBound anchorBound)
    (hanchor : 0 ≤ anchorBound) (hnodeBound : 0 ≤ nodeBound)
    (i : Fin r) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    |iteratedDerivWithin 0
      (sourceTaylorRescaled (hiddenCoordinate (decodeInitialization z).1
        (decodeInitialization z).2 i)) (Icc 0 1) t| ≤
      anchorBound + nodeBound + (Real.sqrt energyBound *
        Real.sqrt ((n : ℝ) * (4 : ℝ) ^ 11)) * (1 / N) := by
  have hzero := initializationInitialCurveEnvelopeGoodEvent_anchor_abs_le hz i
  have hfirst := initializationInitialCurveEnvelopeGoodEvent_positiveDerivative_abs_le_common
    hN hτ hz (m := 1) (by norm_num) (by norm_num) i ht
  have hzero' : |iteratedDerivWithin 0
      (sourceTaylorRescaled (hiddenCoordinate (decodeInitialization z).1
        (decodeInitialization z).2 i)) (Icc 0 1) 0| ≤ anchorBound := hzero.le
  have hB : 0 ≤ nodeBound + (Real.sqrt energyBound *
      Real.sqrt ((n : ℝ) * (4 : ℝ) ^ 11)) * (1 / N) := by
    positivity
  have hbound := abs_sourceTaylorRescaled_hiddenCoordinate_le_of_anchor_and_derivative
    (decodeInitialization z).1 (decodeInitialization z).2 i hanchor hB hzero' ?_ ht
  · simpa only [add_assoc] using hbound
  · intro u hu
    exact initializationInitialCurveEnvelopeGoodEvent_positiveDerivative_abs_le_common
      hN hτ hz (m := 1) (by norm_num) (by norm_num) i hu

/-- Euclidean aggregation of a common coordinatewise derivative envelope.
This is the exact normalization appearing in the manuscript. -/
theorem norm_initializationInitialPhysicalHiddenDerivativeVector_le_of_coordinate_bounds
    {n r : ℕ} (z : InitializationCoordinate n r → ℝ) (m : ℕ) (x : ℝ)
    {B : ℝ} (hB : 0 ≤ B)
    (hcoord : ∀ i : Fin r,
      |iteratedDerivWithin m
        (hiddenCoordinate (decodeInitialization z).1 (decodeInitialization z).2 i)
      (Icc (-1 : ℝ) 1) x| ≤ B) :
    ‖WithLp.toLp 2 (fun i : Fin r => iteratedDerivWithin m
      (hiddenCoordinate (decodeInitialization z).1 (decodeInitialization z).2 i)
      (Icc (-1 : ℝ) 1) x)‖ ≤ Real.sqrt (r : ℝ) * B := by
  rw [EuclideanSpace.norm_eq]
  have hsum : (∑ i : Fin r,
      |iteratedDerivWithin m
        (hiddenCoordinate (decodeInitialization z).1 (decodeInitialization z).2 i)
        (Icc (-1 : ℝ) 1) x| ^ 2) ≤ (r : ℝ) * B ^ 2 := by
    calc
      _ ≤ ∑ _i : Fin r, B ^ 2 := by
        apply Finset.sum_le_sum
        intro i _
        exact (sq_le_sq₀ (abs_nonneg _) hB).2 (hcoord i)
      _ = (r : ℝ) * B ^ 2 := by simp
  simp only [Real.norm_eq_abs]
  have hsqrt := Real.sqrt_le_sqrt hsum
  have hright : Real.sqrt ((r : ℝ) * B ^ 2) = Real.sqrt (r : ℝ) * B := by
    rw [Real.sqrt_mul (Nat.cast_nonneg r), Real.sqrt_sq_eq_abs, abs_of_nonneg hB]
  calc
    Real.sqrt (∑ i : Fin r,
        |iteratedDerivWithin m
          (hiddenCoordinate (decodeInitialization z).1 (decodeInitialization z).2 i)
          (Icc (-1 : ℝ) 1) x| ^ 2) ≤ Real.sqrt ((r : ℝ) * B ^ 2) := hsqrt
    _ = Real.sqrt (r : ℝ) * B := hright

/-- Convert the unit-interval mesh derivative envelope back to physical
coordinates.  The affine rescaling multiplies an order-`m` derivative by
`2^m`, so removing that factor only improves the bound. -/
theorem initializationInitialCurveEnvelopeGoodEvent_physicalPositiveDerivativeVector_norm_le
    {n r N : ℕ} {nodeBound energyBound anchorBound : ℝ}
    {z : InitializationCoordinate n r → ℝ}
    (hN : 0 < N) (hτ : 0 ≤ energyBound) (hnodeBound : 0 ≤ nodeBound)
    (hz : z ∈ initializationInitialCurveEnvelopeGoodEvent
      n r N nodeBound energyBound anchorBound)
    (m : ℕ) (hm : 1 ≤ m) (hm10 : m ≤ 10)
    {x : ℝ} (hx : x ∈ Icc (-1 : ℝ) 1) :
    ‖WithLp.toLp 2 (fun i : Fin r => iteratedDerivWithin m
      (hiddenCoordinate (decodeInitialization z).1 (decodeInitialization z).2 i)
      (Icc (-1 : ℝ) 1) x)‖ ≤
      Real.sqrt (r : ℝ) * (nodeBound +
        (Real.sqrt energyBound * Real.sqrt ((n : ℝ) * (4 : ℝ) ^ 11)) * (1 / N)) := by
  let B := nodeBound +
    (Real.sqrt energyBound * Real.sqrt ((n : ℝ) * (4 : ℝ) ^ 11)) * (1 / N)
  have hB : 0 ≤ B := by dsimp [B]; positivity
  apply norm_initializationInitialPhysicalHiddenDerivativeVector_le_of_coordinate_bounds
    z m x hB
  intro i
  have ht : (x + 1) / 2 ∈ Icc (0 : ℝ) 1 := by
    rcases hx with ⟨hx0, hx1⟩
    constructor <;> nlinarith
  have hrescaled := initializationInitialCurveEnvelopeGoodEvent_positiveDerivative_abs_le_common
    hN hτ hz hm hm10 i ht
  have hchain := iteratedDerivWithin_sourceTaylorRescaled_hiddenCoordinate_eq_pow_mul_physical
    (decodeInitialization z).1 (decodeInitialization z).2 i m hx
  have hscaled : |(2 : ℝ) ^ m * iteratedDerivWithin m
      (hiddenCoordinate (decodeInitialization z).1 (decodeInitialization z).2 i)
      (Icc (-1 : ℝ) 1) x| ≤ B := by
    dsimp [B]
    rw [← hchain]
    exact hrescaled
  have hpow : 1 ≤ (2 : ℝ) ^ m := one_le_pow₀ (by norm_num)
  have habs : |(2 : ℝ) ^ m * iteratedDerivWithin m
      (hiddenCoordinate (decodeInitialization z).1 (decodeInitialization z).2 i)
      (Icc (-1 : ℝ) 1) x| = (2 : ℝ) ^ m *
        |iteratedDerivWithin m
          (hiddenCoordinate (decodeInitialization z).1 (decodeInitialization z).2 i)
          (Icc (-1 : ℝ) 1) x| := by
    rw [abs_mul, abs_of_nonneg (pow_nonneg (by norm_num) m)]
  rw [habs] at hscaled
  have hphysical : |iteratedDerivWithin m
      (hiddenCoordinate (decodeInitialization z).1 (decodeInitialization z).2 i)
      (Icc (-1 : ℝ) 1) x| ≤ B := by
    calc
      |iteratedDerivWithin m
          (hiddenCoordinate (decodeInitialization z).1 (decodeInitialization z).2 i)
          (Icc (-1 : ℝ) 1) x| ≤
          (2 : ℝ) ^ m * |iteratedDerivWithin m
            (hiddenCoordinate (decodeInitialization z).1 (decodeInitialization z).2 i)
            (Icc (-1 : ℝ) 1) x| := by
        nlinarith [mul_nonneg (by linarith : 0 ≤ (2 : ℝ) ^ m - 1)
          (abs_nonneg (iteratedDerivWithin m
            (hiddenCoordinate (decodeInitialization z).1 (decodeInitialization z).2 i)
            (Icc (-1 : ℝ) 1) x))]
      _ ≤ B := hscaled
  simpa [B] using hphysical

/-- The order-zero source envelope transfers to the physical source interval
without a chain-rule factor. -/
theorem initializationInitialCurveEnvelopeGoodEvent_physicalOrderZero_abs_le
    {n r N : ℕ} {nodeBound energyBound anchorBound : ℝ}
    {z : InitializationCoordinate n r → ℝ}
    (hN : 0 < N) (hτ : 0 ≤ energyBound)
    (hz : z ∈ initializationInitialCurveEnvelopeGoodEvent
      n r N nodeBound energyBound anchorBound)
    (hanchor : 0 ≤ anchorBound) (hnodeBound : 0 ≤ nodeBound) (i : Fin r)
    {x : ℝ} (hx : x ∈ Icc (-1 : ℝ) 1) :
    |iteratedDerivWithin 0
      (hiddenCoordinate (decodeInitialization z).1 (decodeInitialization z).2 i)
      (Icc (-1 : ℝ) 1) x| ≤
      anchorBound + nodeBound +
        (Real.sqrt energyBound * Real.sqrt ((n : ℝ) * (4 : ℝ) ^ 11)) * (1 / N) := by
  have ht : (x + 1) / 2 ∈ Icc (0 : ℝ) 1 := by
    rcases hx with ⟨hx0, hx1⟩
    constructor <;> nlinarith
  have hsource := initializationInitialCurveEnvelopeGoodEvent_orderZero_abs_le
    hN hτ hz hanchor hnodeBound i ht
  have hrescale : sourceTaylorRescaled
      (hiddenCoordinate (decodeInitialization z).1 (decodeInitialization z).2 i)
      ((x + 1) / 2) =
        hiddenCoordinate (decodeInitialization z).1 (decodeInitialization z).2 i x := by
    unfold sourceTaylorRescaled
    congr 1
    ring
  have hsource' : |sourceTaylorRescaled
      (hiddenCoordinate (decodeInitialization z).1 (decodeInitialization z).2 i)
      ((x + 1) / 2)| ≤ anchorBound + nodeBound +
        (Real.sqrt energyBound * Real.sqrt ((n : ℝ) * (4 : ℝ) ^ 11)) * (1 / N) := by
    simpa only [iteratedDerivWithin_zero] using hsource
  rw [hrescale] at hsource'
  simpa only [iteratedDerivWithin_zero] using hsource'

/-- The combined mesh and anchor event gives the manuscript's normalized
initial-curve envelope simultaneously for every derivative order through ten. -/
theorem initializationInitialCurveEnvelopeGoodEvent_normalizedPhysicalEnvelope_le
    {n r N : ℕ} {nodeBound energyBound anchorBound : ℝ}
    {z : InitializationCoordinate n r → ℝ}
    (hN : 0 < N) (hr : r ≠ 0) (hτ : 0 ≤ energyBound)
    (hanchor : 0 ≤ anchorBound) (hnodeBound : 0 ≤ nodeBound)
    (hz : z ∈ initializationInitialCurveEnvelopeGoodEvent
      n r N nodeBound energyBound anchorBound)
    {x : ℝ} (hx : x ∈ Icc (-1 : ℝ) 1) (m : ℕ) (hm10 : m ≤ 10) :
    ‖WithLp.toLp 2 (fun i : Fin r => iteratedDerivWithin m
      (hiddenCoordinate (decodeInitialization z).1 (decodeInitialization z).2 i)
      (Icc (-1 : ℝ) 1) x)‖ / Real.sqrt (r : ℝ) ≤
      anchorBound + nodeBound +
        (Real.sqrt energyBound * Real.sqrt ((n : ℝ) * (4 : ℝ) ^ 11)) * (1 / N) := by
  let B := anchorBound + nodeBound +
    (Real.sqrt energyBound * Real.sqrt ((n : ℝ) * (4 : ℝ) ^ 11)) * (1 / N)
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hrReal : 0 < (r : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hr
  have hroot : 0 < Real.sqrt (r : ℝ) := Real.sqrt_pos.2 hrReal
  have hnorm : ‖WithLp.toLp 2 (fun i : Fin r => iteratedDerivWithin m
      (hiddenCoordinate (decodeInitialization z).1 (decodeInitialization z).2 i)
      (Icc (-1 : ℝ) 1) x)‖ ≤ Real.sqrt (r : ℝ) * B := by
    by_cases hm0 : m = 0
    · subst m
      have hcoord := initializationInitialCurveEnvelopeGoodEvent_physicalOrderZero_abs_le
        hN hτ hz hanchor hnodeBound
      exact norm_initializationInitialPhysicalHiddenDerivativeVector_le_of_coordinate_bounds
        z 0 x hB (fun i => hcoord i hx)
    · have hmpos : 1 ≤ m := by omega
      have hpositive :=
        initializationInitialCurveEnvelopeGoodEvent_physicalPositiveDerivativeVector_norm_le
          hN hτ hnodeBound hz m hmpos hm10 hx
      dsimp [B]
      calc
        _ ≤ Real.sqrt (r : ℝ) *
            (nodeBound + (Real.sqrt energyBound *
              Real.sqrt ((n : ℝ) * (4 : ℝ) ^ 11)) * (1 / N)) := hpositive
      _ ≤ Real.sqrt (r : ℝ) *
            (anchorBound + nodeBound + (Real.sqrt energyBound *
              Real.sqrt ((n : ℝ) * (4 : ℝ) ^ 11)) * (1 / N)) := by
          apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg _)
          linarith [hanchor]
  apply (div_le_iff₀ hroot).2
  simpa [B, mul_comm, mul_left_comm, mul_assoc] using hnorm

/-- Polynomial failure is eventually smaller than the paper's inverse-log
probability budget. -/
theorem eventually_initializationInitialCurveEnvelope_polynomialFailure_le_logTolerance
    {D : ℝ} (hD : 0 < D) :
    ∀ᶠ n : ℕ in atTop,
      (n : ℝ) ^ (-(D + 8)) ≤ logarithmicTailTolerance n D := by
  filter_upwards [eventually_gt_atTop 1] with n hn
  have hnReal : 1 ≤ (n : ℝ) := by exact_mod_cast (Nat.one_le_of_lt hn)
  have hnPos : 0 < (n : ℝ) := by linarith
  have hlogPos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast hn)
  have hlogLe : Real.log (n : ℝ) ≤ (n : ℝ) := Real.log_le_self hnPos.le
  have hpowerD : (Real.log (n : ℝ)) ^ D ≤ (n : ℝ) ^ D :=
    Real.rpow_le_rpow hlogPos.le hlogLe hD.le
  have hpowerDPos : 0 < (Real.log (n : ℝ)) ^ D :=
    Real.rpow_pos_of_pos hlogPos D
  have hinv : 1 / (n : ℝ) ^ D ≤ 1 / (Real.log (n : ℝ)) ^ D :=
    one_div_le_one_div_of_le hpowerDPos hpowerD
  have hnegative : (n : ℝ) ^ (-D) ≤ (Real.log (n : ℝ)) ^ (-D) := by
    rw [Real.rpow_neg hnPos.le, Real.rpow_neg hlogPos.le]
    simpa only [one_div] using hinv
  have hwidth : (n : ℝ) ^ (-(D + 8)) ≤ (n : ℝ) ^ (-D) :=
    Real.rpow_le_rpow_of_exponent_le hnReal (by linarith)
  unfold logarithmicTailTolerance
  exact hwidth.trans hnegative

/-- Paper-facing initial envelope: the scheduled event has the polynomial
failure bound and controls every normalized hidden derivative through order
ten by `(log n)^(D/3 + 3/4)`. -/
theorem eventually_initializationInitialCurveEnvelopeGoodEvent_logPower
    {R D : ℝ} (hR : 0 < R) (hD : 0 < D) :
    ∀ᶠ n : ℕ in atTop,
      let r := logarithmicHiddenRank R n
      let δ := initializationInitialCurveEnvelopeFailureAllocation n D
      1 - logarithmicTailTolerance n D ≤
          (initializationProbabilitySpace n r :
            Measure (InitializationCoordinate n r → ℝ)).real
            (initializationInitialCurveEnvelopeGoodEvent n r (n ^ 2)
              (initializationUnitIntervalMeshEnergyNodeThreshold (n ^ 2) r
                initializationInitialCurveEnvelopeMeshOrders.card 11 δ)
              (initializationUnitIntervalMeshEnergyRowThreshold n r δ)
              (initializationHiddenZeroTaylorThreshold r δ)) ∧
        ∀ z ∈ initializationInitialCurveEnvelopeGoodEvent n r (n ^ 2)
            (initializationUnitIntervalMeshEnergyNodeThreshold (n ^ 2) r
              initializationInitialCurveEnvelopeMeshOrders.card 11 δ)
            (initializationUnitIntervalMeshEnergyRowThreshold n r δ)
            (initializationHiddenZeroTaylorThreshold r δ),
          ∀ x ∈ Icc (-1 : ℝ) 1, ∀ m : ℕ, m ≤ 10 →
            ‖WithLp.toLp 2 (fun i : Fin r => iteratedDerivWithin m
              (hiddenCoordinate (decodeInitialization z).1 (decodeInitialization z).2 i)
              (Icc (-1 : ℝ) 1) x)‖ / Real.sqrt (r : ℝ) ≤
              (Real.log (n : ℝ)) ^ (D / 3 + 3 / 4) := by
  have hprob :=
    eventually_initializationInitialCurveEnvelopeGoodEvent_measureReal_lower_polynomialSchedule
      hR hD
  have hfit := eventually_initializationInitialCurveEnvelope_calibratedBound_le_log_power
    hR hD
  have hrankOne : ∀ᶠ n : ℕ in atTop, 1 ≤ logarithmicHiddenRank R n :=
    (tendsto_logarithmicHiddenRank_atTop hR).eventually (eventually_ge_atTop 1)
  have hbudget :=
    eventually_initializationInitialCurveEnvelope_polynomialFailure_le_logTolerance hD
  filter_upwards [hprob, hfit, hrankOne, eventually_gt_atTop 1, hbudget]
    with n hprob hfit hrankOne hn hbudget
  let r := logarithmicHiddenRank R n
  let δ := initializationInitialCurveEnvelopeFailureAllocation n D
  let N := n ^ 2
  have hrank : 1 ≤ r := by simpa only [r] using hrankOne
  have hr : r ≠ 0 := by omega
  have hnReal : 1 ≤ (n : ℝ) := by exact_mod_cast (Nat.one_le_of_lt hn)
  have hN : 0 < N := by dsimp [N]; positivity
  have hδpos : 0 < δ := by
    dsimp [δ, initializationInitialCurveEnvelopeFailureAllocation]
    positivity
  have hδle : δ ≤ 1 / 2 := by
    have hpow : (n : ℝ) ^ (-(D + 8)) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos hnReal (by linarith)
    dsimp [δ, initializationInitialCurveEnvelopeFailureAllocation]
    nlinarith
  have hprod : 1 ≤ (r : ℝ) * (n : ℝ) := by
    exact one_le_mul_of_one_le_of_one_le (by exact_mod_cast hrank) hnReal
  have hrowArgOne :
      1 ≤ 4 * (r : ℝ) * (n : ℝ) / δ := by
    apply (le_div_iff₀ hδpos).2
    nlinarith [hδle, hprod]
  have henergyNonneg :
      0 ≤ initializationUnitIntervalMeshEnergyRowThreshold n r δ := by
    change 0 ≤ (2 / 3 : ℝ) * Real.log (4 * (r : ℝ) * (n : ℝ) / δ)
    exact mul_nonneg (by norm_num) (Real.log_nonneg hrowArgOne)
  have hanchorNonneg : 0 ≤ initializationHiddenZeroTaylorThreshold r δ :=
    Real.sqrt_nonneg _
  have hnodeNonneg :
      0 ≤ initializationUnitIntervalMeshEnergyNodeThreshold N r
        initializationInitialCurveEnvelopeMeshOrders.card 11 δ := Real.sqrt_nonneg _
  have hprob' :
      1 - logarithmicTailTolerance n D ≤
        (initializationProbabilitySpace n r :
          Measure (InitializationCoordinate n r → ℝ)).real
          (initializationInitialCurveEnvelopeGoodEvent n r N
            (initializationUnitIntervalMeshEnergyNodeThreshold N r
              initializationInitialCurveEnvelopeMeshOrders.card 11 δ)
            (initializationUnitIntervalMeshEnergyRowThreshold n r δ)
            (initializationHiddenZeroTaylorThreshold r δ)) := by
    have hprobPoly :
        1 - (n : ℝ) ^ (-(D + 8)) ≤
          (initializationProbabilitySpace n r :
            Measure (InitializationCoordinate n r → ℝ)).real
            (initializationInitialCurveEnvelopeGoodEvent n r N
              (initializationUnitIntervalMeshEnergyNodeThreshold N r
                initializationInitialCurveEnvelopeMeshOrders.card 11 δ)
              (initializationUnitIntervalMeshEnergyRowThreshold n r δ)
              (initializationHiddenZeroTaylorThreshold r δ)) := by
      simpa only [r, δ] using hprob
    have hbudget' : (n : ℝ) ^ (-(D + 8)) ≤ logarithmicTailTolerance n D := by
      simpa only [r, δ] using hbudget
    linarith
  constructor
  · simpa only [N] using hprob'
  · intro z hz x hx m hm
    have hfit' :
        initializationHiddenZeroTaylorThreshold r δ +
          initializationUnitIntervalMeshEnergyNodeThreshold N r
            initializationInitialCurveEnvelopeMeshOrders.card 11 δ +
          (Real.sqrt (initializationUnitIntervalMeshEnergyRowThreshold n r δ) *
            Real.sqrt ((n : ℝ) * (4 : ℝ) ^ 11)) * (1 / (n ^ 2 : ℝ)) ≤
          (Real.log (n : ℝ)) ^ (D / 3 + 3 / 4) := by
      simpa only [r, δ, N, Nat.cast_pow] using hfit
    have henv := initializationInitialCurveEnvelopeGoodEvent_normalizedPhysicalEnvelope_le
      hN hr henergyNonneg hanchorNonneg hnodeNonneg hz hx m hm
    have henv' :
        ‖WithLp.toLp 2 (fun i : Fin r => iteratedDerivWithin m
          (hiddenCoordinate (decodeInitialization z).1 (decodeInitialization z).2 i)
          (Icc (-1 : ℝ) 1) x)‖ / Real.sqrt (r : ℝ) ≤
          initializationHiddenZeroTaylorThreshold r δ +
            initializationUnitIntervalMeshEnergyNodeThreshold N r
              initializationInitialCurveEnvelopeMeshOrders.card 11 δ +
            (Real.sqrt (initializationUnitIntervalMeshEnergyRowThreshold n r δ) *
              Real.sqrt ((n : ℝ) * (4 : ℝ) ^ 11)) * (1 / (n ^ 2 : ℝ)) := by
      simpa only [N, Nat.cast_pow] using henv
    simpa only [r] using henv'.trans hfit'

end

end MMNNTrain
