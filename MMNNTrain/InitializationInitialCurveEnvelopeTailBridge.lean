import MMNNTrain.InitializationUniformFixedBlockUnitIntervalMeshEnergyGoodEvent
import MMNNTrain.InitializationUnitIntervalMeshEnergyGoodEventCalibration
import MMNNTrain.InitializationHiddenZeroTaylorThresholdCalibration
import MMNNTrain.InitializationPostKickFiniteDerivativeShellPhysical
import MMNNTrain.LogarithmicHiddenRank
import MMNNTrain.LogarithmicHiddenRankTailRate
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

end

end MMNNTrain
