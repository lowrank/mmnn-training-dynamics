import MMNNTrain.Initialization.EntryKick.Output.InitializationPostKickFiniteCurveNetBadEvent
import MMNNTrain.Initialization.Compression.Taylor.InitializationDeterministicAnalyticCurveGridBridge
import MMNNTrain.Initialization.EntryEvent.InitializationFullEntryFactorialProbabilityCalibration
import MMNNTrain.Scaffold.Probability.Conditioning.MeasureRealIntersectionTailLowerBound

/-!
# The initialized analytic-curve-net good event

This file instantiates the measurable finite curve-net bad event with the
explicit Taylor-coefficient grid and intersects its complement with full
entry.  The resulting probability lower bound keeps the exact grid entropy
and Hoeffding exponent visible.
-/

namespace MMNNTrain

open MeasureTheory Set

noncomputable section

/-- The deterministic family of Taylor polynomials indexed by the explicit
coefficient grid. -/
def postKickAnalyticTaylorCoefficientGrid
    (r d L : ℕ) (R step : ℝ) :
    analyticCoefficientGridIndex (r * (d + 1)) L → ℝ → Fin r → ℝ :=
  fun u x i ↦ analyticTaylorCoefficientGridCurve r d L R step u x i

/-- Full entry together with success of every test in the deterministic
Taylor-curve/source grid. -/
def initializationPostKickAnalyticCurveNetGoodEvent
    (n r d L N : ℕ) (B A W H R step epsilon : ℝ) :
    Set (InitializationCoordinate n r → ℝ) :=
  fullEntryEvent n r B A W H ∩
    (initializationPostKickFiniteCurveNetEndpointGridBadEvent
      (n := n) (N := N)
      (postKickAnalyticTaylorCoefficientGrid r d L R step) epsilon)ᶜ

/-- Membership exposes both the entry bounds and the finite-net deviation
certificate without any independence assumption. -/
theorem mem_initializationPostKickAnalyticCurveNetGoodEvent
    {n r d L N : ℕ} {B A W H R step epsilon : ℝ}
    {z : InitializationCoordinate n r → ℝ}
    (hz : z ∈ initializationPostKickAnalyticCurveNetGoodEvent
      n r d L N B A W H R step epsilon) :
    z ∈ fullEntryEvent n r B A W H ∧
      z ∉ initializationPostKickFiniteCurveNetEndpointGridBadEvent
        (n := n) (N := N)
        (postKickAnalyticTaylorCoefficientGrid r d L R step) epsilon := by
  exact hz

/-- The exact finite-net tail budget, with the coefficient-grid cardinality
written as `(L + 1)^(r(d+1))`. -/
def postKickAnalyticCurveNetFailureBudget
    (n r d L N : ℕ) (epsilon : ℝ) : ℝ :=
  (((L + 1) ^ (r * (d + 1)) : ℕ) : ℝ) *
    (((N + 1) ^ 2 : ℕ) : ℝ) *
    (2 * Real.exp (-(epsilon ^ 2 * (n : ℝ) / 2)))

/-- Full entry and all deterministic analytic-net tests hold simultaneously
with the sum of their explicit failure budgets. -/
theorem measureReal_initializationPostKickAnalyticCurveNetGoodEvent_lower
    {n r d L N : ℕ} (hn : n ≠ 0) (hr : r ≠ 0) (hN : 0 < N)
    {B A W H R step epsilon : ℝ}
    (hB : 0 ≤ B) (hA : 0 ≤ A) (hW : 0 ≤ W) (hH : 0 ≤ H)
    (hepsilon : 0 ≤ epsilon) :
    1 - (fullEntryGaussianFailureBudget n r B A W H +
      postKickAnalyticCurveNetFailureBudget n r d L N epsilon) ≤
      (initializationProbabilitySpace n r :
        Measure (InitializationCoordinate n r → ℝ)).real
        (initializationPostKickAnalyticCurveNetGoodEvent
          n r d L N B A W H R step epsilon) := by
  let μ : Measure (InitializationCoordinate n r → ℝ) :=
    initializationProbabilitySpace n r
  let net := postKickAnalyticTaylorCoefficientGrid r d L R step
  let bad := initializationPostKickFiniteCurveNetEndpointGridBadEvent
    (n := n) (N := N) net epsilon
  have hentry : 1 - fullEntryGaussianFailureBudget n r B A W H ≤
      μ.real (fullEntryEvent n r B A W H) := by
    simpa only [μ] using
      initialization_fullEntry_measure_lower_bound_calibrated
        n r hB hA hW hH
  have htail : μ.real bad ≤
      postKickAnalyticCurveNetFailureBudget n r d L N epsilon := by
    have h :=
      measureReal_initializationPostKickFiniteCurveNetEndpointGridBadEvent_le_explicit
        hn hr hN net hepsilon
    simpa only [μ, bad, net, postKickAnalyticCurveNetFailureBudget,
      card_analyticCoefficientGridIndex, Nat.cast_pow, Nat.cast_add,
      Nat.cast_one] using h
  have hinter := measureReal_inter_compl_lower_of_measure_le μ
    (fullEntryEvent n r B A W H) bad hentry htail
  calc
    1 - (fullEntryGaussianFailureBudget n r B A W H +
        postKickAnalyticCurveNetFailureBudget n r d L N epsilon) =
        (1 - fullEntryGaussianFailureBudget n r B A W H) -
          postKickAnalyticCurveNetFailureBudget n r d L N epsilon := by ring
    _ ≤ μ.real (fullEntryEvent n r B A W H ∩ badᶜ) := hinter
    _ = _ := by rfl

end

end MMNNTrain
