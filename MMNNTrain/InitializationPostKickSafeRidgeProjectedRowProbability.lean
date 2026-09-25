import MMNNTrain.InitializationPostKickSafeRidgeSharpStoppedBallPL
import MMNNTrain.InitializationOuterWeightSelfBoundEventMeasurable
import MMNNTrain.InitializationPostKickAnalyticCurveNetFailureCalibration
import MMNNTrain.InitializationFullEntryFactorialCauchyHiddenGoodEventFailure
import MMNNTrain.MeasureRealIntersectionTailLowerBound

/-!
# Analytic-net ridge and self-bounded projected rows on one sample

This event records both inputs to the sharp stopped-ball PL handoff.  Its
probability is bounded by one union charge, without an independence claim.
-/

namespace MMNNTrain

open MeasureTheory Set

noncomputable section

/-- The analytic-net good event intersected with the self-bounded projected-row
event, at projected-row failure budget `1/n`. -/
def initializationPostKickSafeRidgeProjectedRowGoodEvent
    (n r d L N : ℕ) (B A W H R step epsilon : ℝ) :
    Set (InitializationCoordinate n r → ℝ) :=
  initializationPostKickAnalyticCurveNetGoodEvent
      n r d L N B A W H R step epsilon ∩
    (initializationOuterWeightUniformProjectedEnergySelfBoundBadEvent
      n r (initializationOuterWeightProjectedEnergyNetThreshold n r (n : ℝ)⁻¹))ᶜ

theorem measurableSet_initializationPostKickSafeRidgeProjectedRowGoodEvent
    (n r d L N : ℕ) (B A W H R step epsilon : ℝ) :
    MeasurableSet (initializationPostKickSafeRidgeProjectedRowGoodEvent
      n r d L N B A W H R step epsilon) := by
  exact ((measurableSet_fullEntryEvent n r B A W H).inter
    (measurableSet_initializationPostKickFiniteCurveNetEndpointGridBadEvent
      (postKickAnalyticTaylorCoefficientGrid r d L R step) epsilon).compl).inter
    (measurableSet_initializationOuterWeightUniformProjectedEnergySelfBoundBadEvent
      n r (initializationOuterWeightProjectedEnergyNetThreshold n r (n : ℝ)⁻¹)).compl

/-- The intersection retains the explicit analytic-net failure budget and
adds only `1/n` for projected rows.  No calibration of the analytic-net
failure budget is asserted here. -/
theorem measureReal_initializationPostKickSafeRidgeProjectedRowGoodEvent_lower
    {n r d L N : ℕ} (hn : n ≠ 0) (hr : 0 < r) (hN : 0 < N)
    {B A W H R step epsilon : ℝ}
    (hB : 0 ≤ B) (hA : 0 ≤ A) (hW : 0 ≤ W) (hH : 0 ≤ H)
    (hepsilon : 0 ≤ epsilon) :
    1 - (fullEntryGaussianFailureBudget n r B A W H +
      postKickAnalyticCurveNetFailureBudget n r d L N epsilon + (n : ℝ)⁻¹) ≤
      (initializationProbabilitySpace n r :
        Measure (InitializationCoordinate n r → ℝ)).real
        (initializationPostKickSafeRidgeProjectedRowGoodEvent
          n r d L N B A W H R step epsilon) := by
  let μ : Measure (InitializationCoordinate n r → ℝ) :=
    initializationProbabilitySpace n r
  let good := initializationPostKickAnalyticCurveNetGoodEvent
    n r d L N B A W H R step epsilon
  let bad := initializationOuterWeightUniformProjectedEnergySelfBoundBadEvent
    n r (initializationOuterWeightProjectedEnergyNetThreshold n r (n : ℝ)⁻¹)
  have hnReal : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
  have hgood : 1 - (fullEntryGaussianFailureBudget n r B A W H +
      postKickAnalyticCurveNetFailureBudget n r d L N epsilon) ≤ μ.real good := by
    exact measureReal_initializationPostKickAnalyticCurveNetGoodEvent_lower
      hn hr.ne' hN hB hA hW hH hepsilon
  have hbad : μ.real bad ≤ (n : ℝ)⁻¹ := by
    exact initializationOuterWeightUniformProjectedEnergySelfBound_badEvent_measureReal_le
      n r hr (inv_pos.mpr hnReal)
  have hinter := measureReal_inter_compl_lower_of_measure_le μ good bad hgood hbad
  simpa only [initializationPostKickSafeRidgeProjectedRowGoodEvent, μ, good, bad,
    sub_sub] using hinter

/-- Under the manuscript's explicit analytic-net Hoeffding calibration,
the same intersection has only the full-entry, exponential-net, and `1/n`
failure charges.  The calibration hypothesis is not discharged here. -/
theorem measureReal_initializationPostKickSafeRidgeProjectedRowGoodEvent_manuscriptSchedule_lower_atRank
    (K M N₀ D r n : ℕ) (hn : 2 ≤ n) (hr : 0 < r)
    (hell : 0 < Real.log (Real.log n))
    (hready : AnalyticCurveNetHoeffdingCalibrationReadyAtRank K M N₀ D r n)
    {B A W H R step : ℝ}
    (hB : 0 ≤ B) (hA : 0 ≤ A) (hW : 0 ≤ W) (hH : 0 ≤ H) :
    1 - (fullEntryGaussianFailureBudget n r B A W H +
      Real.exp (-(n : ℝ) / 4) + (n : ℝ)⁻¹) ≤
      (initializationProbabilitySpace n r :
        Measure (InitializationCoordinate n r → ℝ)).real
        (initializationPostKickSafeRidgeProjectedRowGoodEvent n r
          (analyticCurveNetTaylorDegree (K + M + N₀ + D + 2) n)
          (analyticCurveNetPolynomialGridParameter (K + M + 2) n)
          (n - 1) B A W H R step 1) := by
  let μ : Measure (InitializationCoordinate n r → ℝ) :=
    initializationProbabilitySpace n r
  let good := initializationPostKickAnalyticCurveNetGoodEvent n r
    (analyticCurveNetTaylorDegree (K + M + N₀ + D + 2) n)
    (analyticCurveNetPolynomialGridParameter (K + M + 2) n)
    (n - 1) B A W H R step 1
  let bad := initializationOuterWeightUniformProjectedEnergySelfBoundBadEvent
    n r (initializationOuterWeightProjectedEnergyNetThreshold n r (n : ℝ)⁻¹)
  have hnReal : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hgood : 1 - (fullEntryGaussianFailureBudget n r B A W H +
      Real.exp (-(n : ℝ) / 4)) ≤ μ.real good := by
    exact measureReal_initializationPostKickAnalyticCurveNetGoodEvent_manuscriptSchedule_lower_atRank
      K M N₀ D r n hn hr.ne' hell hready hB hA hW hH
  have hbad : μ.real bad ≤ (n : ℝ)⁻¹ := by
    exact initializationOuterWeightUniformProjectedEnergySelfBound_badEvent_measureReal_le
      n r hr (inv_pos.mpr hnReal)
  have hinter := measureReal_inter_compl_lower_of_measure_le μ good bad hgood hbad
  simpa only [initializationPostKickSafeRidgeProjectedRowGoodEvent, μ, good, bad,
    sub_sub] using hinter

/-- The two concrete events are directly available from intersection
membership; no probabilistic independence is needed. -/
theorem mem_initializationPostKickSafeRidgeProjectedRowGoodEvent
    {n r d L N : ℕ} {B A W H R step epsilon : ℝ}
    {z : InitializationCoordinate n r → ℝ}
    (hz : z ∈ initializationPostKickSafeRidgeProjectedRowGoodEvent
      n r d L N B A W H R step epsilon) :
    z ∈ initializationPostKickAnalyticCurveNetGoodEvent
      n r d L N B A W H R step epsilon ∧
      z ∉ initializationOuterWeightUniformProjectedEnergySelfBoundBadEvent
        n r (initializationOuterWeightProjectedEnergyNetThreshold n r (n : ℝ)⁻¹) :=
  hz

#print axioms measurableSet_initializationPostKickSafeRidgeProjectedRowGoodEvent
#print axioms measureReal_initializationPostKickSafeRidgeProjectedRowGoodEvent_lower
#print axioms measureReal_initializationPostKickSafeRidgeProjectedRowGoodEvent_manuscriptSchedule_lower_atRank

end

end MMNNTrain
