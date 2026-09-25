import MMNNTrain.InitializationFullEntryGaussianTrainableUniformBound
import MMNNTrain.InitializationPostKickMixedNetDiagonalSchedule

/-!
# Fine analytic net with the strict projected-amplitude cap

The strict-high amplitude is bounded by `√n B + 1`, not by the scalar
coordinate cap `B`. The existing fine-net pass-off theorem accepts any
amplitude cap at most the width, so first calibrate this actual cap.
-/

namespace MMNNTrain

open Filter Topology MeasureTheory

noncomputable section

/-- The actual strict projected-amplitude cap is eventually within the
width bound required by the fine mixed-net pass-off theorem. -/
theorem eventually_postKickProjectedAmplitudeCap_le_width
    {R D : ℝ} (hD : 0 ≤ D) :
    ∀ᶠ n : ℕ in atTop,
      let r := logarithmicHiddenRank R n
      let B := fullEntryGaussianTrainableThreshold n r (logarithmicTailTolerance n D)
      Real.sqrt (n : ℝ) * B + 1 ≤ (n : ℝ) := by
  have hB := eventually_fullEntryGaussianTrainableThreshold_logarithmicRank_le_two
    (R := R) hD
  filter_upwards [hB, eventually_ge_atTop 16] with n hB hn
  dsimp only
  have hnReal : (16 : ℝ) ≤ n := by exact_mod_cast hn
  have hsqrt : 4 ≤ Real.sqrt (n : ℝ) := by
    nlinarith [Real.sq_sqrt (Nat.cast_nonneg n), Real.sqrt_nonneg (n : ℝ)]
  have hB0 : 0 ≤ fullEntryGaussianTrainableThreshold n
      (logarithmicHiddenRank R n) (logarithmicTailTolerance n D) := Real.sqrt_nonneg _
  have hmul : Real.sqrt (n : ℝ) *
      fullEntryGaussianTrainableThreshold n
        (logarithmicHiddenRank R n) (logarithmicTailTolerance n D) ≤
      2 * Real.sqrt (n : ℝ) := by
    simpa only [mul_comm] using
      mul_le_mul_of_nonneg_left hB (Real.sqrt_nonneg (n : ℝ))
  have hquad : 4 * Real.sqrt (n : ℝ) ≤ (n : ℝ) := by
    nlinarith [Real.sq_sqrt (Nat.cast_nonneg n),
      mul_nonneg (sub_nonneg.mpr hsqrt) (Real.sqrt_nonneg (n : ℝ))]
  linarith

/-- The fine net retains its `1/128` operator accuracy when the amplitude
cap is the actual strict-projection cap rather than the scalar entry cap. -/
theorem eventually_postKickProjectedAmplitudeFineNetOperatorError_le_one_div_128
    (target : RealTrigPolynomial) (Dnet : ℕ) {R Dtail : ℝ}
    (hDtail : 0 ≤ Dtail) (expansion : ℕ → ℝ)
    (hexpansion : ∀ᶠ n : ℕ in atTop, |expansion n| ≤ (n : ℝ)) :
    ∀ᶠ n : ℕ in atTop,
      let r := logarithmicHiddenRank R n
      let δ := logarithmicTailTolerance n Dtail
      let B := fullEntryGaussianTrainableThreshold n r δ
      let W := fullEntryGaussianOuterThreshold n r δ
      let Aproj := Real.sqrt (n : ℝ) * B + 1
      let d := analyticCurveNetTaylorDegree (41 + Dnet) n
      let L := analyticCurveNetPolynomialGridParameter 40 n
      let step := postKickMixedAnalyticCurveCanonicalStep
        target n r L B Aproj W B (expansion n)
      initializationPostKickAnalyticCurveNetOperatorError
        n r d L (n ^ 25 - 1) B Aproj W B step
          (postKickMixedRenewalHoeffdingAccuracy n) target (expansion n) ≤ 1 / 128 := by
  have hquant := eventually_sharedGaussianQuantiles_le_width (R := R) hDtail
  have hAproj := eventually_postKickProjectedAmplitudeCap_le_width (R := R) hDtail
  have hrank := eventually_logarithmicHiddenRank_cast_le_two_mul (R := R)
  have hready := eventually_analyticCurveNetCalibrationReady (41 + Dnet) 1 (by omega)
  have htwo := eventually_analyticCurveNetTaylorDegree_two_pow_le
    (41 + Dnet) (by omega)
  have hwidth := eventually_twenty_div_width_le_renewalAccuracy
  have htarget : ∀ᶠ n : ℕ in atTop, target.coefficientSum ≤ (n : ℝ) :=
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop target.coefficientSum)
  have hexptwo : ∀ᶠ n : ℕ in atTop, Real.exp 2 ≤ (n : ℝ) :=
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (Real.exp 2))
  have haccuracy : ∀ᶠ n : ℕ in atTop,
      2 * postKickMixedRenewalHoeffdingAccuracy n ≤ 1 / 128 := by
    have htend : Tendsto postKickMixedRenewalHoeffdingAccuracy atTop (𝓝 0) := by
      change Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (-(2 : ℝ) / 5)) atTop (𝓝 0)
      simpa only [Function.comp_def, neg_div] using
        (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 2 / 5)).comp
          tendsto_natCast_atTop_atTop
    filter_upwards [htend.eventually (Iio_mem_nhds
      (by norm_num : (0 : ℝ) < 1 / 256))] with n hn
    linarith
  filter_upwards [eventually_ge_atTop 5, hquant, hAproj, hrank, hready, htwo,
    hwidth, htarget, hexptwo, hexpansion, haccuracy] with n hn hquant hAproj
      hrank hready htwo hwidth htarget hexptwo hexpansion haccuracy
  dsimp only at hquant hAproj ⊢
  let r := logarithmicHiddenRank R n
  let δ := logarithmicTailTolerance n Dtail
  let B := fullEntryGaussianTrainableThreshold n r δ
  let W := fullEntryGaussianOuterThreshold n r δ
  let Aproj := Real.sqrt (n : ℝ) * B + 1
  let d := analyticCurveNetTaylorDegree (41 + Dnet) n
  let L := analyticCurveNetPolynomialGridParameter 40 n
  let step := postKickMixedAnalyticCurveCanonicalStep
    target n r L B Aproj W B (expansion n)
  let epsilon := postKickMixedRenewalHoeffdingAccuracy n
  have hB0 : 0 ≤ B := Real.sqrt_nonneg _
  have hW0 : 0 ≤ W := Real.sqrt_nonneg _
  have hA0 : 0 ≤ Aproj := by dsimp [Aproj]; positivity
  have hlarge : 280 ≤ (n : ℝ) ^ 4 := by
    have hp : 5 ^ 4 ≤ n ^ 4 := Nat.pow_le_pow_left hn 4
    exact_mod_cast (show 280 ≤ n ^ 4 by omega)
  have hpass := postKickMixedAnalyticCurvePassoff_le_renewalAccuracy
    target Dnet (show 2 ≤ n by omega) hB0 hA0 hW0 hB0 hrank
      hquant.1 hAproj hquant.2 hquant.1 hexpansion htarget hready htwo
        hexptwo hlarge hwidth
  have hL : 0 < L := analyticCurveNetPolynomialGridParameter_pos
    (by norm_num) (by omega : 2 ≤ n)
  have hstep : 0 ≤ step := (postKickMixedAnalyticCurveCanonicalStep_pos
    target hB0 hA0 hW0 hB0 hL).le
  have hsingle := initializationPostKickAnalyticCurveNetOperatorError_le_mixedPassoff
    target (n := n) (r := r) (d := d) (L := L) (N := n ^ 25 - 1)
      (B := B) (A := Aproj) (W := W) (H := B) (step := step)
      (epsilon := epsilon) (expansion := expansion n)
      hB0 hA0 hW0 hB0 hstep
  have htwice : initializationPostKickAnalyticCurveNetOperatorError
      n r d L (n ^ 25 - 1) B Aproj W B step epsilon target (expansion n) ≤
      2 * epsilon := by
    dsimp only [r, d, L, B, W, Aproj, step, epsilon] at hpass ⊢
    linarith
  exact htwice.trans haccuracy

/-- The projected-cap analytic grid has both the fine operator accuracy and
the same inverse-power Gaussian net failure charge as the ordinary grid. -/
theorem eventually_postKickProjectedAmplitudeFineNet_failure_and_operatorError
    (target : RealTrigPolynomial) (Dnet : ℕ) {R Dtail : ℝ}
    (hR : 0 < R) (hDtail : 0 ≤ Dtail) (expansion : ℕ → ℝ)
    (hexpansion : ∀ᶠ n : ℕ in atTop, |expansion n| ≤ (n : ℝ)) :
    ∀ᶠ n : ℕ in atTop,
      let r := logarithmicHiddenRank R n
      let δ := logarithmicTailTolerance n Dtail
      let B := fullEntryGaussianTrainableThreshold n r δ
      let W := fullEntryGaussianOuterThreshold n r δ
      let Aproj := Real.sqrt (n : ℝ) * B + 1
      let d := analyticCurveNetTaylorDegree (41 + Dnet) n
      let L := analyticCurveNetPolynomialGridParameter 40 n
      let N := n ^ 25 - 1
      let radius := initializationPostFirstKickAnalyticTaylorCoefficientRadius
        n r B Aproj W B target (expansion n)
      let step := postKickMixedAnalyticCurveCanonicalStep
        target n r L B Aproj W B (expansion n)
      (initializationProbabilitySpace n r :
        Measure (InitializationCoordinate n r → ℝ)).real
          (initializationPostKickFiniteCurveNetEndpointGridBadEvent
            (n := n) (N := N)
            (postKickAnalyticTaylorCoefficientGrid r d L radius step)
            (postKickMixedRenewalHoeffdingAccuracy n)) ≤
        Real.exp (-((n : ℝ) ^ ((1 : ℝ) / 5) / 4)) ∧
      initializationPostKickAnalyticCurveNetOperatorError
        n r d L N B Aproj W B step
          (postKickMixedRenewalHoeffdingAccuracy n) target (expansion n) ≤ 1 / 128 := by
  let radius : ℕ → ℝ := fun n ↦
    let r := logarithmicHiddenRank R n
    let δ := logarithmicTailTolerance n Dtail
    let B := fullEntryGaussianTrainableThreshold n r δ
    let W := fullEntryGaussianOuterThreshold n r δ
    let Aproj := Real.sqrt (n : ℝ) * B + 1
    initializationPostFirstKickAnalyticTaylorCoefficientRadius
      n r B Aproj W B target (expansion n)
  let step : ℕ → ℝ := fun n ↦
    let r := logarithmicHiddenRank R n
    let δ := logarithmicTailTolerance n Dtail
    let B := fullEntryGaussianTrainableThreshold n r δ
    let W := fullEntryGaussianOuterThreshold n r δ
    let Aproj := Real.sqrt (n : ℝ) * B + 1
    let L := analyticCurveNetPolynomialGridParameter 40 n
    postKickMixedAnalyticCurveCanonicalStep
      target n r L B Aproj W B (expansion n)
  have hnet := eventually_measureReal_initializationPostKickFiniteCurveNetEndpointGridBadEvent_le_renewalSchedule
    38 0 1 Dnet hR radius step
  have herror := eventually_postKickProjectedAmplitudeFineNetOperatorError_le_one_div_128
    target Dnet (R := R) hDtail expansion hexpansion
  filter_upwards [hnet, herror] with n hnet herror
  dsimp only at hnet herror ⊢
  constructor
  · rw [show 38 + 0 + 1 + Dnet + 2 = 41 + Dnet by omega,
      show 38 + 0 + 2 = 40 by omega] at hnet
    simpa only [radius, step, Nat.add_zero, Nat.reduceAdd] using hnet
  · exact herror

#print axioms eventually_postKickProjectedAmplitudeCap_le_width
#print axioms eventually_postKickProjectedAmplitudeFineNetOperatorError_le_one_div_128
#print axioms eventually_postKickProjectedAmplitudeFineNet_failure_and_operatorError

end

end MMNNTrain
