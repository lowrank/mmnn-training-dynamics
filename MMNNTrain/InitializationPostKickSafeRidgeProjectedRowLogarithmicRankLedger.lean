import MMNNTrain.InitializationPostKickSafeRidgeProjectedRowProbability
import MMNNTrain.InitializationFullEntryGaussianBudgetLogarithmicRank
import MMNNTrain.InitializationKernelAdaptedChordGridCosineRate

/-!
# Closing the new joint-event probability ledger at logarithmic rank

The analytic-curve-net Hoeffding calibration is already proved eventually at
the manuscript logarithmic hidden-rank schedule.  Combining that result with
the shared Gaussian quantiles and the negligible `1/n` projected-row charge
removes the rankwise calibration premise from the joint-event probability.
-/

namespace MMNNTrain

open Filter MeasureTheory

noncomputable section

/-- At any positive logarithmic rank exponent, the actual joint ridge/row
event has inverse-logarithmic failure at most three times the shared budget.
The remaining PL hypotheses (ridge defect and residual alignment) are not
part of this probability claim. -/
theorem eventually_measureReal_initializationPostKickSafeRidgeProjectedRowGoodEvent_lower
    (K M N₀ Dnet : ℕ) {R D : ℝ} (hR : 0 < R) (hD : 0 < D)
    (curveRadius meshStep : ℕ → ℝ) :
    ∀ᶠ n : ℕ in atTop,
      let r := logarithmicHiddenRank R n
      let δ := logarithmicTailTolerance n D
      1 - 3 * δ ≤
        (initializationProbabilitySpace n r :
          Measure (InitializationCoordinate n r → ℝ)).real
          (initializationPostKickSafeRidgeProjectedRowGoodEvent n r
            (analyticCurveNetTaylorDegree (K + M + N₀ + Dnet + 2) n)
            (analyticCurveNetPolynomialGridParameter (K + M + 2) n)
            (n - 1)
            (fullEntryGaussianTrainableThreshold n r δ)
            (fullEntryGaussianTrainableThreshold n r δ)
            (fullEntryGaussianOuterThreshold n r δ)
            (fullEntryGaussianTrainableThreshold n r δ)
            (curveRadius n) (meshStep n) 1) := by
  have hbudget :=
    eventually_fullEntry_add_analyticCurveNetFailureBudget_logarithmicRank_le
      K M N₀ Dnet hR hD
  have hinv := eventually_const_div_width_lt_logarithmicTailTolerance 1 D
  have hrank : ∀ᶠ n : ℕ in atTop, 1 ≤ logarithmicHiddenRank R n :=
    (tendsto_logarithmicHiddenRank_atTop hR).eventually (eventually_ge_atTop 1)
  filter_upwards [hbudget, hinv, hrank, eventually_ge_atTop 2] with
    n hbudget hinv hrank hn
  let r := logarithmicHiddenRank R n
  let δ := logarithmicTailTolerance n D
  have hn0 : n ≠ 0 := by omega
  have hr0 : 0 < r := by dsimp only [r]; omega
  have hthresholdB : 0 ≤ fullEntryGaussianTrainableThreshold n r δ :=
    Real.sqrt_nonneg _
  have hthresholdW : 0 ≤ fullEntryGaussianOuterThreshold n r δ :=
    Real.sqrt_nonneg _
  have hprob := measureReal_initializationPostKickSafeRidgeProjectedRowGoodEvent_lower
    hn0 hr0 (by omega : 0 < n - 1)
    hthresholdB hthresholdB hthresholdW hthresholdB
    (by norm_num : (0 : ℝ) ≤ 1)
    (d := analyticCurveNetTaylorDegree (K + M + N₀ + Dnet + 2) n)
    (L := analyticCurveNetPolynomialGridParameter (K + M + 2) n)
    (R := curveRadius n) (step := meshStep n)
  dsimp only [r, δ] at hprob hbudget ⊢
  have hinv' : (n : ℝ)⁻¹ < logarithmicTailTolerance n D := by
    simpa only [one_div] using hinv
  linarith

#print axioms eventually_measureReal_initializationPostKickSafeRidgeProjectedRowGoodEvent_lower

end

end MMNNTrain
