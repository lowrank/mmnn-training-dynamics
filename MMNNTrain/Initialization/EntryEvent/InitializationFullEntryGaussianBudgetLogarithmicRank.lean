import MMNNTrain.Initialization.EntryEvent.InitializationFullEntryGaussianBudgetCalibration
import MMNNTrain.Initialization.EntryEvent.InitializationFullEntryTailRate
import MMNNTrain.Initialization.EntryKick.Fields.InitializationPostKickAnalyticCurveNetFailureCalibration
import MMNNTrain.Dynamics.Schedules.LogarithmicHiddenRank

/-!
# Full-entry Gaussian budget at logarithmic rank

The shared Gaussian quantiles can be chosen with the manuscript inverse-log
failure budget at the actual rank `ceil ((log n)^R)`.  This is the full-entry
piece of the final probability ledger; no Gaussian tail is reproved here.
-/

namespace MMNNTrain

open Filter

noncomputable section

/-- At logarithmic hidden rank, the shared trainable/outer quantiles charge at
most the requested inverse-logarithmic budget. -/
theorem eventually_fullEntryGaussianFailureBudget_sharedQuantile_logarithmicRank_le
    {R D : ℝ} (hR : 0 < R) (hD : 0 < D) :
    ∀ᶠ n : ℕ in atTop,
      let r := logarithmicHiddenRank R n
      let δ := logarithmicTailTolerance n D
      fullEntryGaussianFailureBudget n r
          (fullEntryGaussianTrainableThreshold n r δ)
          (fullEntryGaussianTrainableThreshold n r δ)
          (fullEntryGaussianOuterThreshold n r δ)
          (fullEntryGaussianTrainableThreshold n r δ) ≤ δ := by
  have hrank : ∀ᶠ n : ℕ in atTop, 1 ≤ logarithmicHiddenRank R n :=
    (tendsto_logarithmicHiddenRank_atTop hR).eventually (eventually_ge_atTop 1)
  have hδsmall : ∀ᶠ n : ℕ in atTop, logarithmicTailTolerance n D < 1 :=
    eventually_logarithmicTailTolerance_lt hD zero_lt_one
  filter_upwards [eventually_gt_atTop 1, hrank, hδsmall] with n hn hrank hδsmall
  let r := logarithmicHiddenRank R n
  let δ := logarithmicTailTolerance n D
  have hn0 : n ≠ 0 := Nat.ne_of_gt (Nat.zero_lt_of_lt hn)
  have hr0 : r ≠ 0 := by
    dsimp only [r]
    omega
  have hδ : 0 < δ := by
    dsimp only [δ]
    exact logarithmicTailTolerance_pos hn D
  have hcount : 1 ≤ (fullEntryGaussianCoordinateCount n r : ℝ) := by
    rw [Nat.one_le_cast]
    unfold fullEntryGaussianCoordinateCount
    omega
  have hbudget : δ ≤ 2 * (fullEntryGaussianCoordinateCount n r : ℝ) := by
    exact hδsmall.le.trans (le_trans hcount (by linarith))
  exact fullEntryGaussianFailureBudget_le_sharedQuantile n r hn0 hr0 hδ hbudget

/-- The full-entry and analytic-net charges together cost at most twice the
requested inverse-log budget at the manuscript degree, grid, and rank
schedules. -/
theorem eventually_fullEntry_add_analyticCurveNetFailureBudget_logarithmicRank_le
    (K M N₀ Dnet : ℕ) {R D : ℝ} (hR : 0 < R) (hD : 0 < D) :
    ∀ᶠ n : ℕ in atTop,
      let r := logarithmicHiddenRank R n
      let δ := logarithmicTailTolerance n D
      fullEntryGaussianFailureBudget n r
          (fullEntryGaussianTrainableThreshold n r δ)
          (fullEntryGaussianTrainableThreshold n r δ)
          (fullEntryGaussianOuterThreshold n r δ)
          (fullEntryGaussianTrainableThreshold n r δ) +
        postKickAnalyticCurveNetFailureBudget n r
          (analyticCurveNetTaylorDegree (K + M + N₀ + Dnet + 2) n)
          (analyticCurveNetPolynomialGridParameter (K + M + 2) n)
          (n - 1) 1 ≤
        2 * δ := by
  have hfull :=
    eventually_fullEntryGaussianFailureBudget_sharedQuantile_logarithmicRank_le hR hD
  have hnet :=
    eventually_postKickAnalyticCurveNetFailureBudget_manuscriptSchedule_logarithmicHiddenRank_le
      K M N₀ Dnet hR.le
  have hexp := eventually_natCast_pow_mul_exp_neg_mul_lt_logarithmicTailTolerance
    1 (1 / 4) D 0 (by norm_num) (by norm_num) hD.le
  filter_upwards [hfull, hnet, hexp] with n hfull hnet hexp
  dsimp only at hfull hnet ⊢
  have hexp' : Real.exp (-(n : ℝ) / 4) < logarithmicTailTolerance n D := by
    calc
      Real.exp (-(n : ℝ) / 4) = Real.exp (-(1 / 4 : ℝ) * (n : ℝ)) := by
        congr 1
        ring
      _ < logarithmicTailTolerance n D := by
        simpa only [one_mul, pow_zero, mul_one] using hexp
  linarith

end

end MMNNTrain
