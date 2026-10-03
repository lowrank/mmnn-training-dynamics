import MMNNTrain.Initialization.Fields.Score.InitializationInitialHiddenDiskStrictLocalizedSharpTail
import MMNNTrain.Initialization.EntryEvent.InitializationFullEntryGaussianBudgetLogarithmicRank
import MMNNTrain.Initialization.EntryKick.Fields.InitializationPostKickMixedAnalyticCurveNetSchedule
import MMNNTrain.Dynamics.Schedules.LogarithmicHiddenRankTailRate

/-!
The strict localized covariance event's scheduled joint probability ledger.
All non-score terms use the manuscript shared Gaussian quantiles, the sharp
source/disk charges, and the analytic-net schedule.  The exact-score charge
remains visible and is not assumed small in this file.
-/

namespace MMNNTrain

open Filter MeasureTheory Set Topology
open scoped ENNReal

noncomputable section

/-- Polynomial remnants in the sharp source ledger are eventually cheaper
than any fixed inverse-logarithmic budget. -/
theorem eventually_strictLocalizedPolynomialRemnants_le_logarithmicTailTolerance
    (E : ℝ) :
    ∀ᶠ n : ℕ in atTop,
      1 / (n : ℝ) ^ 2 + (2 / 3 : ℝ) / (n : ℝ) ^ 20 ≤
        logarithmicTailTolerance n E := by
  have hsmall :=
    (isLittleO_log_rpow_rpow_atTop E (by norm_num : (0 : ℝ) < (1 : ℝ))).comp_tendsto
      tendsto_natCast_atTop_atTop
  have hlogPow : ∀ᶠ n : ℕ in atTop,
      (Real.log (n : ℝ)) ^ E ≤ (n : ℝ) := by
    filter_upwards [hsmall.eventuallyLE, eventually_ge_atTop 2] with n hn hn2
    have hlogpos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast hn2)
    calc
      (Real.log (n : ℝ)) ^ E ≤ |(Real.log (n : ℝ)) ^ E| := le_abs_self _
      _ ≤ |(n : ℝ) ^ (1 : ℝ)| := by
        simpa only [Function.comp_apply, Real.norm_eq_abs] using hn
      _ = (n : ℝ) := by
        rw [Real.rpow_one, abs_of_nonneg (Nat.cast_nonneg n)]
  filter_upwards [eventually_ge_atTop 2, hlogPow] with n hn hlogPow
  have hnreal : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hnpos : (0 : ℝ) < n := by linarith
  have hlogpos : 0 < Real.log (n : ℝ) := Real.log_pos (by linarith)
  have hpowpos : 0 < (Real.log (n : ℝ)) ^ E :=
    Real.rpow_pos_of_pos hlogpos _
  have hpow20 : (n : ℝ) ^ 2 ≤ (n : ℝ) ^ 20 :=
    pow_le_pow_right₀ (by linarith : (1 : ℝ) ≤ n) (by norm_num)
  have hrem : 1 / (n : ℝ) ^ 2 + (2 / 3 : ℝ) / (n : ℝ) ^ 20 ≤
      2 / (n : ℝ) ^ 2 := by
    have hdiv : (1 : ℝ) / (n : ℝ) ^ 20 ≤ 1 / (n : ℝ) ^ 2 := by
      exact one_div_le_one_div_of_le (by positivity) hpow20
    have htwo : (2 / 3 : ℝ) / (n : ℝ) ^ 20 ≤
        (2 / 3 : ℝ) / (n : ℝ) ^ 2 := by
      simpa only [div_eq_mul_inv, one_mul] using
        mul_le_mul_of_nonneg_left hdiv (by norm_num : (0 : ℝ) ≤ 2 / 3)
    calc
      1 / (n : ℝ) ^ 2 + (2 / 3 : ℝ) / (n : ℝ) ^ 20 ≤
          1 / (n : ℝ) ^ 2 + (2 / 3 : ℝ) / (n : ℝ) ^ 2 :=
        add_le_add_right htwo _
      _ = (5 / 3 : ℝ) * (1 / (n : ℝ) ^ 2) := by ring
      _ ≤ 2 * (1 / (n : ℝ) ^ 2) :=
        mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
      _ = 2 / (n : ℝ) ^ 2 := by ring
  have hwidth : (2 : ℝ) / (n : ℝ) ^ 2 ≤ 1 / (n : ℝ) := by
    apply (div_le_div_iff₀ (by positivity : 0 < (n : ℝ) ^ 2) hnpos).mpr
    nlinarith [sq_nonneg ((n : ℝ) - 2)]
  have hlog : (1 : ℝ) / (n : ℝ) ≤ logarithmicTailTolerance n E := by
    unfold logarithmicTailTolerance
    rw [Real.rpow_neg hlogpos.le, ← one_div]
    exact one_div_le_one_div_of_le hpowpos hlogPow
  exact hrem.trans (hwidth.trans hlog)

/-- One concrete manuscript schedule for the strict localized event.  The
projected amplitude cap is chosen above the physical Gaussian cap; it does
not affect the analytic-net failure probability. -/
def strictLocalizedCovarianceScheduledGoodEvent
    (target : RealTrigPolynomial) (K M N₀ Dnet : ℕ)
    (R D zeta Dlambda deltaLambda : ℝ) (n : ℕ) :
    Set (InitializationCoordinate n (logarithmicHiddenRank R n) → ℝ) :=
  let r := logarithmicHiddenRank R n
  let q := logarithmicTailTolerance n (D + 2)
  let B := fullEntryGaussianTrainableThreshold n r q
  let W := fullEntryGaussianOuterThreshold n r q
  let Aproj := Real.sqrt (n : ℝ) * B + 1
  let d := analyticCurveNetTaylorDegree (K + M + N₀ + Dnet + 2) n
  let L := analyticCurveNetPolynomialGridParameter (K + M + 2) n
  let expansion := (Real.log (n : ℝ)) ^
    (manuscriptLambdaExponent zeta Dlambda deltaLambda)
  initializationFullHiddenDiskStrictLocalizedGoodEvent
    (d := d) (L := L) (N := n - 1)
    (M := generalDeltaStrictTailDegree n r q 1 (1 / (n : ℝ) ^ 20))
    (Ndisk := n) target B B Aproj W B 1 1 expansion 0
    ((n : ℝ) ^ 3 + 1 / (n : ℝ) ^ 10) (1 / (n : ℝ) ^ 10)
    (logarithmicTailTolerance n zeta) 2
    (complexDiskLatticeNodeThreshold r 2 n (q / 2))
    (complexDiskLatticeEnergyThreshold n r (q / 2))
    (initializationComplexDiskLatticeFullHiddenBiasThreshold n r q)

/-- The only probability charge left explicit after the scheduled joint
ledger is the literal compactified exact-score event. -/
def strictLocalizedCovarianceScheduledExactScoreCharge
    (target : RealTrigPolynomial) (R D zeta : ℝ) (n : ℕ) : ENNReal :=
  let r := logarithmicHiddenRank R n
  let q := logarithmicTailTolerance n (D + 2)
  let B := fullEntryGaussianTrainableThreshold n r q
  let W := fullEntryGaussianOuterThreshold n r q
  (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
    (fullEntryEvent n r B B W B ∩
      compactifiedExactScoreEndpointSmallEvent target
        (logarithmicTailTolerance n zeta))

private theorem sharpLocalizedNumericCharges_le
    {q p s : ℝ} (hq : 0 ≤ q) (hp : 0 ≤ p) (hs : 0 ≤ s)
    (hpoly : p + 2 * s ≤ q) (score : ENNReal) :
    ENNReal.ofReal q + ENNReal.ofReal q + score +
      ((ENNReal.ofReal q + ENNReal.ofReal p) +
        (ENNReal.ofReal (2 * q) + ENNReal.ofReal s)) +
      (ENNReal.ofReal (2 * q) + ENNReal.ofReal s) + ENNReal.ofReal q ≤
      score + ENNReal.ofReal (9 * q) := by
  have hsum :
      ENNReal.ofReal q + ENNReal.ofReal q + score +
        ((ENNReal.ofReal q + ENNReal.ofReal p) +
          (ENNReal.ofReal (2 * q) + ENNReal.ofReal s)) +
        (ENNReal.ofReal (2 * q) + ENNReal.ofReal s) + ENNReal.ofReal q =
      score + ENNReal.ofReal (8 * q + p + 2 * s) := by
    have hq2 : 0 ≤ 2 * q := by positivity
    have hq8 : 0 ≤ 8 * q := by positivity
    have hpartial : 0 ≤ 8 * q + p := by positivity
    rw [ENNReal.ofReal_add hpartial (by positivity : 0 ≤ 2 * s),
      ENNReal.ofReal_add hq8 hp,
      ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 8),
      ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
    ring
  rw [hsum]
  exact add_le_add_right (ENNReal.ofReal_le_ofReal (by linarith)) score

/-- At the manuscript degree, coefficient grid, endpoint grid, and shared
Gaussian quantiles, all strict localized covariance failures other than the
literal exact-score event fit one inverse-logarithmic budget. -/
theorem eventually_measure_strictLocalizedCovarianceScheduledGoodEvent_compl_le_score_add_tail
    (target : RealTrigPolynomial) (K M N₀ Dnet : ℕ)
    {R D : ℝ} (hR : 0 < R) (hD : 0 ≤ D)
    (zeta Dlambda deltaLambda : ℝ) :
    ∀ᶠ n : ℕ in atTop,
      (initializationProbabilitySpace n (logarithmicHiddenRank R n) :
        Measure (InitializationCoordinate n (logarithmicHiddenRank R n) → ℝ))
        (strictLocalizedCovarianceScheduledGoodEvent
          target K M N₀ Dnet R D zeta Dlambda deltaLambda n)ᶜ ≤
      strictLocalizedCovarianceScheduledExactScoreCharge target R D zeta n +
        ENNReal.ofReal (logarithmicTailTolerance n (D + 1)) := by
  have hDq : 0 < D + 2 := by linarith
  have hDqNonneg : 0 ≤ D + 2 := by linarith
  have hfull := eventually_fullEntryGaussianFailureBudget_sharedQuantile_logarithmicRank_le
    hR hDq
  have hnet :=
    eventually_postKickAnalyticCurveNetFailureBudget_manuscriptSchedule_logarithmicHiddenRank_le
      K M N₀ Dnet hR.le
  have hexp := eventually_natCast_pow_mul_exp_neg_mul_lt_logarithmicTailTolerance
    1 (1 / 4) (D + 2) 0 (by norm_num) (by norm_num) hDqNonneg
  have hquant := eventually_sharedGaussianQuantiles_le_width (R := R) hDqNonneg
  have hrank := eventually_logarithmicHiddenRank_cast_le_two_mul (R := R)
  have hrankPos :=
    (tendsto_logarithmicHiddenRank_atTop hR).eventually (eventually_gt_atTop 0)
  have hqOne := eventually_logarithmicTailTolerance_lt hDq zero_lt_one
  have hpoly := eventually_strictLocalizedPolynomialRemnants_le_logarithmicTailTolerance
    (D + 2)
  have habsorb := eventually_const_mul_logarithmicTailTolerance_succ_lt
    9 (D + 1) (by norm_num)
  filter_upwards [eventually_ge_atTop 2, hfull, hnet, hexp, hquant, hrank,
    hrankPos, hqOne, hpoly, habsorb] with
      n hn hfull hnet hexp hquant hrank hrankPos hqOne hpoly habsorb
  let r := logarithmicHiddenRank R n
  let q := logarithmicTailTolerance n (D + 2)
  let B := fullEntryGaussianTrainableThreshold n r q
  let W := fullEntryGaussianOuterThreshold n r q
  let Aproj := Real.sqrt (n : ℝ) * B + 1
  let d := analyticCurveNetTaylorDegree (K + M + N₀ + Dnet + 2) n
  let L := analyticCurveNetPolynomialGridParameter (K + M + 2) n
  let expansion := (Real.log (n : ℝ)) ^
    (manuscriptLambdaExponent zeta Dlambda deltaLambda)
  let u := logarithmicTailTolerance n zeta
  let μ : Measure (InitializationCoordinate n r → ℝ) := initializationProbabilitySpace n r
  let score : ENNReal := μ (fullEntryEvent n r B B W B ∩
    compactifiedExactScoreEndpointSmallEvent target u)
  have hn0 : n ≠ 0 := by omega
  have hn1 : 1 ≤ n := by omega
  have hN : 0 < n - 1 := by omega
  have hr0 : r ≠ 0 := by dsimp only [r]; omega
  have hq : 0 < q := logarithmicTailTolerance_pos (by omega) (D + 2)
  have hB : 0 ≤ B := Real.sqrt_nonneg _
  have hW : 0 ≤ W := Real.sqrt_nonneg _
  have hbudgetNet : postKickAnalyticCurveNetFailureBudget n r d L (n - 1) 1 ≤ q := by
    have hexp' : Real.exp (-(n : ℝ) / 4) < q := by
      calc
        Real.exp (-(n : ℝ) / 4) = Real.exp (-(1 / 4 : ℝ) * (n : ℝ)) := by
          congr 1
          ring
        _ < q := by simpa only [q, one_mul, pow_zero, mul_one] using hexp
    exact hnet.trans hexp'.le
  have hentry : μ (fullEntryEvent n r B B W B)ᶜ ≤ ENNReal.ofReal q := by
    calc
      μ (fullEntryEvent n r B B W B)ᶜ ≤
          ENNReal.ofReal (fullEntryGaussianFailureBudget n r B B W B) :=
        measure_fullEntryEvent_compl_le_gaussianBudget n r B B W B hB hB hW hB
      _ ≤ ENNReal.ofReal q := ENNReal.ofReal_le_ofReal hfull
  have hnetMeasure :
      μ (initializationPostKickFiniteCurveNetEndpointGridBadEvent
        (n := n) (N := n - 1)
        (postKickAnalyticTaylorCoefficientGrid r d L
          (initializationPostFirstKickAnalyticTaylorCoefficientRadius
            n r B Aproj W B target expansion) 1) 1) ≤ ENNReal.ofReal q := by
    calc
      μ (initializationPostKickFiniteCurveNetEndpointGridBadEvent
          (n := n) (N := n - 1)
          (postKickAnalyticTaylorCoefficientGrid r d L
            (initializationPostFirstKickAnalyticTaylorCoefficientRadius
              n r B Aproj W B target expansion) 1) 1) ≤
        ENNReal.ofReal (postKickAnalyticCurveNetFailureBudget n r d L (n - 1) 1) :=
          measure_initializationPostKickFiniteCurveNetEndpointGridBadEvent_le_budget
            hn0 hr0 hN _ 1 1 (by norm_num)
      _ ≤ ENNReal.ofReal q := ENNReal.ofReal_le_ofReal hbudgetNet
  have hscore : μ (fullEntryEvent n r B B W B ∩
      compactifiedExactScoreEndpointSmallEvent target u) ≤ score := le_refl _
  have hdisk := fullHiddenDisk_calibrationBudgets_of_le_one n r hn0 hr0 hq hqOne.le
  have hsharp := measure_initializationFullHiddenDiskStrictLocalizedGoodEvent_compl_le_sharp
    (n := n) (r := r) (d := d) (L := L) (N := n - 1)
    hn1 hn0 hr0 target B B Aproj W B 1 1 expansion u
    hW hquant.2 hrank hq hqOne.le (by norm_num : (0 : ℝ) < 1) hq
    hdisk.1 hdisk.2.1 hdisk.2.2 hentry hnetMeasure hscore
  have hrem : 1 / (n : ℝ) ^ 2 +
      2 * ((1 / 3 : ℝ) / (n : ℝ) ^ 20) ≤ q := by
    have hrewrite : 2 * ((1 / 3 : ℝ) / (n : ℝ) ^ 20) =
        (2 / 3 : ℝ) / (n : ℝ) ^ 20 := by ring
    rw [hrewrite]
    exact hpoly
  have hnumeric := sharpLocalizedNumericCharges_le hq.le
    (by positivity : 0 ≤ (1 : ℝ) / (n : ℝ) ^ 2)
    (by positivity : 0 ≤ (1 / 3 : ℝ) / (n : ℝ) ^ 20)
    hrem score
  change μ (strictLocalizedCovarianceScheduledGoodEvent
    target K M N₀ Dnet R D zeta Dlambda deltaLambda n)ᶜ ≤
      score + ENNReal.ofReal (logarithmicTailTolerance n (D + 1))
  calc
    μ (strictLocalizedCovarianceScheduledGoodEvent
        target K M N₀ Dnet R D zeta Dlambda deltaLambda n)ᶜ ≤
      ENNReal.ofReal q + ENNReal.ofReal q + score +
        ((ENNReal.ofReal q + ENNReal.ofReal (1 / (n : ℝ) ^ 2)) +
          (ENNReal.ofReal (2 * q) +
            ENNReal.ofReal ((1 / 3 : ℝ) / (n : ℝ) ^ 20))) +
        (ENNReal.ofReal (2 * q) +
          ENNReal.ofReal ((1 / 3 : ℝ) / (n : ℝ) ^ 20)) +
        ENNReal.ofReal q := by
          simpa only [strictLocalizedCovarianceScheduledGoodEvent, r, q, B, W,
            Aproj, d, L, expansion, u, μ, score] using hsharp
    _ ≤ score + ENNReal.ofReal (9 * q) := hnumeric
    _ ≤ score + ENNReal.ofReal (logarithmicTailTolerance n (D + 1)) := by
      have habsorb' : 9 * q < logarithmicTailTolerance n (D + 1) := by
        simpa only [q, show D + 1 + 1 = D + 2 by ring] using habsorb
      exact add_le_add_right (ENNReal.ofReal_le_ofReal habsorb'.le) score

end

end MMNNTrain
