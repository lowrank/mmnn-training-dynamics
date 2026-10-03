import MMNNTrain.Initialization.Reference.InitializationPositiveStrictLocalizedFineScheduledLedger
import MMNNTrain.Initialization.Reference.InitializationStrictLocalizedCovarianceFineLogTail
import MMNNTrain.Initialization.Trajectory.InitializationRenewalScalePositiveStrictCutoffTail

/-!
# Inverse-logarithmic positive-cutoff localized event

The scheduled positive-cutoff event has the same ten-tolerance failure budget
as the zero-cutoff fine covariance event. The extra renewal Markov charge is
paid by shifting its logarithmic exponent once.
-/

namespace MMNNTrain

open Filter MeasureTheory Topology
open scoped ENNReal

noncomputable section

private theorem positiveFineNumericCharges_le
    {q e t b p : ℝ} (hq : 0 ≤ q) (he : 0 ≤ e) (ht : 0 ≤ t)
    (hb : 0 ≤ b) (hp : 0 ≤ p) (hbq : b ≤ q)
    (hqsmall : 16 * q ≤ t) (hesmall : e ≤ t / 2) (hpsmall : p ≤ t / 4) :
    ENNReal.ofReal q + ENNReal.ofReal e + ENNReal.ofReal (9 * t) +
      (ENNReal.ofReal b + ENNReal.ofReal (q / 4)) +
      (ENNReal.ofReal (2 * (q / 4)) + ENNReal.ofReal p) +
      ENNReal.ofReal q ≤ ENNReal.ofReal (10 * t) := by
  have hreal : q + e + 9 * t + (b + q / 4) + (2 * (q / 4) + p) + q ≤
      10 * t := by linarith
  have hrepr : ENNReal.ofReal q + ENNReal.ofReal e + ENNReal.ofReal (9 * t) +
      (ENNReal.ofReal b + ENNReal.ofReal (q / 4)) +
      (ENNReal.ofReal (2 * (q / 4)) + ENNReal.ofReal p) +
      ENNReal.ofReal q =
      ENNReal.ofReal (q + e + 9 * t + (b + q / 4) + (2 * (q / 4) + p) + q) := by
    conv_rhs =>
      rw [ENNReal.ofReal_add (by positivity : 0 ≤ q + e + 9 * t +
        (b + q / 4) + (2 * (q / 4) + p)) hq]
      rw [ENNReal.ofReal_add (by positivity : 0 ≤ q + e + 9 * t + (b + q / 4))
        (by positivity : 0 ≤ 2 * (q / 4) + p)]
      rw [ENNReal.ofReal_add (by positivity : 0 ≤ q + e + 9 * t)
        (by positivity : 0 ≤ b + q / 4)]
      rw [ENNReal.ofReal_add (by positivity : 0 ≤ q + e)
        (by positivity : 0 ≤ 9 * t)]
      rw [ENNReal.ofReal_add hq he]
      rw [ENNReal.ofReal_add hb (by positivity : 0 ≤ q / 4)]
      rw [ENNReal.ofReal_add (by positivity : 0 ≤ 2 * (q / 4)) hp]
  rw [hrepr]
  exact ENNReal.ofReal_le_ofReal hreal

/-- The positive-renewal-cutoff fine event has an explicit inverse-logarithmic
failure rate. This is a probability bound; shell inclusion is a separate step. -/
theorem eventually_measure_positiveStrictLocalizedFineScheduledGoodEvent_compl_le_tenLogTail
    (target : RealTrigPolynomial) (Dnet : ℕ)
    {R D : ℝ} (hR : 2 ≤ R) (hD : 0 ≤ D) :
    ∀ᶠ n : ℕ in atTop,
      (initializationProbabilitySpace n (logarithmicHiddenRank R n) :
        Measure (InitializationCoordinate n (logarithmicHiddenRank R n) → ℝ))
        (positiveStrictLocalizedFineScheduledGoodEvent target Dnet R D n)ᶜ ≤
      ENNReal.ofReal (10 * logarithmicTailTolerance n D) := by
  have hraw := eventually_measure_positiveStrictLocalizedFineScheduledGoodEvent_compl_le
    target Dnet hR hD
  have hnet := eventually_fineCovarianceNetCharge_le_half_logarithmicTailTolerance D
  have hfull := eventually_fullEntryGaussianFailureBudget_sharedQuantile_logarithmicRank_le
    (by linarith : 0 < R) (by linarith : 0 < D + 5)
  have hmarkov := eventually_renewalScaleCutoffMarkovCharge_le_half_logTail (D + 1)
  have hscaleTwo := eventually_const_mul_logarithmicTailTolerance_succ_lt
    2 D (by norm_num)
  have hscaleSixteen := eventually_const_mul_logarithmicTailTolerance_succ_lt
    16 (D + 4) (by norm_num)
  have hlog : ∀ᶠ n : ℕ in atTop, 1 ≤ Real.log (n : ℝ) :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually
      (eventually_ge_atTop 1)
  filter_upwards [hraw, hnet, hfull, hmarkov, hscaleTwo, hscaleSixteen,
    hlog, eventually_gt_atTop 1] with n hraw hnet hfull hmarkov hscaleTwo
      hscaleSixteen hlog hn
  let r := logarithmicHiddenRank R n
  let q := logarithmicTailTolerance n (D + 5)
  let t := logarithmicTailTolerance n D
  let e := Real.exp (-((n : ℝ) ^ ((1 : ℝ) / 5) / 4))
  let b := fullEntryGaussianFailureBudget n r
    (fullEntryGaussianTrainableThreshold n r q)
    (fullEntryGaussianTrainableThreshold n r q)
    (fullEntryGaussianOuterThreshold n r q)
    (fullEntryGaussianTrainableThreshold n r q)
  let p := (4 / 3 : ℝ) * (n : ℝ) ^ (-(1 : ℝ) / 20)
  have hq : 0 ≤ q := (logarithmicTailTolerance_pos hn (D + 5)).le
  have ht : 0 ≤ t := (logarithmicTailTolerance_pos hn D).le
  have he : 0 ≤ e := (Real.exp_pos _).le
  have hb : 0 ≤ b := by dsimp [b, fullEntryGaussianFailureBudget]; positivity
  have hp : 0 ≤ p := by dsimp [p]; positivity
  have hbq : b ≤ q := by simpa only [b, q, r] using hfull
  have hqsmall : 16 * q ≤ t := by
    have hmiddle : logarithmicTailTolerance n (D + 4) ≤ t :=
      logarithmicTailTolerance_antitone_of_log_ge_one hlog (by linarith)
    have hstep : 16 * q ≤ logarithmicTailTolerance n (D + 4) := by
      simpa only [q, show D + 4 + 1 = D + 5 by ring] using hscaleSixteen.le
    exact hstep.trans hmiddle
  have hesmall : e ≤ t / 2 := hnet
  have hpsmall : p ≤ t / 4 := by
    have hstep : 2 * logarithmicTailTolerance n (D + 1) ≤ t := by
      simpa only [t, show D + 1 = D + 1 by ring] using hscaleTwo.le
    dsimp only [p] at hmarkov ⊢
    linarith
  dsimp only at hraw ⊢
  exact hraw.trans (positiveFineNumericCharges_le hq he ht hb hp hbq
    hqsmall hesmall hpsmall)

#print axioms eventually_measure_positiveStrictLocalizedFineScheduledGoodEvent_compl_le_tenLogTail

end

end MMNNTrain
