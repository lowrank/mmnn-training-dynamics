import MMNNTrain.Initialization.Reference.InitializationStrictLocalizedCovarianceFineScheduledCertificate
import MMNNTrain.Initialization.Reference.InitializationStrictLocalizedCovarianceScheduledLedger
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Inverse-logarithmic rate for the fine covariance certificate

The Gaussian net term is smaller than every fixed inverse-logarithmic
tolerance; the remaining polynomial and shifted-tolerance charges are
absorbed using the existing scalar schedule lemmas.
-/

namespace MMNNTrain

open Filter Topology MeasureTheory

noncomputable section

/-- The inverse-fifth-power exponential net charge consumes at most half
of any prescribed inverse-logarithmic tolerance. -/
theorem eventually_fineCovarianceNetCharge_le_half_logarithmicTailTolerance
    (D : ℝ) :
    ∀ᶠ n : ℕ in atTop,
      Real.exp (-((n : ℝ) ^ ((1 : ℝ) / 5) / 4)) ≤
        logarithmicTailTolerance n D / 2 := by
  have hsmallBase :
      (fun n : ℕ ↦ (Real.log (n : ℝ)) ^ D) =o[atTop]
        (fun n : ℕ ↦ (n : ℝ) ^ ((1 : ℝ) / 5)) :=
    (isLittleO_log_rpow_rpow_atTop D (by norm_num : (0 : ℝ) < 1 / 5)).comp_tendsto
      tendsto_natCast_atTop_atTop
  have hsmall := hsmallBase.const_mul_left 8
  filter_upwards [hsmall.eventuallyLE, eventually_gt_atTop 1] with n hsmall hn
  have hnPos : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hlogPos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast hn)
  let x := (n : ℝ) ^ ((1 : ℝ) / 5)
  let L := (Real.log (n : ℝ)) ^ D
  let e := Real.exp (-(x / 4))
  have hx : 0 < x := Real.rpow_pos_of_pos hnPos _
  have hL : 0 < L := Real.rpow_pos_of_pos hlogPos _
  have hlogBound : 8 * L ≤ x := by
    calc
      8 * L ≤ |8 * L| := le_abs_self _
      _ ≤ |x| := by simpa only [L, x, Real.norm_eq_abs] using hsmall
      _ = x := abs_of_pos hx
  have hexp : x * e ≤ 4 := by
    have h := Real.mul_exp_neg_le_exp_neg_one (x / 4)
    have hExpOne : Real.exp (-1) ≤ 1 := by
      rw [← Real.exp_zero]
      exact Real.exp_le_exp.mpr (by norm_num)
    dsimp only [e] at *
    nlinarith
  have he : 0 ≤ e := (Real.exp_pos _).le
  have hproduct : e * (2 * L) ≤ 1 := by
    have hmul := mul_le_mul_of_nonneg_left hlogBound he
    nlinarith
  change e ≤ logarithmicTailTolerance n D / 2
  unfold logarithmicTailTolerance
  rw [Real.rpow_neg hlogPos.le, ← one_div]
  have hrewrite : 1 / L / 2 = 1 / (2 * L) := by field_simp
  rw [hrewrite]
  exact (le_div_iff₀ (by positivity : 0 < 2 * L)).2 (by nlinarith)

private theorem fineCovarianceNumericCharges_le
    {q e t p s : ℝ} (hq : 0 ≤ q) (he : 0 ≤ e) (ht : 0 ≤ t)
    (hp : 0 ≤ p) (hs : 0 ≤ s)
    (hpoly : p + 2 * s ≤ q) (hqsmall : 16 * q ≤ t)
    (hesmall : e ≤ t / 2) :
    ENNReal.ofReal q + ENNReal.ofReal e + ENNReal.ofReal (9 * t) +
      ((ENNReal.ofReal q + ENNReal.ofReal p) +
        (ENNReal.ofReal (2 * q) + ENNReal.ofReal s)) +
      (ENNReal.ofReal (2 * q) + ENNReal.ofReal s) + ENNReal.ofReal q ≤
      ENNReal.ofReal (10 * t) := by
  have hreal : q + e + 9 * t + ((q + p) + (2 * q + s)) +
      (2 * q + s) + q ≤ 10 * t := by linarith
  have hrepr : ENNReal.ofReal q + ENNReal.ofReal e + ENNReal.ofReal (9 * t) +
      ((ENNReal.ofReal q + ENNReal.ofReal p) +
        (ENNReal.ofReal (2 * q) + ENNReal.ofReal s)) +
      (ENNReal.ofReal (2 * q) + ENNReal.ofReal s) + ENNReal.ofReal q =
      ENNReal.ofReal (q + e + 9 * t + ((q + p) + (2 * q + s)) +
        (2 * q + s) + q) := by
    conv_rhs =>
      rw [ENNReal.ofReal_add (by positivity : 0 ≤ q + e + 9 * t +
        (q + p + (2 * q + s)) + (2 * q + s)) hq]
      rw [ENNReal.ofReal_add (by positivity : 0 ≤ q + e + 9 * t +
        (q + p + (2 * q + s))) (by positivity : 0 ≤ 2 * q + s)]
      rw [ENNReal.ofReal_add (by positivity : 0 ≤ q + e + 9 * t)
        (by positivity : 0 ≤ q + p + (2 * q + s))]
      rw [ENNReal.ofReal_add (by positivity : 0 ≤ q + e)
        (by positivity : 0 ≤ 9 * t)]
      rw [ENNReal.ofReal_add hq he]
      rw [ENNReal.ofReal_add (by positivity : 0 ≤ q + p)
        (by positivity : 0 ≤ 2 * q + s)]
      rw [ENNReal.ofReal_add hq hp]
      rw [ENNReal.ofReal_add (by positivity : 0 ≤ 2 * q) hs]
  rw [hrepr]
  exact ENNReal.ofReal_le_ofReal hreal

/-- The complete fine good-event complement has the manuscript's
inverse-logarithmic rate, with an explicit constant independent of width. -/
theorem eventually_measure_strictLocalizedCovarianceFineScheduledGoodEvent_compl_le_tenLogTail
    (target : RealTrigPolynomial) (Dnet : ℕ)
    {R D : ℝ} (hR : 2 ≤ R) (hD : 0 ≤ D) :
    ∀ᶠ n : ℕ in atTop,
      (initializationProbabilitySpace n (logarithmicHiddenRank R n) :
        Measure (InitializationCoordinate n (logarithmicHiddenRank R n) → ℝ))
        (strictLocalizedCovarianceFineScheduledGoodEvent target Dnet R D n)ᶜ ≤
      ENNReal.ofReal (10 * logarithmicTailTolerance n D) := by
  have hraw := eventually_measure_strictLocalizedCovarianceFineScheduledGoodEvent_compl_le
    target Dnet hR hD
  have hnet := eventually_fineCovarianceNetCharge_le_half_logarithmicTailTolerance D
  have hpoly := eventually_strictLocalizedPolynomialRemnants_le_logarithmicTailTolerance
    (D + 5)
  have hscale := eventually_const_mul_logarithmicTailTolerance_succ_lt
    16 (D + 4) (by norm_num)
  have hlog : ∀ᶠ n : ℕ in atTop, 1 ≤ Real.log (n : ℝ) :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually
      (eventually_ge_atTop 1)
  filter_upwards [hraw, hnet, hpoly, hscale, hlog, eventually_gt_atTop 1] with
    n hraw hnet hpoly hscale hlog hn
  let q := logarithmicTailTolerance n (D + 5)
  let t := logarithmicTailTolerance n D
  let e := Real.exp (-((n : ℝ) ^ ((1 : ℝ) / 5) / 4))
  let p : ℝ := 1 / (n : ℝ) ^ 2
  let s : ℝ := (1 / 3) / (n : ℝ) ^ 20
  have hq : 0 ≤ q := (logarithmicTailTolerance_pos hn (D + 5)).le
  have ht : 0 ≤ t := (logarithmicTailTolerance_pos hn D).le
  have he : 0 ≤ e := (Real.exp_pos _).le
  have hp : 0 ≤ p := by dsimp [p]; positivity
  have hs : 0 ≤ s := by dsimp [s]; positivity
  have hpoly' : p + 2 * s ≤ q := by
    have htwo : 2 * s = (2 / 3 : ℝ) / (n : ℝ) ^ 20 := by
      dsimp [s]
      ring
    simpa only [p, q, htwo] using hpoly
  have hqsmall : 16 * q ≤ t := by
    have hmiddle : logarithmicTailTolerance n (D + 4) ≤ t :=
      logarithmicTailTolerance_antitone_of_log_ge_one hlog (by linarith)
    have hstep : 16 * q ≤ logarithmicTailTolerance n (D + 4) := by
      simpa only [q, show D + 4 + 1 = D + 5 by ring] using hscale.le
    exact hstep.trans hmiddle
  have hesmall : e ≤ t / 2 := hnet
  dsimp only at hraw ⊢
  exact hraw.trans (fineCovarianceNumericCharges_le hq he ht hp hs
    hpoly' hqsmall hesmall)

/-- The actual strict-reference covariance failure inherits the same bound. -/
theorem eventually_measure_strictLocalizedCovarianceFineScheduledBadEvent_le_tenLogTail
    (target : RealTrigPolynomial) (Dnet : ℕ)
    {R D : ℝ} (hR : 2 ≤ R) (hD : 0 ≤ D) :
    ∀ᶠ n : ℕ in atTop,
      (initializationProbabilitySpace n (logarithmicHiddenRank R n) :
        Measure (InitializationCoordinate n (logarithmicHiddenRank R n) → ℝ))
        (strictLocalizedCovarianceFineScheduledBadEvent target R D n) ≤
      ENNReal.ofReal (10 * logarithmicTailTolerance n D) := by
  have hprob := eventually_measure_strictLocalizedCovarianceFineScheduledGoodEvent_compl_le_tenLogTail
    target Dnet hR hD
  have hcert := eventually_strictLocalizedCovarianceFineScheduledGoodEvent_covariance_le_one_div_64
    target Dnet hR hD
  filter_upwards [hprob, hcert] with n hprob hcert
  dsimp only at hcert ⊢
  have hsubset : strictLocalizedCovarianceFineScheduledBadEvent target R D n ⊆
      (strictLocalizedCovarianceFineScheduledGoodEvent target Dnet R D n)ᶜ := by
    intro z hz hzgood
    exact hz (hcert z hzgood)
  exact (measure_mono hsubset).trans hprob

#print axioms eventually_fineCovarianceNetCharge_le_half_logarithmicTailTolerance
#print axioms eventually_measure_strictLocalizedCovarianceFineScheduledGoodEvent_compl_le_tenLogTail
#print axioms eventually_measure_strictLocalizedCovarianceFineScheduledBadEvent_le_tenLogTail

end

end MMNNTrain
