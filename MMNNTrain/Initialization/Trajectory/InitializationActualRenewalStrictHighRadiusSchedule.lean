import MMNNTrain.Scaffold.Probability.Concentration.HilbertBernstein
import MMNNTrain.Initialization.Compression.Spectral.InitializationLowerCutoffFineRadiusCap
import MMNNTrain.Initialization.EntryKick.Output.InitializationPostKickNormalizedTargetSharpEntry
import MMNNTrain.Initialization.Reference.InitializationStrictLocalizedCovarianceFineScheduledLedger
import MMNNTrain.Paper.DeterministicTubeRenewalHilbertAnalyticClass
import MMNNTrain.Initialization.EntryKick.Output.InitializationPostKickFrozenHighCandidateFieldTail
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Scheduled radius for the literal strict-high renewal tail

The manuscript cutoff is `n^(-1/8)` divided by the square root of the
finite spectral dimension.  The Bernstein radius has order `n^(3/5)`, while
the scheduled spectral factors are subpower.  This file records the resulting
`n^(-1/400)` tube radius for the actual theorem's scalar hypothesis.
-/

namespace MMNNTrain

open Filter Topology MeasureTheory

noncomputable section

private theorem eventually_hilbertBernsteinRadius_le_two_sixtyFirst_power :
    ∀ᶠ n : ℕ in atTop,
      hilbertBernsteinRadius
        ((n : ℝ) * (128 * (2 * Real.exp (7 / 4)))) 8
        (((n : ℝ) ^ ((1 : ℝ) / 5)) / 2) ≤
          2 * (n : ℝ) ^ ((61 : ℝ) / 100) := by
  let C : ℝ := 128 * (2 * Real.exp (7 / 4))
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hlarge : ∀ᶠ n : ℕ in atTop,
      max (Real.sqrt C) 8 ≤ (n : ℝ) ^ ((1 : ℝ) / 100) :=
    ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < (1 : ℝ) / 100)).comp
      tendsto_natCast_atTop_atTop).eventually
        (eventually_ge_atTop (max (Real.sqrt C) 8))
  filter_upwards [eventually_ge_atTop 1, hlarge] with n hn hlarge
  have hnreal : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hnpos : 0 < (n : ℝ) := by positivity
  have hNpow : (n : ℝ) * (n : ℝ) ^ ((1 : ℝ) / 5) =
      (n : ℝ) ^ ((6 : ℝ) / 5) := by
    conv_lhs => lhs; rw [← Real.rpow_one (n : ℝ)]
    rw [← Real.rpow_add hnpos]
    congr 1
    norm_num
  have hrad :
      2 * ((n : ℝ) * C) * ((n : ℝ) ^ ((1 : ℝ) / 5) / 2) =
        C * ((n : ℝ) ^ ((3 : ℝ) / 5)) ^ 2 := by
    calc
      2 * ((n : ℝ) * C) * ((n : ℝ) ^ ((1 : ℝ) / 5) / 2) =
          C * ((n : ℝ) * (n : ℝ) ^ ((1 : ℝ) / 5)) := by ring
      _ = C * (n : ℝ) ^ ((6 : ℝ) / 5) := by rw [hNpow]
      _ = C * ((n : ℝ) ^ ((3 : ℝ) / 5)) ^ 2 := by
        congr 1
        rw [← Real.rpow_natCast, ← Real.rpow_mul hnpos.le]
        congr 1
        norm_num
  have hsqrt : Real.sqrt
      (2 * ((n : ℝ) * C) * ((n : ℝ) ^ ((1 : ℝ) / 5) / 2)) =
        Real.sqrt C * (n : ℝ) ^ ((3 : ℝ) / 5) := by
    rw [hrad, Real.sqrt_mul hC, Real.sqrt_sq_eq_abs,
      abs_of_nonneg (Real.rpow_nonneg hnpos.le _)]
  have hrootConst : Real.sqrt C ≤ (n : ℝ) ^ ((1 : ℝ) / 100) :=
    le_trans (le_max_left _ _) hlarge
  have hlinearConst : 8 ≤ (n : ℝ) ^ ((1 : ℝ) / 100) :=
    le_trans (le_max_right _ _) hlarge
  have hsmallPow : (n : ℝ) ^ ((21 : ℝ) / 100) ≤
      (n : ℝ) ^ ((61 : ℝ) / 100) :=
    Real.rpow_le_rpow_of_exponent_le hnreal (by norm_num)
  unfold hilbertBernsteinRadius
  rw [show (n : ℝ) * (128 * (2 * Real.exp (7 / 4))) =
      (n : ℝ) * C by rfl]
  rw [hsqrt]
  have hlinear :
      2 * 8 * ((n : ℝ) ^ ((1 : ℝ) / 5) / 2) =
        8 * (n : ℝ) ^ ((1 : ℝ) / 5) := by ring
  rw [hlinear]
  calc
    Real.sqrt C * (n : ℝ) ^ ((3 : ℝ) / 5) +
        8 * (n : ℝ) ^ ((1 : ℝ) / 5) ≤
      (n : ℝ) ^ ((1 : ℝ) / 100) * (n : ℝ) ^ ((3 : ℝ) / 5) +
        (n : ℝ) ^ ((1 : ℝ) / 100) * (n : ℝ) ^ ((1 : ℝ) / 5) := by
          exact add_le_add
            (mul_le_mul_of_nonneg_right hrootConst
              (Real.rpow_nonneg hnpos.le _))
            (mul_le_mul_of_nonneg_right hlinearConst
              (Real.rpow_nonneg hnpos.le _))
    _ = (n : ℝ) ^ ((61 : ℝ) / 100) +
        (n : ℝ) ^ ((21 : ℝ) / 100) := by
          rw [← Real.rpow_add hnpos, ← Real.rpow_add hnpos]
          congr 1 <;> norm_num
    _ ≤ (n : ℝ) ^ ((61 : ℝ) / 100) +
        (n : ℝ) ^ ((61 : ℝ) / 100) := add_le_add le_rfl hsmallPow
    _ = 2 * (n : ℝ) ^ ((61 : ℝ) / 100) := by ring

/-- The canonical mixed analytic approximation is `n^(-25)` small for any
fixed kick exponent, independently of the confidence allocation. -/
theorem eventually_postKickMixedAnalyticCurveCommonApproximationError_le_scheduled_of_logKick
    (target : RealTrigPolynomial) (Dnet : ℕ) (lambda : ℝ) {R D : ℝ} (hD : 0 ≤ D) :
    ∀ᶠ n : ℕ in atTop,
      let r := logarithmicHiddenRank R n
      let q := logarithmicTailTolerance n (D + 5)
      let B := fullEntryGaussianTrainableThreshold n r q
      let A := Real.sqrt (n : ℝ) * B + 1
      let W := fullEntryGaussianOuterThreshold n r q
      let expansion := (Real.log (n : ℝ)) ^ lambda
      let d := analyticCurveNetTaylorDegree (41 + Dnet) n
      let L := analyticCurveNetPolynomialGridParameter 40 n
      let step := postKickMixedAnalyticCurveCanonicalStep
        target n r L B A W B expansion
      postKickMixedAnalyticCurveCommonApproximationError
        target n r d B A W B step expansion ≤ 1 / (n : ℝ) ^ 25 := by
  have hquant := eventually_sharedGaussianQuantiles_le_width
    (R := R) (by linarith : 0 ≤ D + 5)
  have hBsmall := eventually_fullEntryGaussianTrainableThreshold_logarithmicRank_le_one_eighth
    (R := R) (D := D + 5) (by linarith)
  have hrank := eventually_logarithmicHiddenRank_cast_le_two_mul (R := R)
  have hready := eventually_analyticCurveNetCalibrationReady (41 + Dnet) 1 (by omega)
  have htwo := eventually_analyticCurveNetTaylorDegree_two_pow_le
    (41 + Dnet) (by omega)
  have hexpansion := eventually_abs_log_rpow_le_width lambda
  have htarget : ∀ᶠ n : ℕ in atTop,
      target.coefficientSum ≤ (n : ℝ) :=
    tendsto_natCast_atTop_atTop.eventually
      (eventually_ge_atTop target.coefficientSum)
  have hexptwo : ∀ᶠ n : ℕ in atTop,
      Real.exp 2 ≤ (n : ℝ) :=
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (Real.exp 2))
  filter_upwards [eventually_ge_atTop 5, hquant, hBsmall, hrank,
    hready, htwo, hexpansion, htarget, hexptwo] with
      n hn hquant hBsmall hrank hready htwo hexpansion htarget hexptwo
  dsimp only at hquant hBsmall hrank ⊢
  let r := logarithmicHiddenRank R n
  let q := logarithmicTailTolerance n (D + 5)
  let B := fullEntryGaussianTrainableThreshold n r q
  let A := Real.sqrt (n : ℝ) * B + 1
  let W := fullEntryGaussianOuterThreshold n r q
  let expansion := (Real.log (n : ℝ)) ^ lambda
  let d := analyticCurveNetTaylorDegree (41 + Dnet) n
  let L := analyticCurveNetPolynomialGridParameter 40 n
  let step := postKickMixedAnalyticCurveCanonicalStep
    target n r L B A W B expansion
  have hn2 : 2 ≤ n := by omega
  have hnreal : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have hr : (r : ℝ) ≤ 2 * n := by
    have := hrank
    linarith
  have hB0 : 0 ≤ B := Real.sqrt_nonneg _
  have hA0 : 0 ≤ A := by dsimp only [A]; positivity
  have hW0 : 0 ≤ W := Real.sqrt_nonneg _
  have hB : B ≤ n := by simpa only [B, r, q] using hquant.1
  have hW : W ≤ n := by simpa only [W, r, q] using hquant.2
  have hA : A ≤ n := by
    dsimp only [A]
    have hBsmall' : B ≤ 1 / 8 := by simpa only [B, r, q] using hBsmall
    have hsqrt : Real.sqrt (n : ℝ) ≤ n := by
      nlinarith [Real.sq_sqrt (show 0 ≤ (n : ℝ) by positivity)]
    calc
      Real.sqrt (n : ℝ) * B + 1 ≤ (n : ℝ) * (1 / 8) + 1 :=
        add_le_add (mul_le_mul hsqrt hBsmall' hB0 (Nat.cast_nonneg n)) le_rfl
      _ ≤ n := by
        have : (2 : ℝ) ≤ n := by exact_mod_cast hn2
        linarith
  have hexp : |expansion| ≤ n := by
    simpa only [expansion] using hexpansion
  have hlarge : (280 : ℝ) ≤ (n : ℝ) ^ 4 := by
    have hn5 : (5 : ℝ) ≤ n := by exact_mod_cast hn
    have hpow : (5 : ℕ) ^ 4 ≤ n ^ 4 := by
      exact Nat.pow_le_pow_left (by exact_mod_cast hn5) 4
    norm_num at hpow
    have hpowR : (625 : ℝ) ≤ (n : ℝ) ^ 4 := by exact_mod_cast hpow
    linarith
  have hE := postKickMixedAnalyticCurveCommonApproximationError_le_meshRadius
    target Dnet hn2 hB0 hA0 hW0 hB0 hr hB hA hW hB hexp htarget
      hready htwo hexptwo hlarge
  simpa only [r, q, B, A, W, expansion, d, L, step] using hE


/-- The mixed analytic approximation term has the manuscript's `n^-25`
pass-off on the same logarithmic-rank, canonical-degree, and polynomial-grid
schedule used by the renewal proof. -/
theorem eventually_postKickMixedAnalyticCurveCommonApproximationError_le_scheduled
    (target : RealTrigPolynomial) (Dnet : ℕ) {R D : ℝ} (hD : 0 ≤ D) :
    ∀ᶠ n : ℕ in atTop,
      let r := logarithmicHiddenRank R n
      let q := logarithmicTailTolerance n (D + 5)
      let B := fullEntryGaussianTrainableThreshold n r q
      let A := Real.sqrt (n : ℝ) * B + 1
      let W := fullEntryGaussianOuterThreshold n r q
      let expansion := (Real.log (n : ℝ)) ^ (manuscriptLambdaExponent (D + 4) 1 1)
      let d := analyticCurveNetTaylorDegree (41 + Dnet) n
      let L := analyticCurveNetPolynomialGridParameter 40 n
      let step := postKickMixedAnalyticCurveCanonicalStep
        target n r L B A W B expansion
      postKickMixedAnalyticCurveCommonApproximationError
        target n r d B A W B step expansion ≤ 1 / (n : ℝ) ^ 25 :=
  eventually_postKickMixedAnalyticCurveCommonApproximationError_le_scheduled_of_logKick target Dnet
    (manuscriptLambdaExponent (D + 4) 1 1) hD

/-- Any nonnegative approximation error at most `n^(-25)` satisfies the
renewal-cutoff radius budget, independently of how its coefficient grid is chosen. -/
theorem eventually_strictHighRenewalRadius_lt_of_approximationBudget
    {R D : ℝ} (hR : 2 ≤ R) (hD : 0 ≤ D) :
    ∀ᶠ n : ℕ in atTop,
      let r := logarithmicHiddenRank R n
      let q := logarithmicTailTolerance n (D + 5)
      let delta := q / 4
      let M := generalDeltaStrictTailDegree n r delta 1 (1 / (n : ℝ) ^ 20)
      let tau := renewalScalePositiveStrictCutoff n r M
      ∀ E : ℝ, 0 ≤ E → E ≤ 1 / (n : ℝ) ^ 25 →
      (tau⁻¹ *
        (hilbertBernsteinRadius
            ((n : ℝ) * (128 * (2 * Real.exp (7 / 4)))) 8
            (((n : ℝ) ^ ((1 : ℝ) / 5)) / 2) +
          32 * (n : ℝ) * (r : ℝ) * E +
          3 * (n : ℝ) * Real.exp (-21 * Real.log n)) / (n : ℝ)) *
        Real.sqrt ((4 * (((r + 1) * (M + 1) : ℕ) : ℝ) / 3) *
          (Real.log delta⁻¹ + 1 / 2)) < (n : ℝ) ^ (-(1 : ℝ) / 400) := by
  have hrank := eventually_logarithmicHiddenRank_succ_le_subpower
    R (1 / 200) (by norm_num)
  have hdegree := eventually_positiveStrictLocalizedCanonicalDegree_le_twoHundredthPower
    hR hD
  have hamp := eventually_positiveFineLowerCutoffFiniteRankRadius_le_hundredthPower
    hR hD
  have hbern := eventually_hilbertBernsteinRadius_le_two_sixtyFirst_power
  have hlargeSqrt : ∀ᶠ n : ℕ in atTop,
      32 ≤ Real.sqrt (n : ℝ) :=
    (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).eventually
      (eventually_ge_atTop 32)
  have hlargeExp : ∀ᶠ n : ℕ in atTop,
      3 ≤ (n : ℝ) ^ ((3 : ℝ) / 2) :=
    ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < (3 : ℝ) / 2)).comp
      tendsto_natCast_atTop_atTop).eventually (eventually_ge_atTop 3)
  have hlargeFinal : ∀ᶠ n : ℕ in atTop,
      5 ≤ (n : ℝ) ^ ((99 : ℝ) / 400) :=
    ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < (99 : ℝ) / 400)).comp
      tendsto_natCast_atTop_atTop).eventually (eventually_ge_atTop 5)
  filter_upwards [eventually_ge_atTop 2, hrank, hdegree, hamp,
    hbern, hlargeSqrt, hlargeExp, hlargeFinal] with
      n hn hrank hdegree hamp hbern hlargeSqrt hlargeExp hlargeFinal
  dsimp only at hrank hdegree hamp ⊢
  intro E hE0 hE
  let N : ℝ := n
  let r := logarithmicHiddenRank R n
  let q := logarithmicTailTolerance n (D + 5)
  let delta := q / 4
  let M := generalDeltaStrictTailDegree n r delta 1 (1 / (n : ℝ) ^ 20)
  let tau := renewalScalePositiveStrictCutoff n r M
  let dim : ℝ := (((r + 1) * (M + 1) : ℕ) : ℝ)
  have hnreal : (1 : ℝ) ≤ N := by
    change (1 : ℝ) ≤ (n : ℝ)
    exact_mod_cast (show 1 ≤ n by omega)
  have hnpos : 0 < N := lt_of_lt_of_le zero_lt_one hnreal
  have hdimFactors : ((r + 1 : ℕ) : ℝ) ≤ N ^ ((1 : ℝ) / 200) ∧
      ((M + 1 : ℕ) : ℝ) ≤ N ^ ((1 : ℝ) / 200) := by
    constructor
    · simpa only [N, r] using hrank
    · simpa only [N, r, delta, q, M] using hdegree
  have hdim : dim ≤ N ^ ((1 : ℝ) / 100) := by
    dsimp only [dim]
    rw [Nat.cast_mul]
    calc
      ((r + 1 : ℕ) : ℝ) * ((M + 1 : ℕ) : ℝ) ≤
          N ^ ((1 : ℝ) / 200) * N ^ ((1 : ℝ) / 200) :=
        mul_le_mul hdimFactors.1 hdimFactors.2 (by positivity) (by positivity)
      _ = N ^ ((1 : ℝ) / 100) := by
        rw [← Real.rpow_add hnpos]
        congr 1
        norm_num
  have hrootDim : Real.sqrt dim ≤ N ^ ((1 : ℝ) / 200) := by
    apply Real.sqrt_le_iff.mpr
    constructor
    · positivity
    · calc
        dim ≤ N ^ ((1 : ℝ) / 100) := hdim
        _ = (N ^ ((1 : ℝ) / 200)) ^ 2 := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hnpos.le]
          congr 1
          norm_num
  have hradius : Real.sqrt ((4 * dim / 3) * (Real.log delta⁻¹ + 1 / 2)) + 1 ≤
      N ^ ((1 : ℝ) / 100) := by
    simpa only [initializationLowerCutoffFiniteRankGaussianRadius,
      N, r, M, delta, dim] using hamp
  have htube : Real.sqrt ((4 * dim / 3) *
      (Real.log delta⁻¹ + 1 / 2)) ≤ N ^ ((1 : ℝ) / 100) := by
    linarith
  have hcutInv : tau⁻¹ = N ^ ((1 : ℝ) / 8) * Real.sqrt dim := by
    dsimp only [tau, renewalScalePositiveStrictCutoff]
    change (N ^ (-(1 : ℝ) / 8) / Real.sqrt dim)⁻¹ = _
    rw [inv_div, show -(1 : ℝ) / 8 = -((1 : ℝ) / 8) by ring,
      Real.rpow_neg hnpos.le, div_inv_eq_mul]
    ring
  have hfactor : tau⁻¹ * Real.sqrt ((4 * dim / 3) *
      (Real.log delta⁻¹ + 1 / 2)) ≤ N ^ ((7 : ℝ) / 50) := by
    rw [hcutInv]
    calc
      (N ^ ((1 : ℝ) / 8) * Real.sqrt dim) *
          Real.sqrt ((4 * dim / 3) * (Real.log delta⁻¹ + 1 / 2)) ≤
        (N ^ ((1 : ℝ) / 8) * N ^ ((1 : ℝ) / 200)) * N ^ ((1 : ℝ) / 100) := by
          gcongr
      _ = N ^ ((7 : ℝ) / 50) := by
        rw [← Real.rpow_add hnpos, ← Real.rpow_add hnpos]
        congr 1
        norm_num
  have hrle : (r : ℝ) ≤ N := by
    have hpow : N ^ ((1 : ℝ) / 200) ≤ N := by
      simpa only [Real.rpow_one] using
        (Real.rpow_le_rpow_of_exponent_le hnreal
          (show (1 : ℝ) / 200 ≤ 1 by norm_num))
    have := hdimFactors.1
    push_cast at this
    linarith
  have hEsmall : E ≤ 1 / N ^ 2 := by
    calc
      _ ≤ 1 / N ^ 25 := hE
      _ ≤ 1 / N ^ 2 := by
        apply (div_le_div_iff₀ (by positivity) (by positivity)).2
        simpa only [one_mul] using
          (pow_le_pow_right₀ hnreal (by norm_num : 2 ≤ 25))
  have happroxTerm : (32 * N * (r : ℝ) *
      E) / N ≤ N ^ (-(1 : ℝ) / 2) := by
    have hsqrt : 32 ≤ N ^ ((1 : ℝ) / 2) := by
      simpa only [Real.sqrt_eq_rpow] using hlargeSqrt
    rw [show (32 * N * (r : ℝ) *
      E) / N =
        32 * (r : ℝ) * E by
        field_simp [ne_of_gt hnpos]]
    calc
      32 * (r : ℝ) * E ≤ 32 * N * (1 / N ^ 2) := by
        gcongr
      _ = 32 / N := by field_simp
      _ ≤ N ^ (-(1 : ℝ) / 2) := by
        apply (div_le_iff₀ hnpos).2
        rw [← Real.sqrt_eq_rpow] at hsqrt
        calc
          32 ≤ Real.sqrt N := hsqrt
          _ = N * N ^ (-(1 : ℝ) / 2) := by
            rw [Real.sqrt_eq_rpow, mul_comm N, ← Real.rpow_add_one hnpos.ne']
            congr 1
            norm_num
          _ = N ^ (-(1 : ℝ) / 2) * N := by ring
  have hexpIdentity : Real.exp (-21 * Real.log N) = N ^ (-21 : ℝ) := by
    rw [Real.rpow_def_of_pos hnpos]
    congr 1
    ring
  have hexpPow : Real.exp (-21 * Real.log N) ≤ N ^ (-(2 : ℝ)) := by
    rw [hexpIdentity]
    exact Real.rpow_le_rpow_of_exponent_le hnreal (by norm_num)
  have hexpTerm : (3 * N * Real.exp (-21 * Real.log N)) / N ≤
      N ^ (-(1 : ℝ) / 2) := by
    rw [show (3 * N * Real.exp (-21 * Real.log N)) / N =
      3 * Real.exp (-21 * Real.log N) by field_simp [ne_of_gt hnpos]]
    calc
      3 * Real.exp (-21 * Real.log N) ≤ 3 * N ^ (-(2 : ℝ)) :=
        mul_le_mul_of_nonneg_left hexpPow (by norm_num)
      _ ≤ N ^ (-(1 : ℝ) / 2) := by
        have hmul := mul_le_mul_of_nonneg_right hlargeExp
          (Real.rpow_nonneg hnpos.le (-(2 : ℝ)))
        calc
          3 * N ^ (-(2 : ℝ)) ≤
              N ^ ((3 : ℝ) / 2) * N ^ (-(2 : ℝ)) := hmul
          _ = N ^ (-(1 : ℝ) / 2) := by
            rw [← Real.rpow_add hnpos]
            congr 1
            norm_num
  have hbernDiv : hilbertBernsteinRadius
      (N * (128 * (2 * Real.exp (7 / 4)))) 8
      (((n : ℝ) ^ ((1 : ℝ) / 5)) / 2) / N ≤
        2 * N ^ (-(39 : ℝ) / 100) := by
    have hBernCast : hilbertBernsteinRadius
        (N * (128 * (2 * Real.exp (7 / 4)))) 8
        (((n : ℝ) ^ ((1 : ℝ) / 5)) / 2) ≤
          2 * N ^ ((61 : ℝ) / 100) := by
      simpa only [N] using hbern
    apply (div_le_iff₀ hnpos).2
    calc
      hilbertBernsteinRadius (N * (128 * (2 * Real.exp (7 / 4)))) 8
          (((n : ℝ) ^ ((1 : ℝ) / 5)) / 2) ≤
            2 * N ^ ((61 : ℝ) / 100) := hBernCast
      _ = (2 * N ^ (-(39 : ℝ) / 100)) * N := by
        rw [mul_assoc, ← Real.rpow_add_one hnpos.ne']
        congr 1
        norm_num
  have hhalfTo39 : N ^ (-(1 : ℝ) / 2) ≤ N ^ (-(39 : ℝ) / 100) :=
    Real.rpow_le_rpow_of_exponent_le hnreal (by norm_num)
  have happroxTerm' : (32 * N * (r : ℝ) *
      E) / N ≤
        N ^ (-(39 : ℝ) / 100) := happroxTerm.trans hhalfTo39
  have hexpTerm' : (3 * N * Real.exp (-21 * Real.log N)) / N ≤
      N ^ (-(39 : ℝ) / 100) := hexpTerm.trans hhalfTo39
  have hsumDiv :
      (hilbertBernsteinRadius
          (N * (128 * (2 * Real.exp (7 / 4)))) 8
          (((n : ℝ) ^ ((1 : ℝ) / 5)) / 2) +
        32 * N * (r : ℝ) *
          E +
        3 * N * Real.exp (-21 * Real.log N)) / N ≤
      4 * N ^ (-(39 : ℝ) / 100) := by
    rw [add_div, add_div]
    linarith [hbernDiv, happroxTerm', hexpTerm']
  have hsumNonneg : 0 ≤ (hilbertBernsteinRadius
      (N * (128 * (2 * Real.exp (7 / 4)))) 8
      (((n : ℝ) ^ ((1 : ℝ) / 5)) / 2) +
    32 * N * (r : ℝ) * E +
    3 * N * Real.exp (-21 * Real.log N)) / N := by
    unfold hilbertBernsteinRadius
    positivity
  have htotal :
      ((tau⁻¹ *
        (hilbertBernsteinRadius
            (N * (128 * (2 * Real.exp (7 / 4)))) 8
            (((n : ℝ) ^ ((1 : ℝ) / 5)) / 2) +
          32 * N * (r : ℝ) *
            E +
          3 * N * Real.exp (-21 * Real.log N))) / N) *
        Real.sqrt ((4 * dim / 3) * (Real.log delta⁻¹ + 1 / 2)) ≤
      4 * N ^ (-(1 : ℝ) / 4) := by
    calc
      _ = (tau⁻¹ * Real.sqrt ((4 * dim / 3) *
            (Real.log delta⁻¹ + 1 / 2))) *
          ((hilbertBernsteinRadius
              (N * (128 * (2 * Real.exp (7 / 4)))) 8
              (((n : ℝ) ^ ((1 : ℝ) / 5)) / 2) +
            32 * N * (r : ℝ) *
              E +
            3 * N * Real.exp (-21 * Real.log N)) / N) := by ring
      _ ≤ N ^ ((7 : ℝ) / 50) * (4 * N ^ (-(39 : ℝ) / 100)) :=
        mul_le_mul hfactor hsumDiv hsumNonneg (by positivity)
      _ = 4 * N ^ (-(1 : ℝ) / 4) := by
        rw [mul_left_comm, ← Real.rpow_add hnpos]
        congr 1
        norm_num
  have hcompare : 4 * N ^ (-(1 : ℝ) / 4) < N ^ (-(1 : ℝ) / 400) := by
    have hpow : 4 < N ^ ((99 : ℝ) / 400) := by linarith
    calc
      4 * N ^ (-(1 : ℝ) / 4) <
          N ^ ((99 : ℝ) / 400) * N ^ (-(1 : ℝ) / 4) :=
        mul_lt_mul_of_pos_right hpow (Real.rpow_pos_of_pos hnpos _)
      _ = N ^ (-(1 : ℝ) / 400) := by
        rw [← Real.rpow_add hnpos]
        congr 1
        norm_num
  have hfinal := htotal.trans_lt hcompare
  simpa only [N, dim, r, q, delta, M, tau, Nat.cast_mul] using hfinal


/-- The renewal-cutoff finite-rank radius fits the four-hundredth-power
cap for every fixed kick exponent; the confidence schedule is unchanged. -/
theorem eventually_initializationActualRenewalStrictHighRadius_lt_fourHundredthPower_of_logKick
    (target : RealTrigPolynomial) (Dnet : ℕ) (lambda : ℝ) {R D : ℝ}
    (hR : 2 ≤ R) (hD : 0 ≤ D) :
    ∀ᶠ n : ℕ in atTop,
      let r := logarithmicHiddenRank R n
      let q := logarithmicTailTolerance n (D + 5)
      let delta := q / 4
      let B := fullEntryGaussianTrainableThreshold n r q
      let A := Real.sqrt (n : ℝ) * B + 1
      let W := fullEntryGaussianOuterThreshold n r q
      let expansion := (Real.log (n : ℝ)) ^ lambda
      let d := analyticCurveNetTaylorDegree (41 + Dnet) n
      let L := analyticCurveNetPolynomialGridParameter 40 n
      let step := postKickMixedAnalyticCurveCanonicalStep
        target n r L B A W B expansion
      let M := generalDeltaStrictTailDegree n r delta 1 (1 / (n : ℝ) ^ 20)
      let tau := renewalScalePositiveStrictCutoff n r M
      (tau⁻¹ *
        (hilbertBernsteinRadius
            ((n : ℝ) * (128 * (2 * Real.exp (7 / 4)))) 8
            (((n : ℝ) ^ ((1 : ℝ) / 5)) / 2) +
          32 * (n : ℝ) * (r : ℝ) *
            postKickMixedAnalyticCurveCommonApproximationError
              target n r d B A W B step expansion +
          3 * (n : ℝ) * Real.exp (-21 * Real.log n)) / (n : ℝ)) *
        Real.sqrt ((4 * (((r + 1) * (M + 1) : ℕ) : ℝ) / 3) *
          (Real.log delta⁻¹ + 1 / 2)) < (n : ℝ) ^ (-(1 : ℝ) / 400) := by
  have hscalar := eventually_strictHighRenewalRadius_lt_of_approximationBudget hR hD
  have happrox := eventually_postKickMixedAnalyticCurveCommonApproximationError_le_scheduled_of_logKick
    target Dnet lambda (R := R) hD
  filter_upwards [hscalar, happrox] with n hscalar happrox
  dsimp only at hscalar happrox ⊢
  apply hscalar _ _ happrox
  unfold postKickMixedAnalyticCurveCommonApproximationError
  apply le_max_of_le_right
  dsimp [postKickAnalyticCurveGridApproximationError,
    postKickMixedAnalyticCurveCanonicalStep,
    initializationPostFirstKickAnalyticTaylorCoefficientRadius,
    initializationInitialAnalyticTaylorCoefficientRadius]
  positivity

/-- The already charged finite-rank Gaussian radius is below the amplitude
cap needed by the concrete frozen-high analytic coefficient budget. -/
theorem eventually_strictHighGaussianRadius_le_sqrt_width
    {R D : ℝ} (hR : 2 ≤ R) (hD : 0 ≤ D) :
    ∀ᶠ n : ℕ in atTop,
      let r := logarithmicHiddenRank R n
      let delta := logarithmicTailTolerance n (D + 5) / 4
      let M := generalDeltaStrictTailDegree n r delta 1 (1 / (n : ℝ) ^ 20)
      Real.sqrt ((4 * (((r + 1) * (M + 1) : ℕ) : ℝ) / 3) *
        (Real.log delta⁻¹ + 1 / 2)) ≤ Real.sqrt (n : ℝ) := by
  have hcap := eventually_positiveFineLowerCutoffFiniteRankRadius_le_hundredthPower hR hD
  filter_upwards [hcap, eventually_ge_atTop (1 : ℕ)] with n hcap hn
  dsimp only at hcap ⊢
  unfold initializationLowerCutoffFiniteRankGaussianRadius at hcap
  have hpow : (n : ℝ) ^ ((1 : ℝ) / 100) ≤ Real.sqrt (n : ℝ) := by
    rw [Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn) (by norm_num)
  linarith

#print axioms eventually_strictHighGaussianRadius_le_sqrt_width

/-- The fixed ambient-grid source-cross budget, uniformly over both analytic
coefficient balls, fits the actual finite-rank strict-high field radius. -/
theorem eventually_frozenHighAmbientRenewalRadius_lt_fourHundredthPower
    (Dnet : ℕ) {R D : ℝ} (hR : 2 ≤ R) (hD : 0 ≤ D) :
    ∀ᶠ n : ℕ in atTop,
      let r := logarithmicHiddenRank R n
      let delta := logarithmicTailTolerance n (D + 5) / 4
      let M := generalDeltaStrictTailDegree n r delta 1 (1 / (n : ℝ) ^ 20)
      let tau := renewalScalePositiveStrictCutoff n r M
      ∀ (cNew cOld : EuclideanSpace ℝ (Fin r))
        (aNew aOld : Fin n → EuclideanSpace ℝ (Fin r)),
      ‖cNew‖ + analyticSineColumnFrobeniusNorm aNew ≤ (n : ℝ) ^ 4 →
      ‖cOld‖ + analyticSineColumnFrobeniusNorm aOld ≤ (n : ℝ) ^ 4 →
      (tau⁻¹ *
        (hilbertBernsteinRadius
            ((n : ℝ) * (128 * (2 * Real.exp (7 / 4)))) 8
            (((n : ℝ) ^ ((1 : ℝ) / 5)) / 2) +
          16 * (n : ℝ) * (r : ℝ) *
            (analyticSineAmbientGridApproximationError n r
                (deterministicTubeRenewalTaylorDegree Dnet n) aNew
                (deterministicTubeRenewalGridStep n) +
              analyticSineAmbientGridApproximationError n r
                (deterministicTubeRenewalTaylorDegree Dnet n) aOld
                (deterministicTubeRenewalGridStep n)) +
          3 * (n : ℝ) * Real.exp (-21 * Real.log n)) / (n : ℝ)) *
        Real.sqrt ((4 * (((r + 1) * (M + 1) : ℕ) : ℝ) / 3) *
          (Real.log delta⁻¹ + 1 / 2)) < (n : ℝ) ^ (-(1 : ℝ) / 400) := by
  have hscalar := eventually_strictHighRenewalRadius_lt_of_approximationBudget hR hD
  have herror := eventually_analyticSineAmbientGridApproximationError_le_n25 Dnet R
  filter_upwards [hscalar, herror] with n hscalar herror
  dsimp only at hscalar herror ⊢
  intro cNew cOld aNew aOld hbudgetNew hbudgetOld
  have hnew := herror cNew aNew hbudgetNew
  have hold := herror cOld aOld hbudgetOld
  have hcap := hscalar (1 / (n : ℝ) ^ 25) (by positivity) le_rfl
  have hterm :
      16 * (n : ℝ) * (logarithmicHiddenRank R n : ℝ) *
        (analyticSineAmbientGridApproximationError n (logarithmicHiddenRank R n)
            (deterministicTubeRenewalTaylorDegree Dnet n) aNew
            (deterministicTubeRenewalGridStep n) +
          analyticSineAmbientGridApproximationError n (logarithmicHiddenRank R n)
            (deterministicTubeRenewalTaylorDegree Dnet n) aOld
            (deterministicTubeRenewalGridStep n)) ≤
      32 * (n : ℝ) * (logarithmicHiddenRank R n : ℝ) * (1 / (n : ℝ) ^ 25) := by
    calc
      _ ≤ 16 * (n : ℝ) * (logarithmicHiddenRank R n : ℝ) *
          (2 / (n : ℝ) ^ 25) :=
        mul_le_mul_of_nonneg_left
          (by convert add_le_add hnew hold using 1 <;> ring) (by positivity)
      _ = _ := by ring
  have htau : 0 ≤ (renewalScalePositiveStrictCutoff n (logarithmicHiddenRank R n)
      (generalDeltaStrictTailDegree n (logarithmicHiddenRank R n)
        (logarithmicTailTolerance n (D + 5) / 4) 1 (1 / (n : ℝ) ^ 20)))⁻¹ := by
    unfold renewalScalePositiveStrictCutoff
    positivity
  apply lt_of_le_of_lt _ hcap
  exact mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left
        (add_le_add (add_le_add le_rfl hterm) le_rfl) htau)
      (Nat.cast_nonneg n)) (Real.sqrt_nonneg _)

#print axioms eventually_strictHighRenewalRadius_lt_of_approximationBudget
#print axioms eventually_frozenHighAmbientRenewalRadius_lt_fourHundredthPower

/-- The actual positive-cutoff strict-high theorem's scalar radius condition
is eventually satisfied at the paper's `n^-1/400` tube scale.  This theorem
uses the literal manuscript schedule: `tau = n^-1/8 / sqrt(dim)`,
`x = n^(1/5) / 2`, and the canonical logarithmic-degree net. -/
theorem eventually_initializationActualRenewalStrictHighRadius_lt_fourHundredthPower
    (target : RealTrigPolynomial) (Dnet : ℕ) {R D : ℝ}
    (hR : 2 ≤ R) (hD : 0 ≤ D) :
    ∀ᶠ n : ℕ in atTop,
      let r := logarithmicHiddenRank R n
      let q := logarithmicTailTolerance n (D + 5)
      let delta := q / 4
      let B := fullEntryGaussianTrainableThreshold n r q
      let A := Real.sqrt (n : ℝ) * B + 1
      let W := fullEntryGaussianOuterThreshold n r q
      let expansion := (Real.log (n : ℝ)) ^ (manuscriptLambdaExponent (D + 4) 1 1)
      let d := analyticCurveNetTaylorDegree (41 + Dnet) n
      let L := analyticCurveNetPolynomialGridParameter 40 n
      let step := postKickMixedAnalyticCurveCanonicalStep
        target n r L B A W B expansion
      let M := generalDeltaStrictTailDegree n r delta 1 (1 / (n : ℝ) ^ 20)
      let tau := renewalScalePositiveStrictCutoff n r M
      (tau⁻¹ *
        (hilbertBernsteinRadius
            ((n : ℝ) * (128 * (2 * Real.exp (7 / 4)))) 8
            (((n : ℝ) ^ ((1 : ℝ) / 5)) / 2) +
          32 * (n : ℝ) * (r : ℝ) *
            postKickMixedAnalyticCurveCommonApproximationError
              target n r d B A W B step expansion +
          3 * (n : ℝ) * Real.exp (-21 * Real.log n)) / (n : ℝ)) *
        Real.sqrt ((4 * (((r + 1) * (M + 1) : ℕ) : ℝ) / 3) *
          (Real.log delta⁻¹ + 1 / 2)) < (n : ℝ) ^ (-(1 : ℝ) / 400) :=
  eventually_initializationActualRenewalStrictHighRadius_lt_fourHundredthPower_of_logKick target Dnet
    (manuscriptLambdaExponent (D + 4) 1 1) hR hD


/-- The canonical frozen-high candidate tail has no external renewal,
coefficient, cross-operator or scalar-radius premise. The selected geometric
separation and the failure of the sample event supplying it remain explicit. -/
theorem eventually_measure_frozenHighCandidateField_bad_le_fixedAmbientBudget
    (target : RealTrigPolynomial) (Dnet : ℕ) {R D lambda : ℝ}
    (hR : 2 ≤ R) (hD : 0 ≤ D) :
    ∀ᶠ n : ℕ in atTop,
      let r := logarithmicHiddenRank R n
      let q := logarithmicTailTolerance n (D + 5)
      let delta := q / 4
      let M := generalDeltaStrictTailDegree n r delta 1 (1 / (n : ℝ) ^ 20)
      let tau := renewalScalePositiveStrictCutoff n r M
      let expansion := (Real.log (n : ℝ)) ^ lambda
      let B := fullEntryGaussianTrainableThreshold n r q
      let W := fullEntryGaussianOuterThreshold n r q
      let renewalGood := initializationPostKickHilbertRenewalGoodEvent n r
        (deterministicTubeRenewalTaylorDegree Dnet n) (deterministicTubeRenewalGridParameter n)
        B B W B ((n : ℝ) ^ 5) ((n : ℝ) ^ 5) (deterministicTubeRenewalGridStep n)
        ((n : ℝ) ^ ((1 : ℝ) / 5) / 2)
      let G := Real.sqrt ((4 * (((r + 1) * (M + 1) : ℕ) : ℝ) / 3) *
        (Real.log delta⁻¹ + 1 / 2))
      ∀ (shell : Set (NonAmplitudeEnvironment n r)), MeasurableSet shell →
      ∀ (sampleGood : Set (InitializationCoordinate n r → ℝ)) (sourceFailure : ℝ),
      0 ≤ sourceFailure →
      (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
        sampleGoodᶜ ≤ ENNReal.ofReal sourceFailure →
      ∀ c U : ℝ, 0 < c → U / (6 * Real.sqrt (r : ℝ)) ≤ (n : ℝ) ^ 2 →
      5000 * Real.log n ≤ 36 * c ^ 2 →
      (∀ z : InitializationCoordinate n r → ℝ,
        nonAmplitudeEnvironmentTuple n r z ∈ shell → z ∈ sampleGood → z ∈ renewalGood →
        let high := (sourceActualCompressionStrictHighProjectionMatrix (M := M)
          (nonAmplitudeEnvironmentTuple n r z) tau).toEuclideanLin
            (initializationStandardizedOutputAmplitudeEuclideanVector n r z)
        ‖high‖ ≤ G →
        let frozen := initializationPostFirstKickStrictFrozenHighSample
          (nonAmplitudeEnvironmentTuple n r z) high
        (∀ xy : deterministicTubeRenewalSourceSquare,
          c ≤ Real.sqrt (∑ i,
            (initializationPostFirstKickHiddenCurveContinuousMap target expansion frozen xy.1.1 i -
              initializationInitialHiddenCurveContinuousMap frozen xy.2.1 i) ^ 2) /
            Real.sqrt (r : ℝ)) ∧
        (∀ xy : deterministicTubeRenewalSourceSquare,
          Real.sqrt (∑ i,
            (initializationPostFirstKickHiddenCurveContinuousMap target expansion frozen xy.1.1 i -
              initializationInitialHiddenCurveContinuousMap frozen xy.2.1 i) ^ 2) /
            Real.sqrt (r : ℝ) ≤ U)) →
      (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
        {z | nonAmplitudeEnvironmentTuple n r z ∈ shell ∧
          (n : ℝ) ^ (-(1 : ℝ) / 400) < ‖initializationPostKickFrozenHighCandidateField
            target (n := n) (r := r) (M := M) (etaKick n r expansion) tau z‖} ≤
        ENNReal.ofReal (sourceFailure +
          (q + ((n : ℝ) ^ (20 : ℝ))⁻¹ +
            Real.exp (-((n : ℝ) ^ ((1 : ℝ) / 5) / 4)))) + ENNReal.ofReal delta := by
  have hrenewal := eventually_measureReal_fixedAmbientRenewalGoodEvent_compl_le Dnet hR hD
  have hcross := eventually_norm_frozenHighCandidateSourceCross_le_fixedAmbientBudget
    target Dnet (lambda := lambda) hR hD
  have hscalar := eventually_strictHighRenewalRadius_lt_of_approximationBudget hR hD
  have hnorm := eventually_strictHighGaussianRadius_le_sqrt_width hR hD
  have hsmall := eventually_logarithmicTailTolerance_lt
    (show 0 < D + 5 by linarith) zero_lt_one
  filter_upwards [hrenewal, hcross, hscalar, hnorm, hsmall,
    eventually_ge_atTop (2 : ℕ)] with n hrenewal hcross hscalar hnorm hsmall hn
  dsimp only at hrenewal hcross hscalar hnorm ⊢
  intro shell hshell sampleGood sourceFailure hsource0 hsource c U hc hprefactor hmargin hgeometry
  let r := logarithmicHiddenRank R n
  let q := logarithmicTailTolerance n (D + 5)
  let delta := q / 4
  let M := generalDeltaStrictTailDegree n r delta 1 (1 / (n : ℝ) ^ 20)
  let tau := renewalScalePositiveStrictCutoff n r M
  let expansion := (Real.log (n : ℝ)) ^ lambda
  let B := fullEntryGaussianTrainableThreshold n r q
  let W := fullEntryGaussianOuterThreshold n r q
  let renewalGood := initializationPostKickHilbertRenewalGoodEvent n r
    (deterministicTubeRenewalTaylorDegree Dnet n) (deterministicTubeRenewalGridParameter n)
    B B W B ((n : ℝ) ^ 5) ((n : ℝ) ^ 5) (deterministicTubeRenewalGridStep n)
    ((n : ℝ) ^ ((1 : ℝ) / 5) / 2)
  let renewalFailure := q + ((n : ℝ) ^ (20 : ℝ))⁻¹ +
    Real.exp (-((n : ℝ) ^ ((1 : ℝ) / 5) / 4))
  let C := (hilbertBernsteinRadius ((n : ℝ) * (128 * (2 * Real.exp (7 / 4)))) 8
    ((n : ℝ) ^ ((1 : ℝ) / 5) / 2) + 32 * (n : ℝ) * (r : ℝ) * (1 / (n : ℝ) ^ 25) +
    3 * (n : ℝ) * Real.exp (-21 * Real.log n)) / (n : ℝ)
  have hq0 : 0 < q := logarithmicTailTolerance_pos (by omega : 1 < n) (D + 5)
  have hdelta : 0 < delta := div_pos hq0 (by norm_num)
  have hdeltaOne : delta ≤ 1 := by dsimp only [delta, q]; linarith
  have hC0 : 0 ≤ C := by dsimp [C, hilbertBernsteinRadius]; positivity
  have hrenewal0 : 0 ≤ renewalFailure := by dsimp [renewalFailure]; positivity
  have hledger : (initializationProbabilitySpace n r :
      Measure (InitializationCoordinate n r → ℝ)) renewalGoodᶜ ≤
      ENNReal.ofReal renewalFailure := by
    rw [← ENNReal.ofReal_toReal (measure_ne_top _ _)]
    exact ENNReal.ofReal_le_ofReal hrenewal
  apply measure_initializationPostKickFrozenHighCandidateField_badEvent_le_of_sampleGood_and_amplitudeBound
    target (by omega : n ≠ 0) (etaKick n r expansion) tau
    ((n : ℝ) ^ (-(1 : ℝ) / 400)) C
    (renewalScalePositiveStrictCutoff_pos n r M (by omega)) hC0
    shell hshell sampleGood renewalGood sourceFailure renewalFailure delta
    hsource0 hrenewal0 hsource hledger hdelta hdeltaOne
  · intro z hzShell hzGood hzRenewal hamp
    have hgeom := hgeometry z hzShell hzGood hzRenewal hamp
    exact hcross M z _ (hamp.trans hnorm) hzRenewal c U hc hprefactor hmargin
      hgeom.1 hgeom.2
  · have hbound := hscalar (1 / (n : ℝ) ^ 25) (by positivity) le_rfl
    dsimp only [C, tau, M, delta, q, r]
    convert hbound using 1 <;> ring

#print axioms eventually_measure_frozenHighCandidateField_bad_le_fixedAmbientBudget

end

end MMNNTrain

#print axioms MMNNTrain.eventually_postKickMixedAnalyticCurveCommonApproximationError_le_scheduled_of_logKick
#print axioms MMNNTrain.eventually_initializationActualRenewalStrictHighRadius_lt_fourHundredthPower_of_logKick
