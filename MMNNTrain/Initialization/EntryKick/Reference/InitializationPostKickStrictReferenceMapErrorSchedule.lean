import MMNNTrain.Initialization.EntryKick.Reference.InitializationPostKickStrictReferenceHighBlockErrorShellCharge
import MMNNTrain.Initialization.Reference.InitializationPositiveStrictLocalizedDegreeSubpower
import MMNNTrain.Initialization.EntryEvent.InitializationFullEntryGaussianTrainableUniformBound
import MMNNTrain.Initialization.Reference.InitializationStrictLocalizedCovarianceFineScheduledLedger
import MMNNTrain.Initialization.Reference.InitializationPositiveStrictLocalizedProjectionErrorScale
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# The strict-reference map-error scalar on the paper schedule

The full-entry Gaussian caps, canonical positive-cutoff high-source radius,
and manuscript kick expansion make the shell-local map-error scale smaller
than the `n^(-1/9)` reference-map tolerance.  This is only the scalar
calibration for the already-proved shell-local charge; it does not replace
the event or shell hypotheses in that charge.
-/

namespace MMNNTrain

open Filter Topology MeasureTheory Set
open scoped ENNReal

noncomputable section

/-- For the literal logarithmic-rank/full-entry schedule, the scalar in the
strict-high and strict-complement map-error charge is eventually at most the
`n^(-1/9)` map tolerance used in the manuscript.  The high-source radius is
the existing finite-rank radius for `delta=q/4` and the canonical general-
delta Taylor degree; no radius or degree is replaced by a desired rate. -/
theorem eventually_initializationPostFirstKickStrictReferenceMapErrorScale_le_ninthPower
    (target : RealTrigPolynomial) {R D : ℝ} (hR : 2 ≤ R) (hD : 0 ≤ D) :
    ∀ᶠ n : ℕ in atTop,
      let r := logarithmicHiddenRank R n
      let q := logarithmicTailTolerance n (D + 5)
      let delta := q / 4
      let B := fullEntryGaussianTrainableThreshold n r q
      let A := Real.sqrt (n : ℝ) * B + 1
      let W := fullEntryGaussianOuterThreshold n r q
      let expansion := (Real.log (n : ℝ)) ^ (manuscriptLambdaExponent (D + 4) 1 1)
      let M := generalDeltaStrictTailDegree n r delta 1 (1 / (n : ℝ) ^ 20)
      let highRadius := initializationStrictHighFiniteRankGaussianSourceRadius r M W delta
      initializationPostFirstKickStrictReferenceMapErrorScale (n := n) (r := r)
        target expansion B A W
        highRadius (1 / (n : ℝ) ^ 10) ≤ 1 / (n : ℝ) ^ (1 / 9 : ℝ) := by
  have hhigh := eventually_positiveStrictLocalizedHighSourceRadius_le_fortiethPower
    hR hD
  have hB := eventually_fullEntryGaussianTrainableThreshold_logarithmicRank_le_two
    (R := R) (D := D + 5) (by linarith)
  have hW := eventually_fullEntryGaussianOuterThreshold_logarithmicRank_le_two
    hR (by linarith : 0 < D + 5)
  have hrank := eventually_logarithmicHiddenRank_cast_le_two_mul (R := R)
  have hexpansion := eventually_manuscriptDiskKickExpansion_le_width D
  have htarget : ∀ᶠ n : ℕ in atTop, target.coefficientSum ≤ (n : ℝ) :=
    tendsto_natCast_atTop_atTop.eventually
      (eventually_ge_atTop target.coefficientSum)
  filter_upwards [eventually_ge_atTop (144 : ℕ), hhigh, hB, hW, hrank,
    hexpansion, htarget] with n hn hhigh hB hW hrank hexpansion htarget
  dsimp only at hhigh hB hW hrank hexpansion htarget ⊢
  let N : ℝ := n
  let r := logarithmicHiddenRank R n
  let q := logarithmicTailTolerance n (D + 5)
  let delta := q / 4
  let B := fullEntryGaussianTrainableThreshold n r q
  let A := Real.sqrt N * B + 1
  let W := fullEntryGaussianOuterThreshold n r q
  let expansion := (Real.log N) ^ (manuscriptLambdaExponent (D + 4) 1 1)
  let M := generalDeltaStrictTailDegree n r delta 1 (1 / N ^ 20)
  let highRadius := initializationStrictHighFiniteRankGaussianSourceRadius r M W delta
  let complementRadius : ℝ := 1 / N ^ 10
  have hnN : 144 ≤ N := by dsimp [N]; exact_mod_cast hn
  have hn1 : 1 ≤ N := by linarith
  have hn2 : 2 ≤ N := by linarith
  have hnpos : 0 < N := by linarith
  have hB' : B ≤ 2 := by simpa only [B, r, q] using hB
  have hW' : W ≤ 2 := by simpa only [W, r, q] using hW
  have hrank' : (r : ℝ) ≤ 2 * N := by
    simpa only [r, N] using hrank
  have hexpansion' : |expansion| ≤ N := by
    simpa only [expansion, N] using hexpansion
  have hhigh' : highRadius ≤ N ^ ((1 : ℝ) / 40) := by
    simpa only [highRadius, r, q, delta, W, M, N] using hhigh
  have hhighN : highRadius ≤ N := by
    calc
      highRadius ≤ N ^ ((1 : ℝ) / 40) := hhigh'
      _ ≤ N := by
        calc
          N ^ ((1 : ℝ) / 40) ≤ N ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num)
          _ = N := Real.rpow_one N
  have hcoeff : target.coefficientSum ≤ N := by
    simpa only [N] using htarget
  have hsqrtN : Real.sqrt N ≤ N :=
    Real.sqrt_le_self_iff.mpr (Or.inr (by linarith))
  have hW0 : 0 ≤ W := by
    dsimp only [W, fullEntryGaussianOuterThreshold]
    exact Real.sqrt_nonneg _
  have hB0 : 0 ≤ B := by
    dsimp only [B, fullEntryGaussianTrainableThreshold]
    exact Real.sqrt_nonneg _
  have hA : A ≤ 3 * N := by
    dsimp only [A]
    have hmul : Real.sqrt N * B ≤ N * 2 :=
      mul_le_mul hsqrtN hB' (Real.sqrt_nonneg _) (by positivity)
    nlinarith
  have hA0 : 0 ≤ A := by dsimp only [A]; positivity
  have hnA : N * A ≤ 3 * N ^ 2 := by
    calc
      N * A ≤ N * (3 * N) := mul_le_mul_of_nonneg_left hA (by positivity)
      _ = 3 * N ^ 2 := by ring
  have hrW : (r : ℝ) * W ≤ 4 * N := by
    calc
      (r : ℝ) * W ≤ (2 * N) * 2 :=
        mul_le_mul hrank' hW' hW0 (by positivity)
      _ = 4 * N := by ring
  have hr0 : 0 ≤ (r : ℝ) := Nat.cast_nonneg _
  have hroot : Real.sqrt (r : ℝ) ≤ N := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity, ?_⟩
    have h2N : 2 * N ≤ N ^ 2 := by
      nlinarith [mul_nonneg (le_of_lt hnpos) (sub_nonneg.mpr hn2)]
    exact hrank'.trans h2N
  have hrootExp : Real.sqrt (r : ℝ) * |expansion| ≤ N ^ 2 := by
    calc
      Real.sqrt (r : ℝ) * |expansion| ≤ N * N :=
        mul_le_mul hroot hexpansion' (abs_nonneg _) (by positivity)
      _ = N ^ 2 := by ring
  have hcomp0 : 0 ≤ complementRadius := by dsimp [complementRadius]; positivity
  have hcomp1 : complementRadius ≤ 1 := by
    dsimp only [complementRadius]
    apply (div_le_iff₀ (by positivity : 0 < N ^ 10)).2
    simpa only [one_mul] using (one_le_pow₀ hn1 (n := 10))
  have hcoeff0 : 0 ≤ target.coefficientSum := target.coefficientSum_nonneg
  have hhigh0 : 0 ≤ highRadius := by
    dsimp only [highRadius, initializationStrictHighFiniteRankGaussianSourceRadius,
      initializationStrictHighFiniteRankGaussianAmplitudeRadius]
    exact add_nonneg (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) (by norm_num)
  have hbracket : B + target.coefficientSum + 2 * highRadius +
      complementRadius ≤ 6 * N := by
    linarith
  have hbracket0 : 0 ≤ B + target.coefficientSum + 2 * highRadius +
      complementRadius := by positivity
  have hscale :
      initializationPostFirstKickStrictReferenceMapErrorScale (n := n) (r := r)
        target expansion B A W
        highRadius complementRadius ≤
        (3 * N ^ 2) * (4 * N *
          (N ^ 2 * (2 * complementRadius * (6 * N)))) := by
    unfold initializationPostFirstKickStrictReferenceMapErrorScale
    have hrootComp :
        (Real.sqrt (r : ℝ) * |expansion|) *
          (2 * complementRadius * (B + target.coefficientSum +
            2 * highRadius + complementRadius)) ≤
        N ^ 2 * (2 * complementRadius * (6 * N)) := by
      calc
        _ ≤ N ^ 2 *
            (2 * complementRadius *
              (B + target.coefficientSum + 2 * highRadius + complementRadius)) :=
          mul_le_mul_of_nonneg_right hrootExp (by positivity)
        _ ≤ N ^ 2 * (2 * complementRadius * (6 * N)) := by
          apply mul_le_mul_of_nonneg_left
          · exact mul_le_mul_of_nonneg_left hbracket (by positivity)
          · positivity
    have hrowRoot :
        (r : ℝ) * W *
          ((Real.sqrt (r : ℝ) * |expansion|) *
            (2 * complementRadius *
              (B + target.coefficientSum + 2 * highRadius + complementRadius))) ≤
        4 * N * (N ^ 2 * (2 * complementRadius * (6 * N))) := by
      exact mul_le_mul hrW hrootComp (by positivity) (by positivity)
    exact mul_le_mul hnA hrowRoot (by positivity) (by positivity)
  have hscale' :
      initializationPostFirstKickStrictReferenceMapErrorScale (n := n) (r := r)
        target expansion B A W
        highRadius complementRadius ≤ 144 / N ^ 4 := by
    calc
      _ ≤ (3 * N ^ 2) *
          (4 * N * (N ^ 2 * (2 * complementRadius * (6 * N)))) := hscale
      _ = 144 / N ^ 4 := by
        dsimp only [complementRadius]
        field_simp [ne_of_gt hnpos]
        <;> ring
  have hn35 : (144 : ℝ) ≤ N ^ ((35 : ℝ) / 9) := by
    have hcubeR : Real.rpow N 3 ≤ Real.rpow N ((35 : ℝ) / 9) :=
      Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num)
    have hcube : N ^ 3 ≤ N ^ ((35 : ℝ) / 9) := by
      rw [← Real.rpow_natCast]
      exact hcubeR
    have hNcube : N ≤ N ^ 3 := by
      have hsq : (1 : ℝ) ≤ N ^ 2 := one_le_pow₀ hn1 (n := 2)
      calc
        N = N * 1 := by ring
        _ ≤ N * N ^ 2 := mul_le_mul_of_nonneg_left hsq (by positivity)
        _ = N ^ 3 := by ring
    have hNcube' : 144 ≤ N ^ 3 := hnN.trans hNcube
    exact hNcube'.trans hcube
  have hfinal : 144 / N ^ 4 ≤ 1 / N ^ (1 / 9 : ℝ) := by
    apply (div_le_div_iff₀ (by positivity : 0 < N ^ 4)
      (Real.rpow_pos_of_pos hnpos _)).2
    have hmul := mul_le_mul_of_nonneg_right hn35
      (Real.rpow_nonneg (le_of_lt hnpos) ((1 : ℝ) / 9))
    have heq : N ^ ((35 : ℝ) / 9) * N ^ (1 / 9 : ℝ) = N ^ 4 := by
      rw [← Real.rpow_add hnpos]
      rw [show (35 : ℝ) / 9 + (1 : ℝ) / 9 = (4 : ℝ) by norm_num]
      exact Real.rpow_natCast N 4
    rw [heq] at hmul
    simpa only [one_mul] using hmul
  exact hscale'.trans hfinal

/-- The finite-rank map-error estimate holds for any fixed logarithmic kick exponent,
independently of the confidence exponent used to charge the exceptional event. -/
theorem eventually_initializationPostFirstKickStrictHighMapErrorScale_logKick_le_fourHundredthPower
    (target : RealTrigPolynomial) (lambda : ℝ) {R D : ℝ} (hR : 2 ≤ R) (hD : 0 ≤ D) :
    ∀ᶠ n : ℕ in atTop,
      let r := logarithmicHiddenRank R n
      let q := logarithmicTailTolerance n (D + 5)
      let delta := q / 4
      let B := fullEntryGaussianTrainableThreshold n r q
      let W := fullEntryGaussianOuterThreshold n r q
      let expansion := (Real.log (n : ℝ)) ^ lambda
      let M := generalDeltaStrictTailDegree n r delta 1 (1 / (n : ℝ) ^ 20)
      let highRadius := initializationStrictHighFiniteRankGaussianSourceRadius r M W delta
      let amplitudeRadius := initializationStrictHighFiniteRankGaussianAmplitudeRadius r M delta
      initializationPostFirstKickStrictHighMapErrorScale (n := n) (r := r)
        target expansion B W highRadius
        ((n : ℝ) ^ (-(1 : ℝ) / 10)) amplitudeRadius ≤
        (n : ℝ) ^ (-(1 : ℝ) / 400) := by
  have hhigh := eventually_positiveStrictLocalizedHighSourceRadius_le_fortiethPower hR hD
  have hB := eventually_fullEntryGaussianTrainableThreshold_logarithmicRank_le_two
    (R := R) (D := D + 5) (by linarith)
  have hW := eventually_fullEntryGaussianOuterThreshold_logarithmicRank_le_two
    hR (by linarith : 0 < D + 5)
  have hrank := eventually_logarithmicHiddenRank_succ_le_subpower R
    (1 / 100) (by norm_num)
  have hexp := eventually_abs_log_rpow_le_fortiethPower lambda
  have htarget : ∀ᶠ n : ℕ in atTop,
      target.coefficientSum ≤ (n : ℝ) ^ ((1 : ℝ) / 40) :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 40)).comp
      tendsto_natCast_atTop_atTop |>.eventually
        (eventually_ge_atTop target.coefficientSum)
  have hlarge01 : ∀ᶠ n : ℕ in atTop, 2 ≤ (n : ℝ) ^ ((1 : ℝ) / 100) :=
    ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 100)).comp
      tendsto_natCast_atTop_atTop).eventually (eventually_ge_atTop 2)
  have hlarge400 : ∀ᶠ n : ℕ in atTop, 20 ≤ (n : ℝ) ^ ((1 : ℝ) / 400) :=
    ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 400)).comp
      tendsto_natCast_atTop_atTop).eventually (eventually_ge_atTop 20)
  filter_upwards [hhigh, hB, hW, hrank, hexp, htarget, hlarge01,
    hlarge400, eventually_ge_atTop 2] with
      n hhigh hB hW hrank hexp htarget hlarge01 hlarge400 hn
  dsimp only at hhigh hB hW hrank hexp htarget ⊢
  let N : ℝ := n
  let r := logarithmicHiddenRank R n
  let q := logarithmicTailTolerance n (D + 5)
  let delta := q / 4
  let B := fullEntryGaussianTrainableThreshold n r q
  let W := fullEntryGaussianOuterThreshold n r q
  let expansion := (Real.log N) ^ lambda
  let M := generalDeltaStrictTailDegree n r delta 1 (1 / N ^ 20)
  let highRadius := initializationStrictHighFiniteRankGaussianSourceRadius r M W delta
  let amplitudeRadius := initializationStrictHighFiniteRankGaussianAmplitudeRadius r M delta
  let complementRadius := N ^ (-(1 : ℝ) / 10)
  have hn1 : 1 ≤ N := by dsimp only [N]; exact_mod_cast (show 1 ≤ n by omega)
  have hnpos : 0 < N := by linarith
  have hlarge01' : 2 ≤ N ^ ((1 : ℝ) / 100) := by
    simpa only [N] using hlarge01
  have hlarge400' : 20 ≤ N ^ ((1 : ℝ) / 400) := by
    simpa only [N] using hlarge400
  have hB' : B ≤ 2 := by simpa only [B, r, q] using hB
  have hW' : W ≤ 2 := by simpa only [W, r, q] using hW
  have hrank' : (r : ℝ) ≤ N ^ ((1 : ℝ) / 100) := by
    calc
      (r : ℝ) ≤ ((r + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ r
      _ ≤ N ^ ((1 : ℝ) / 100) := by simpa only [r, N] using hrank
  have hN01le025 : N ^ ((1 : ℝ) / 100) ≤ N ^ ((1 : ℝ) / 40) :=
    Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num)
  have hsqrtRank : Real.sqrt (r : ℝ) ≤ N ^ ((1 : ℝ) / 100) := by
    calc
      Real.sqrt (r : ℝ) ≤ Real.sqrt (N ^ ((1 : ℝ) / 100)) :=
        Real.sqrt_le_sqrt hrank'
      _ ≤ N ^ ((1 : ℝ) / 100) :=
        Real.sqrt_le_self_iff.mpr (Or.inr (by linarith [hlarge01']))
  have hW0 : 0 ≤ W := by
    dsimp only [W, fullEntryGaussianOuterThreshold]
    exact Real.sqrt_nonneg _
  have hrW : (r : ℝ) * W ≤ 2 * N ^ ((1 : ℝ) / 100) := by
    calc
      (r : ℝ) * W ≤ N ^ ((1 : ℝ) / 100) * W :=
        mul_le_mul_of_nonneg_right hrank' hW0
      _ ≤ N ^ ((1 : ℝ) / 100) * 2 :=
        mul_le_mul_of_nonneg_left hW' (by positivity)
      _ = 2 * N ^ ((1 : ℝ) / 100) := by ring
  have hexpansion : |expansion| ≤ N ^ ((1 : ℝ) / 40) := by
    simpa only [expansion, N] using hexp
  have htarget' : target.coefficientSum ≤ N ^ ((1 : ℝ) / 40) := by
    simpa only [N] using htarget
  have hhigh' : highRadius ≤ N ^ ((1 : ℝ) / 40) := by
    simpa only [highRadius, r, q, delta, W, M, N] using hhigh
  have hcomp : complementRadius ≤ N ^ (-(1 : ℝ) / 10) := by
    rfl
  have hbracket : B + target.coefficientSum + 2 * highRadius + complementRadius ≤
      5 * N ^ ((1 : ℝ) / 40) := by
    have hcompSmall : complementRadius ≤ N ^ ((1 : ℝ) / 40) := by
      exact le_trans hcomp (Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num))
    have hBsmall : B ≤ N ^ ((1 : ℝ) / 40) := hB'.trans (hlarge01'.trans hN01le025)
    linarith
  have hB0 : 0 ≤ B := by
    dsimp only [B, fullEntryGaussianTrainableThreshold]
    exact Real.sqrt_nonneg _
  have hhigh0 : 0 ≤ highRadius := by
    dsimp only [highRadius, initializationStrictHighFiniteRankGaussianSourceRadius,
      initializationStrictHighFiniteRankGaussianAmplitudeRadius]
    exact add_nonneg (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) (by norm_num)
  have hcomp0 : 0 ≤ complementRadius := by positivity
  have hbracket0 : 0 ≤ B + target.coefficientSum + 2 * highRadius + complementRadius :=
    add_nonneg (add_nonneg (add_nonneg hB0 target.coefficientSum_nonneg)
      (mul_nonneg (by norm_num) hhigh0)) hcomp0
  have hamp' : amplitudeRadius ≤ N ^ ((1 : ℝ) / 40) := by
    have hfactor : 1 ≤ Real.sqrt (1 + (r : ℝ) * W ^ 2) := by
      have harg : 1 ≤ 1 + (r : ℝ) * W ^ 2 :=
        le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg r) (sq_nonneg W))
      simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt harg
    have hamp0 : 0 ≤ amplitudeRadius := by
      unfold amplitudeRadius initializationStrictHighFiniteRankGaussianAmplitudeRadius
      exact Real.sqrt_nonneg _
    have hAmpLeHigh : amplitudeRadius ≤ highRadius := by
      dsimp only [highRadius, amplitudeRadius,
        initializationStrictHighFiniteRankGaussianSourceRadius]
      have hmul := mul_le_mul_of_nonneg_right hfactor hamp0
      linarith
    exact hAmpLeHigh.trans hhigh'
  have hscale :
      initializationPostFirstKickStrictHighMapErrorScale (n := n) (r := r)
        target expansion B W highRadius
        complementRadius amplitudeRadius ≤ 20 * N ^ (-(1 : ℝ) / 200) := by
    unfold initializationPostFirstKickStrictHighMapErrorScale
    have hrootExp :
        Real.sqrt (r : ℝ) * |expansion| ≤
          N ^ ((1 : ℝ) / 100) * N ^ ((1 : ℝ) / 40) :=
      mul_le_mul hsqrtRank hexpansion (abs_nonneg _) (by positivity)
    have hrootFactor :
        (Real.sqrt (r : ℝ) * |expansion|) *
          (2 * complementRadius *
            (B + target.coefficientSum + 2 * highRadius + complementRadius)) ≤
        (N ^ ((1 : ℝ) / 100) * N ^ ((1 : ℝ) / 40)) *
          (2 * complementRadius *
            (B + target.coefficientSum + 2 * highRadius + complementRadius)) :=
      mul_le_mul_of_nonneg_right hrootExp (by positivity)
    have hcompBracket :
        2 * complementRadius *
          (B + target.coefficientSum + 2 * highRadius + complementRadius) ≤
        2 * N ^ (-(1 : ℝ) / 10) * (5 * N ^ ((1 : ℝ) / 40)) := by
      apply mul_le_mul
      · exact mul_le_mul_of_nonneg_left hcomp (by norm_num)
      · exact hbracket
      · exact hbracket0
      · positivity
    have hscaleProducts :
        amplitudeRadius * ((r : ℝ) * W *
          ((Real.sqrt (r : ℝ) * |expansion|) *
            (2 * complementRadius *
              (B + target.coefficientSum + 2 * highRadius + complementRadius)))) ≤
        N ^ ((1 : ℝ) / 40) *
          (2 * N ^ ((1 : ℝ) / 100) *
            ((N ^ ((1 : ℝ) / 100) * N ^ ((1 : ℝ) / 40)) *
              (2 * N ^ (-(1 : ℝ) / 10) * (5 * N ^ ((1 : ℝ) / 40))))) := by
      calc
        _ ≤ N ^ ((1 : ℝ) / 40) * ((r : ℝ) * W *
            ((Real.sqrt (r : ℝ) * |expansion|) *
              (2 * complementRadius *
                (B + target.coefficientSum + 2 * highRadius + complementRadius)))) :=
          mul_le_mul_of_nonneg_right hamp' (by positivity)
        _ ≤ N ^ ((1 : ℝ) / 40) *
            (2 * N ^ ((1 : ℝ) / 100) *
              ((Real.sqrt (r : ℝ) * |expansion|) *
                (2 * complementRadius *
                  (B + target.coefficientSum + 2 * highRadius + complementRadius)))) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right hrW (by positivity)) (by positivity)
        _ ≤ N ^ ((1 : ℝ) / 40) *
            (2 * N ^ ((1 : ℝ) / 100) *
              ((N ^ ((1 : ℝ) / 100) * N ^ ((1 : ℝ) / 40)) *
                (2 * complementRadius *
                  (B + target.coefficientSum + 2 * highRadius + complementRadius)))) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left
              hrootFactor (by positivity))
            (by positivity)
        _ ≤ _ :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left hcompBracket (by positivity)) (by positivity))
            (by positivity)
    calc
      _ ≤ _ := hscaleProducts
      _ = _ := by
        have hpow :
            N ^ ((1 : ℝ) / 40) * N ^ ((1 : ℝ) / 100) *
              N ^ ((1 : ℝ) / 100) * N ^ ((1 : ℝ) / 40) *
              N ^ (-(1 : ℝ) / 10) * N ^ ((1 : ℝ) / 40) =
            N ^ (-(1 : ℝ) / 200) := by
          rw [← Real.rpow_add hnpos, ← Real.rpow_add hnpos,
            ← Real.rpow_add hnpos, ← Real.rpow_add hnpos, ← Real.rpow_add hnpos]
          congr 1
          norm_num
        calc
          _ = 20 * (N ^ ((1 : ℝ) / 40) * N ^ ((1 : ℝ) / 100) *
              N ^ ((1 : ℝ) / 100) * N ^ ((1 : ℝ) / 40) *
              N ^ (-(1 : ℝ) / 10) * N ^ ((1 : ℝ) / 40)) := by ring
          _ = 20 * N ^ (-(1 : ℝ) / 200) := by rw [hpow]
  have hfinal : 20 * N ^ (-(1 : ℝ) / 200) ≤ N ^ (-(1 : ℝ) / 400) := by
    calc
      20 * N ^ (-(1 : ℝ) / 200) ≤
          N ^ ((1 : ℝ) / 400) * N ^ (-(1 : ℝ) / 200) :=
        mul_le_mul_of_nonneg_right hlarge400' (Real.rpow_nonneg (le_of_lt hnpos) _)
      _ = N ^ (-(1 : ℝ) / 400) := by
        rw [← Real.rpow_add hnpos]
        congr 1
        norm_num
  simpa only [N, r, q, delta, B, W, expansion, M, highRadius, amplitudeRadius,
    complementRadius] using hscale.trans hfinal

/-- The strict-high map-error scale alone fits the sharper renewal complement
radius.  Its finite-rank amplitude prefactor replaces the full-entry `n*A`
factor; the strict-complement field error still has a separate ledger. -/
theorem eventually_initializationPostFirstKickStrictHighMapErrorScale_le_fourHundredthPower
    (target : RealTrigPolynomial) {R D : ℝ} (hR : 2 ≤ R) (hD : 0 ≤ D) :
    ∀ᶠ n : ℕ in atTop,
      let r := logarithmicHiddenRank R n
      let q := logarithmicTailTolerance n (D + 5)
      let delta := q / 4
      let B := fullEntryGaussianTrainableThreshold n r q
      let W := fullEntryGaussianOuterThreshold n r q
      let expansion := (Real.log (n : ℝ)) ^ (manuscriptLambdaExponent (D + 4) 1 1)
      let M := generalDeltaStrictTailDegree n r delta 1 (1 / (n : ℝ) ^ 20)
      let highRadius := initializationStrictHighFiniteRankGaussianSourceRadius r M W delta
      let amplitudeRadius := initializationStrictHighFiniteRankGaussianAmplitudeRadius r M delta
      initializationPostFirstKickStrictHighMapErrorScale (n := n) (r := r)
        target expansion B W highRadius
        ((n : ℝ) ^ (-(1 : ℝ) / 10)) amplitudeRadius ≤
        (n : ℝ) ^ (-(1 : ℝ) / 400) :=
  eventually_initializationPostFirstKickStrictHighMapErrorScale_logKick_le_fourHundredthPower
    target (manuscriptLambdaExponent (D + 4) 1 1) hR hD

/-- The finite-rank amplitude radius is at least one once the hidden rank is positive. -/
theorem one_le_initializationStrictHighFiniteRankGaussianAmplitudeRadius
    {r M : ℕ} (hr : 0 < r) {delta : ℝ} (hd : 0 < delta) (hdOne : delta ≤ 1) :
    1 ≤ initializationStrictHighFiniteRankGaussianAmplitudeRadius r M delta := by
  have hcard : (2 : ℝ) ≤ (((r + 1) * (M + 1) : ℕ) : ℝ) := by
    exact_mod_cast (show 2 ≤ (r + 1) * (M + 1) by nlinarith)
  have hlog : 0 ≤ Real.log delta⁻¹ :=
    Real.log_nonneg ((one_le_inv₀ hd).2 hdOne)
  unfold initializationStrictHighFiniteRankGaussianAmplitudeRadius
  apply Real.le_sqrt_of_sq_le
  have hm := mul_le_mul_of_nonneg_left
    (show (1 / 2 : ℝ) ≤ Real.log delta⁻¹ + 1 / 2 by linarith)
    (show 0 ≤ 4 * (((r + 1) * (M + 1) : ℕ) : ℝ) / 3 by positivity)
  nlinarith

/-- On the smaller Hilbert shell, the covariance error is controlled by the
already-calibrated finite-rank map-error scale. -/
theorem strictReferenceHilbertCovarianceError_le_ten_mul_highMapErrorScale
    (target : RealTrigPolynomial) {n r : ℕ} (expansion B W H C amplitude : ℝ)
    (hB : 0 ≤ B) (hW : 0 ≤ W) (hH : 0 ≤ H) (hC : 0 ≤ C)
    (hamp : 1 ≤ amplitude) :
    2 * ((r : ℝ) * W * (Real.sqrt (r : ℝ) * |expansion| *
      (2 * C * (B + target.coefficientSum + 2 * ((H + C) + C) + C)))) ≤
      10 * initializationPostFirstKickStrictHighMapErrorScale (n := n) (r := r)
        target expansion B W H C amplitude := by
  let F := (r : ℝ) * W * (Real.sqrt (r : ℝ) * |expansion| * (2 * C))
  have hF : 0 ≤ F := by dsimp [F]; positivity
  have hbracket : B + target.coefficientSum + 2 * ((H + C) + C) + C ≤
      5 * (B + target.coefficientSum + 2 * H + C) := by
    linarith [target.coefficientSum_nonneg]
  have hbase : 0 ≤ F * (B + target.coefficientSum + 2 * H + C) :=
    mul_nonneg hF (by linarith [target.coefficientSum_nonneg])
  have hmul := mul_le_mul_of_nonneg_left hbracket hF
  have hampMul := mul_le_mul_of_nonneg_right hamp hbase
  unfold initializationPostFirstKickStrictHighMapErrorScale
  dsimp [F] at hmul hampMul
  nlinarith

/-- Every positive width power absorbs an arbitrary inverse-log accuracy
scale and fixed prefactor. This reuses the standard log-versus-power little-o theorem. -/
theorem eventually_const_mul_width_neg_rpow_le_half_logTail
    (C alpha p : ℝ) (halpha : 0 < alpha) :
    ∀ᶠ n : ℕ in atTop, C * (n : ℝ) ^ (-alpha) ≤
      logarithmicTailTolerance n p / 2 := by
  have hsmall := ((isLittleO_log_rpow_rpow_atTop p halpha).comp_tendsto
      tendsto_natCast_atTop_atTop).const_mul_left (2 * C)
  filter_upwards [hsmall.eventuallyLE, eventually_gt_atTop 1] with n hs hn
  have hnpos : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hlog : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast hn)
  let L := (Real.log (n : ℝ)) ^ p
  let P := (n : ℝ) ^ alpha
  have hL : 0 < L := Real.rpow_pos_of_pos hlog _
  have hP : 0 < P := Real.rpow_pos_of_pos hnpos _
  have hbound : (2 * C) * L ≤ P := by
    calc
      (2 * C) * L ≤ |(2 * C) * L| := le_abs_self _
      _ ≤ |P| := by simpa only [L, P, Real.norm_eq_abs, Function.comp_apply] using hs
      _ = P := abs_of_pos hP
  have hdiv : C / P ≤ (1 / L) / 2 := by
    rw [show (1 / L) / 2 = 1 / (2 * L) by ring]
    apply (div_le_div_iff₀ hP (by positivity : 0 < 2 * L)).mpr
    nlinarith
  simpa only [P, L, logarithmicTailTolerance, neg_div,
    Real.rpow_neg hnpos.le, Real.rpow_neg hlog.le, inv_eq_one_div, mul_one_div] using hdiv

private theorem eventually_ten_mul_fourHundredthPower_le_half_logTail (p : ℝ) :
    ∀ᶠ n : ℕ in atTop, 10 * (n : ℝ) ^ (-(1 : ℝ) / 400) ≤
      logarithmicTailTolerance n p / 2 := by
  simpa only [neg_div] using
    eventually_const_mul_width_neg_rpow_le_half_logTail 10 (1 / 400) p (by norm_num)

/-- The smaller reference shell has covariance error below half any fixed
inverse-log ridge, with independent confidence and kick exponents. -/
theorem eventually_strictReferenceHilbertCovarianceError_le_half_logTail
    (target : RealTrigPolynomial) (lambda p : ℝ) {R D : ℝ}
    (hR : 2 ≤ R) (hD : 0 ≤ D) :
    ∀ᶠ n : ℕ in atTop,
      let r := logarithmicHiddenRank R n
      let q := logarithmicTailTolerance n (D + 5)
      let delta := q / 4
      let B := fullEntryGaussianTrainableThreshold n r q
      let W := fullEntryGaussianOuterThreshold n r q
      let expansion := (Real.log (n : ℝ)) ^ lambda
      let M := generalDeltaStrictTailDegree n r delta 1 (1 / (n : ℝ) ^ 20)
      let H := initializationStrictHighFiniteRankGaussianSourceRadius r M W delta
      let C := (n : ℝ) ^ (-(1 : ℝ) / 10)
      2 * ((r : ℝ) * W * (Real.sqrt (r : ℝ) * |expansion| *
        (2 * C * (B + target.coefficientSum + 2 * ((H + C) + C) + C)))) ≤
          logarithmicTailTolerance n p / 2 := by
  have hscale :=
    eventually_initializationPostFirstKickStrictHighMapErrorScale_logKick_le_fourHundredthPower
      target lambda hR hD
  have hrank := (tendsto_logarithmicHiddenRank_atTop
    (by linarith : 0 < R)).eventually (eventually_gt_atTop 0)
  have hqOne := eventually_logarithmicTailTolerance_lt
    (by linarith : 0 < D + 5) zero_lt_one
  filter_upwards [hscale, hrank, hqOne,
    eventually_ten_mul_fourHundredthPower_le_half_logTail p,
    eventually_gt_atTop 1] with n hs hr hq ht hn
  dsimp only at hs ⊢
  have hd : 0 < logarithmicTailTolerance n (D + 5) / 4 :=
    div_pos (logarithmicTailTolerance_pos hn _) (by norm_num)
  have hamp := one_le_initializationStrictHighFiniteRankGaussianAmplitudeRadius
    (M := generalDeltaStrictTailDegree n (logarithmicHiddenRank R n)
      (logarithmicTailTolerance n (D + 5) / 4) 1 (1 / (n : ℝ) ^ 20)) hr hd
    (show logarithmicTailTolerance n (D + 5) / 4 ≤ 1 by linarith)
  have hcomp := strictReferenceHilbertCovarianceError_le_ten_mul_highMapErrorScale
    (n := n) (r := logarithmicHiddenRank R n) target ((Real.log (n : ℝ)) ^ lambda)
    (fullEntryGaussianTrainableThreshold n (logarithmicHiddenRank R n)
      (logarithmicTailTolerance n (D + 5)))
    (fullEntryGaussianOuterThreshold n (logarithmicHiddenRank R n)
      (logarithmicTailTolerance n (D + 5)))
    (initializationStrictHighFiniteRankGaussianSourceRadius (logarithmicHiddenRank R n)
      (generalDeltaStrictTailDegree n (logarithmicHiddenRank R n)
        (logarithmicTailTolerance n (D + 5) / 4) 1 (1 / (n : ℝ) ^ 20))
      (fullEntryGaussianOuterThreshold n (logarithmicHiddenRank R n)
        (logarithmicTailTolerance n (D + 5))) (logarithmicTailTolerance n (D + 5) / 4))
    ((n : ℝ) ^ (-(1 : ℝ) / 10))
    (initializationStrictHighFiniteRankGaussianAmplitudeRadius (logarithmicHiddenRank R n)
      (generalDeltaStrictTailDegree n (logarithmicHiddenRank R n)
        (logarithmicTailTolerance n (D + 5) / 4) 1 (1 / (n : ℝ) ^ 20))
      (logarithmicTailTolerance n (D + 5) / 4))
    (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    (by unfold initializationStrictHighFiniteRankGaussianSourceRadius; positivity)
    (Real.rpow_nonneg (Nat.cast_nonneg _) _) hamp
  exact hcomp.trans ((mul_le_mul_of_nonneg_left hs (by norm_num)).trans ht)

#print axioms eventually_strictReferenceHilbertCovarianceError_le_half_logTail

/-- The strict-high block map-error event is charged using the finite-rank
amplitude tail, independently of the separate complementary-field error. -/
theorem measure_initializationPostFirstKickStrictHighBlockMapError_badEvent_inter_shell_le_of_finiteRankAmplitude_and_complementTail
    {n r M : ℕ} (target : RealTrigPolynomial) (hn : n ≠ 0)
    (expansion tau : ℝ) (B A W H highRadius complementRadius amplitudeRadius errorCap : ℝ)
    (hB : 0 ≤ B) (hA : 0 ≤ A) (hW : 0 ≤ W) (hH : 0 ≤ H)
    (hAmplitude : 0 ≤ amplitudeRadius) {delta : ℝ} (hdelta : 0 < delta)
    (hgaussian :
      (4 * (((r + 1) * (M + 1) : ℕ) : ℝ) / 3) *
        (Real.log delta⁻¹ + 1 / 2) ≤ amplitudeRadius ^ 2)
    (hsourceScale : Real.sqrt (1 + (r : ℝ) * W ^ 2) * amplitudeRadius < highRadius)
    (hscale : initializationPostFirstKickStrictHighMapErrorScale (n := n) (r := r)
      target expansion B W highRadius complementRadius amplitudeRadius ≤ errorCap)
    {shell : Set (InitializationCoordinate n r → ℝ)}
    {complementFailure : ℝ≥0∞}
    (hcomplementTail :
      (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
        (initializationActualStrictComplementSourceTailEvent n r M tau complementRadius) ≤
          complementFailure) :
    (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
      ({z | errorCap < ‖initializationPostFirstKickStrictHighBlockMapError
        (n := n) (r := r) (M := M) target expansion tau z‖} ∩ shell) ≤
      ENNReal.ofReal (fullEntryGaussianFailureBudget n r B A W H) +
        ENNReal.ofReal delta + complementFailure := by
  let μ : Measure (InitializationCoordinate n r → ℝ) := initializationProbabilitySpace n r
  let high := fun z : InitializationCoordinate n r → ℝ ↦
    (sourceActualCompressionStrictHighProjectionMatrix
      (M := M) (nonAmplitudeEnvironmentTuple n r z) tau).toEuclideanLin
      (initializationStandardizedOutputAmplitudeEuclideanVector n r z)
  let q : ℝ := (4 * (((r + 1) * (M + 1) : ℕ) : ℝ) / 3) *
    (Real.log delta⁻¹ + 1 / 2)
  let entryBad := (fullEntryEvent n r B A W H)ᶜ
  let amplitudeBad := {z | q ≤ ‖high z‖ ^ 2}
  let complementBad := initializationActualStrictComplementSourceTailEvent
    n r M tau complementRadius
  let mapBad := {z | errorCap < ‖initializationPostFirstKickStrictHighBlockMapError
    (n := n) (r := r) (M := M) target expansion tau z‖}
  have hentryTail : μ entryBad ≤ ENNReal.ofReal (fullEntryGaussianFailureBudget n r B A W H) := by
    simpa only [μ, entryBad] using
      measure_fullEntryEvent_compl_le_gaussianBudget n r B A W H
        hB hA hW hH
  have hampTail : μ amplitudeBad ≤ ENNReal.ofReal delta := by
    simpa only [μ, amplitudeBad, q, high] using
      measure_initializationActualStrictHighAmplitude_norm_sq_ge_of_failureBudget
        (r := r) (M := M) hn tau hdelta
  have hsourceSubset : mapBad ∩ shell ⊆ (entryBad ∪ amplitudeBad) ∪ complementBad := by
    intro z hz
    by_contra hnot
    have hnot' : (z ∉ entryBad ∧ z ∉ amplitudeBad) ∧ z ∉ complementBad := by
      simpa only [entryBad, amplitudeBad, complementBad, Set.mem_union, not_or] using hnot
    have hentry : z ∈ fullEntryEvent n r B A W H := by
      have hnotEntry : z ∉ (fullEntryEvent n r B A W H)ᶜ := hnot'.1.1
      exact not_not.mp hnotEntry
    have hsmall : ‖high z‖ ^ 2 < q := lt_of_not_ge hnot'.1.2
    have hamp : ‖high z‖ ≤ amplitudeRadius := by
      apply (sq_le_sq₀ (norm_nonneg _) hAmplitude).mp
      exact hsmall.le.trans hgaussian
    have hsource := fullEntryEvent_norm_sourceInitialAmplitudeL2HilbertEuclideanContinuousLinearMap_le
      hn B A W H z hentry (high z) hW
    have hfactor : 0 ≤ Real.sqrt (1 + (r : ℝ) * W ^ 2) := Real.sqrt_nonneg _
    have hhighSource :
        ‖sourceInitialAmplitudeL2HilbertEuclideanContinuousLinearMap
          (nonAmplitudeEnvironmentTuple n r z) (high z)‖ < highRadius := by
      exact (hsource.trans (mul_le_mul_of_nonneg_left hamp hfactor)).trans_lt hsourceScale
    have hhighNot : z ∉ initializationActualStrictHighSourceTailEvent n r M tau highRadius := by
      change ¬ highRadius ≤
        ‖sourceInitialAmplitudeL2HilbertEuclideanContinuousLinearMap
          (nonAmplitudeEnvironmentTuple n r z) (high z)‖
      exact not_le_of_gt hhighSource
    have hcomplementNot : z ∉ complementBad := hnot'.2
    have hbound :=
      norm_initializationPostFirstKickStrictHighBlockMapError_le_of_sourceTails_and_amplitudeBound
        target hn expansion tau z B A W H highRadius complementRadius amplitudeRadius
        hA hW hentry hhighNot hcomplementNot (by simpa only [high] using hamp)
    have hbound' :
        ‖initializationPostFirstKickStrictHighBlockMapError (n := n) (r := r) (M := M)
          target expansion tau z‖ ≤ errorCap := hbound.trans hscale
    have hzMap : z ∈ mapBad := hz.1
    exact (not_lt_of_ge hbound') hzMap
  calc
    μ (mapBad ∩ shell) ≤ μ ((entryBad ∪ amplitudeBad) ∪ complementBad) :=
      measure_mono hsourceSubset
    _ ≤ (μ entryBad + μ amplitudeBad) + μ complementBad := by
      calc
        μ ((entryBad ∪ amplitudeBad) ∪ complementBad) ≤
            μ (entryBad ∪ amplitudeBad) + μ complementBad := measure_union_le _ _
        _ ≤ (μ entryBad + μ amplitudeBad) + μ complementBad := by
          have hUnion : μ (entryBad ∪ amplitudeBad) ≤ μ entryBad + μ amplitudeBad :=
            measure_union_le entryBad amplitudeBad
          exact add_le_add hUnion le_rfl
    _ ≤ (μ entryBad + ENNReal.ofReal delta) + complementFailure := by
      exact add_le_add (add_le_add le_rfl hampTail) hcomplementTail
    _ ≤ (ENNReal.ofReal (fullEntryGaussianFailureBudget n r B A W H) +
          ENNReal.ofReal delta) + complementFailure := by
      exact add_le_add (add_le_add hentryTail le_rfl) le_rfl

/-- The normalized actual/reference chord comparison vanishes on the same
finite-rank source schedule. It uses no kick-exponent restriction. -/
theorem eventually_strictReferenceChordComparison_normalized_le_one
    (target : RealTrigPolynomial) {R D : ℝ} (hR : 2 ≤ R) (hD : 0 ≤ D) :
    ∀ᶠ n : ℕ in atTop,
      let r := logarithmicHiddenRank R n
      let q := logarithmicTailTolerance n (D + 5)
      let B := fullEntryGaussianTrainableThreshold n r q
      let W := fullEntryGaussianOuterThreshold n r q
      let M := generalDeltaStrictTailDegree n r (q / 4) 1 (1 / (n : ℝ) ^ 20)
      let H := initializationStrictHighFiniteRankGaussianSourceRadius r M W (q / 4)
      let C := (n : ℝ) ^ (-(1 : ℝ) / 10)
      (r : ℝ) * C * (B + target.coefficientSum + 2 * H + C) ≤ 1 := by
  have htarget := ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < (1 : ℝ) / 40)).comp
    tendsto_natCast_atTop_atTop).eventually (eventually_ge_atTop target.coefficientSum)
  have hlarge := ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < (1 : ℝ) / 40)).comp
    tendsto_natCast_atTop_atTop).eventually (eventually_ge_atTop 2)
  filter_upwards [eventually_positiveStrictLocalizedHighSourceRadius_le_fortiethPower hR hD,
    eventually_fullEntryGaussianTrainableThreshold_logarithmicRank_le_two
      (R := R) (D := D + 5) (by linarith),
    eventually_logarithmicHiddenRank_succ_le_subpower R (1 / 100) (by norm_num),
    eventually_const_mul_width_neg_rpow_le_half_logTail 5 (13 / 200) 0 (by norm_num),
    htarget, hlarge, eventually_ge_atTop 2] with n hhigh hB hrank hsmall ht hl hn
  dsimp only at hhigh hB hrank hsmall ⊢
  let r := logarithmicHiddenRank R n
  let q := logarithmicTailTolerance n (D + 5)
  let B := fullEntryGaussianTrainableThreshold n r q
  let W := fullEntryGaussianOuterThreshold n r q
  let M := generalDeltaStrictTailDegree n r (q / 4) 1 (1 / (n : ℝ) ^ 20)
  let H := initializationStrictHighFiniteRankGaussianSourceRadius r M W (q / 4)
  let C := (n : ℝ) ^ (-(1 : ℝ) / 10)
  have hnreal : 1 ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
  have hnpos : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hr : (r : ℝ) ≤ (n : ℝ) ^ ((1 : ℝ) / 100) :=
    (show (r : ℝ) ≤ ((r + 1 : ℕ) : ℝ) by exact_mod_cast Nat.le_succ r).trans hrank
  have hC : C ≤ (n : ℝ) ^ ((1 : ℝ) / 40) :=
    Real.rpow_le_rpow_of_exponent_le hnreal (by norm_num)
  have hbracket : B + target.coefficientSum + 2 * H + C ≤
      5 * (n : ℝ) ^ ((1 : ℝ) / 40) := by
    change H ≤ (n : ℝ) ^ ((1 : ℝ) / 40) at hhigh
    change B ≤ 2 at hB
    dsimp only [Function.comp_apply] at ht hl
    linarith
  have hbracket0 : 0 ≤ B + target.coefficientSum + 2 * H + C := by
    have hB0 : 0 ≤ B := Real.sqrt_nonneg _
    have hH0 : 0 ≤ H := by
      dsimp only [H, initializationStrictHighFiniteRankGaussianSourceRadius]
      exact add_nonneg (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) (by norm_num)
    have hC0 : 0 ≤ C := Real.rpow_nonneg (Nat.cast_nonneg n) _
    exact add_nonneg (add_nonneg (add_nonneg hB0 target.coefficientSum_nonneg)
      (mul_nonneg (by norm_num) hH0)) hC0
  calc
    (r : ℝ) * C * (B + target.coefficientSum + 2 * H + C) ≤
        (n : ℝ) ^ ((1 : ℝ) / 100) * C *
          (5 * (n : ℝ) ^ ((1 : ℝ) / 40)) := by
      gcongr
    _ = 5 * (n : ℝ) ^ (-(13 : ℝ) / 200) := by
      dsimp [C]
      rw [show (n : ℝ) ^ ((1 : ℝ) / 100) * (n : ℝ) ^ (-(1 : ℝ) / 10) *
          (5 * (n : ℝ) ^ ((1 : ℝ) / 40)) =
          5 * ((n : ℝ) ^ ((1 : ℝ) / 100) * (n : ℝ) ^ (-(1 : ℝ) / 10) *
            (n : ℝ) ^ ((1 : ℝ) / 40)) by ring]
      rw [← Real.rpow_add hnpos, ← Real.rpow_add hnpos]
      congr 1
      norm_num
    _ ≤ 1 := by
      simp only [logarithmicTailTolerance, Real.rpow_zero, neg_zero] at hsmall
      simpa only [neg_div] using hsmall.trans (by norm_num : (1 : ℝ) / 2 ≤ 1)

/-- At the canonical renewal cutoff, the literal high-block discrepancy is
below the four-hundredth-power cap outside an inverse-logarithmic exceptional
event. The confidence exponent is independent of the kick exponent. -/
theorem eventually_measureReal_strictHighBlockMapError_bad_le_logTail
    (target : RealTrigPolynomial) (lambda : ℝ) {R D : ℝ}
    (hR : 2 ≤ R) (hD : 0 ≤ D) :
    ∀ᶠ n : ℕ in atTop,
      let r := logarithmicHiddenRank R n
      let q := logarithmicTailTolerance n (D + 5)
      let M := generalDeltaStrictTailDegree n r (q / 4) 1 (1 / (n : ℝ) ^ 20)
      let tau := renewalScalePositiveStrictCutoff n r M
      (initializationProbabilitySpace n r :
        Measure (InitializationCoordinate n r → ℝ)).real
        {z | (n : ℝ) ^ (-(1 : ℝ) / 400) <
          ‖initializationPostFirstKickStrictHighBlockMapError (M := M) target
            ((Real.log (n : ℝ)) ^ lambda) tau z‖} ≤ logarithmicTailTolerance n D := by
  have hrank := (tendsto_logarithmicHiddenRank_atTop
    (by linarith : 0 < R)).eventually (eventually_gt_atTop 0)
  filter_upwards [
    eventually_initializationPostFirstKickStrictHighMapErrorScale_logKick_le_fourHundredthPower
      target lambda hR hD,
    eventually_fullEntryGaussianFailureBudget_sharedQuantile_logarithmicRank_le
      (R := R) (D := D + 5) (by linarith) (by linarith),
    eventually_renewalScaleCutoffMarkovCharge_le_half_logTail (D + 5),
    eventually_logarithmicTailTolerance_lt (by linarith : 0 < D + 5) zero_lt_one,
    eventually_const_mul_logarithmicTailTolerance_succ_lt 4 (D + 4) (by norm_num),
    hrank, (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually
      (eventually_ge_atTop 1), eventually_gt_atTop 1] with
      n hscale hbudget hmarkov hqOne hsmall hr hlogn hn
  dsimp only at hscale hbudget hmarkov hqOne hsmall ⊢
  let r := logarithmicHiddenRank R n
  let q := logarithmicTailTolerance n (D + 5)
  let delta := q / 4
  let M := generalDeltaStrictTailDegree n r delta 1 (1 / (n : ℝ) ^ 20)
  let tau := renewalScalePositiveStrictCutoff n r M
  let B := fullEntryGaussianTrainableThreshold n r q
  let W := fullEntryGaussianOuterThreshold n r q
  let H := initializationStrictHighFiniteRankGaussianSourceRadius r M W delta
  let amplitude := initializationStrictHighFiniteRankGaussianAmplitudeRadius r M delta
  let C := (n : ℝ) ^ (-(1 : ℝ) / 10)
  let P : Measure (InitializationCoordinate n r → ℝ) := initializationProbabilitySpace n r
  have hdelta : 0 < delta := by
    have := logarithmicTailTolerance_pos hn (D + 5)
    dsimp [delta, q]; positivity
  have hdeltaOne : delta ≤ 1 := by dsimp [delta, q]; linarith
  have hlog : 0 ≤ Real.log delta⁻¹ :=
    Real.log_nonneg ((one_le_inv₀ hdelta).2 hdeltaOne)
  have hgaussian :
      (4 * (((r + 1) * (M + 1) : ℕ) : ℝ) / 3) *
        (Real.log delta⁻¹ + 1 / 2) ≤ amplitude ^ 2 := by
    dsimp [amplitude, initializationStrictHighFiniteRankGaussianAmplitudeRadius]
    rw [Real.sq_sqrt (by positivity)]
  have hsource : Real.sqrt (1 + (r : ℝ) * W ^ 2) * amplitude < H := by
    dsimp [H, initializationStrictHighFiniteRankGaussianSourceRadius, amplitude]
    linarith
  have hcomp := measure_initializationActualStrictComplementSourceTailEvent_renewalScaleCutoff
    n r (by omega) (by dsimp [r]; omega) hdelta hdeltaOne
      (by exact_mod_cast (show 1 ≤ n by omega))
  have htail :=
    measure_initializationPostFirstKickStrictHighBlockMapError_badEvent_inter_shell_le_of_finiteRankAmplitude_and_complementTail
      (n := n) (r := r) (M := M) target (by omega)
      ((Real.log (n : ℝ)) ^ lambda) tau B B W B H C amplitude
      ((n : ℝ) ^ (-(1 : ℝ) / 400))
      (Real.sqrt_nonneg _) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
      (Real.sqrt_nonneg _) (Real.sqrt_nonneg _) hdelta hgaussian hsource hscale
      (shell := Set.univ) hcomp
  have hreal := ENNReal.toReal_mono
    (by finiteness) htail
  simp only [Set.inter_univ] at hreal
  rw [ENNReal.toReal_add (by finiteness) (by finiteness),
    ENNReal.toReal_add (by finiteness) (by finiteness),
    ENNReal.toReal_add (by finiteness) (by finiteness),
    ENNReal.toReal_ofReal (fullEntryGaussianFailureBudget_nonneg n r B B W B),
    ENNReal.toReal_ofReal hdelta.le,
    ENNReal.toReal_ofReal (by positivity : 0 ≤ 2 * delta),
    ENNReal.toReal_ofReal (by positivity :
      0 ≤ (4 / 3 : ℝ) * (n : ℝ) ^ (-(1 : ℝ) / 20))] at hreal
  have hbound : P.real {z | (n : ℝ) ^ (-(1 : ℝ) / 400) <
      ‖initializationPostFirstKickStrictHighBlockMapError (M := M) target
        ((Real.log (n : ℝ)) ^ lambda) tau z‖} ≤ 4 * q := by
    change P.real _ ≤ _ at hreal
    change fullEntryGaussianFailureBudget n r B B W B ≤ q at hbudget
    dsimp only [delta, q] at hreal ⊢
    dsimp only [q] at hbudget
    linarith [(logarithmicTailTolerance_pos hn (D + 5)).le]
  exact hbound.trans ((show 4 * q ≤ logarithmicTailTolerance n (D + 4) by
    simpa only [q, show D + 4 + 1 = D + 5 by ring] using hsmall.le).trans
      (logarithmicTailTolerance_antitone_of_log_ge_one hlogn (by linarith)))

/-- The existing rank-scaled chord error also controls normalized point
displacement. The constant two suffices for the shell's quarter-margin. -/
theorem eventually_strictReferenceNormalizedPointError_le_two
    (target : RealTrigPolynomial) (lambda : ℝ) {R D : ℝ}
    (hR : 2 ≤ R) (hD : 0 ≤ D) :
    ∀ᶠ n : ℕ in atTop,
      let r := logarithmicHiddenRank R n
      let q := logarithmicTailTolerance n (D + 5)
      let B := fullEntryGaussianTrainableThreshold n r q
      let W := fullEntryGaussianOuterThreshold n r q
      let M := generalDeltaStrictTailDegree n r (q / 4) 1 (1 / (n : ℝ) ^ 20)
      let H := initializationStrictHighFiniteRankGaussianSourceRadius r M W (q / 4)
      let C := (n : ℝ) ^ (-(1 : ℝ) / 10)
      Real.sqrt (r : ℝ) * |(Real.log (n : ℝ)) ^ lambda| *
        (2 * C * (B + target.coefficientSum + 2 * H + C)) ≤ 2 := by
  have hscalar := eventually_positiveCutoff_projectionChordError_le_one_of_highRadiusCap
    target R lambda (D + 5) (by linarith)
  have hhigh := eventually_positiveStrictLocalizedHighSourceRadius_le_fortiethPower hR hD
  have hrank := (tendsto_logarithmicHiddenRank_atTop
    (by linarith : 0 < R)).eventually (eventually_ge_atTop 1)
  filter_upwards [hscalar, hhigh, hrank] with n hscalar hhigh hrank
  dsimp only at hscalar hhigh ⊢
  let r := logarithmicHiddenRank R n
  let q := logarithmicTailTolerance n (D + 5)
  let B := fullEntryGaussianTrainableThreshold n r q
  let W := fullEntryGaussianOuterThreshold n r q
  let M := generalDeltaStrictTailDegree n r (q / 4) 1 (1 / (n : ℝ) ^ 20)
  let H := initializationStrictHighFiniteRankGaussianSourceRadius r M W (q / 4)
  let C := (n : ℝ) ^ (-(1 : ℝ) / 10)
  have hH : 0 ≤ H := by
    dsimp only [H, initializationStrictHighFiniteRankGaussianSourceRadius]
    exact add_nonneg (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) (by norm_num)
  have hbound := hscalar H hH hhigh
  change (r : ℝ) * |(Real.log (n : ℝ)) ^ lambda| *
    (C * (B + target.coefficientSum + 2 * H + C)) ≤ 1 at hbound
  have hr : 1 ≤ (r : ℝ) := by exact_mod_cast hrank
  have hroot : Real.sqrt (r : ℝ) ≤ (r : ℝ) :=
    Real.sqrt_le_self_iff.mpr (Or.inr hr)
  have hB : 0 ≤ B := Real.sqrt_nonneg _
  have hC : 0 ≤ C := Real.rpow_nonneg (Nat.cast_nonneg n) _
  have hfactor : 0 ≤ |(Real.log (n : ℝ)) ^ lambda| *
      (C * (B + target.coefficientSum + 2 * H + C)) := by
    have := target.coefficientSum_nonneg
    positivity
  change Real.sqrt (r : ℝ) * |(Real.log (n : ℝ)) ^ lambda| *
    (2 * C * (B + target.coefficientSum + 2 * H + C)) ≤ 2
  calc
    _ = 2 * (Real.sqrt (r : ℝ) *
        (|(Real.log (n : ℝ)) ^ lambda| *
          (C * (B + target.coefficientSum + 2 * H + C)))) := by ring
    _ ≤ 2 * ((r : ℝ) *
        (|(Real.log (n : ℝ)) ^ lambda| *
          (C * (B + target.coefficientSum + 2 * H + C)))) := by gcongr
    _ = 2 * ((r : ℝ) * |(Real.log (n : ℝ)) ^ lambda| *
        (C * (B + target.coefficientSum + 2 * H + C))) := by ring
    _ ≤ 2 := by linarith [hbound]

#print axioms eventually_strictReferenceNormalizedPointError_le_two

/-- Full entry and both canonical source-radius events have an explicit
joint failure ledger. No independence of these events is assumed. -/
theorem eventually_measure_strictReferenceSourceGood_compl_le_canonicalLedger
    {R D : ℝ} (hR : 2 ≤ R) (hD : 0 ≤ D) :
    ∀ᶠ n : ℕ in atTop,
      let r := logarithmicHiddenRank R n
      let q := logarithmicTailTolerance n (D + 5)
      let delta := q / 4
      let B := fullEntryGaussianTrainableThreshold n r q
      let W := fullEntryGaussianOuterThreshold n r q
      let M := generalDeltaStrictTailDegree n r delta 1 (1 / (n : ℝ) ^ 20)
      let tau := renewalScalePositiveStrictCutoff n r M
      let H := initializationStrictHighFiniteRankGaussianSourceRadius r M W delta
      let C := (n : ℝ) ^ (-(1 : ℝ) / 10)
      (initializationProbabilitySpace n r :
        Measure (InitializationCoordinate n r → ℝ))
        ((fullEntryEvent n r B B W B ∩
          (initializationActualStrictHighSourceTailEvent n r M tau H)ᶜ) ∩
          (initializationActualStrictComplementSourceTailEvent n r M tau C)ᶜ)ᶜ ≤
        ENNReal.ofReal (3 * q + (4 / 3 : ℝ) * (n : ℝ) ^ (-(1 : ℝ) / 20)) := by
  have hentry := eventually_fullEntryGaussianFailureBudget_sharedQuantile_logarithmicRank_le
    (R := R) (D := D + 5) (by linarith) (by linarith)
  have hsmall := eventually_logarithmicTailTolerance_lt
    (by linarith : 0 < D + 5) zero_lt_one
  have hrank := (tendsto_logarithmicHiddenRank_atTop
    (by linarith : 0 < R)).eventually (eventually_ge_atTop 1)
  filter_upwards [hentry, hsmall, hrank, eventually_ge_atTop 2] with
    n hentry hsmall hrank hn
  dsimp only at hentry ⊢
  let r := logarithmicHiddenRank R n
  let q := logarithmicTailTolerance n (D + 5)
  let delta := q / 4
  let B := fullEntryGaussianTrainableThreshold n r q
  let W := fullEntryGaussianOuterThreshold n r q
  let M := generalDeltaStrictTailDegree n r delta 1 (1 / (n : ℝ) ^ 20)
  let tau := renewalScalePositiveStrictCutoff n r M
  let H := initializationStrictHighFiniteRankGaussianSourceRadius r M W delta
  let C := (n : ℝ) ^ (-(1 : ℝ) / 10)
  let p := (4 / 3 : ℝ) * (n : ℝ) ^ (-(1 : ℝ) / 20)
  let μ : Measure (InitializationCoordinate n r → ℝ) := initializationProbabilitySpace n r
  have hq : 0 < q := logarithmicTailTolerance_pos (by omega) (D + 5)
  have hdelta : 0 < delta := by dsimp [delta]; positivity
  have hdeltaOne : delta ≤ 1 := by dsimp [delta, q]; linarith
  have hp : 0 ≤ p := by dsimp [p]; positivity
  have hfull : μ (fullEntryEvent n r B B W B)ᶜ ≤ ENNReal.ofReal q :=
    (measure_fullEntryEvent_compl_le_gaussianBudget n r B B W B
      (Real.sqrt_nonneg _) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
      (Real.sqrt_nonneg _)).trans (ENNReal.ofReal_le_ofReal hentry)
  have hhigh : μ (initializationActualStrictHighSourceTailEvent n r M tau H) ≤
      ENNReal.ofReal q + ENNReal.ofReal delta :=
    (measure_initializationActualStrictHighSourceTailEvent_le_explicitFiniteRankBudget
      (M := M) (by omega : n ≠ 0) tau B B W B
      (Real.sqrt_nonneg _) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
      (Real.sqrt_nonneg _) hdelta hdeltaOne).trans
        (add_le_add (ENNReal.ofReal_le_ofReal hentry) le_rfl)
  have hcomp : μ (initializationActualStrictComplementSourceTailEvent n r M tau C) ≤
      ENNReal.ofReal (2 * delta) + ENNReal.ofReal p :=
    measure_initializationActualStrictComplementSourceTailEvent_renewalScaleCutoff
      n r (by omega) (by dsimp [r]; omega) hdelta hdeltaOne
        (by exact_mod_cast (show 1 ≤ n by omega))
  rw [compl_inter, compl_inter, compl_compl, compl_compl]
  calc
    _ ≤ (μ (fullEntryEvent n r B B W B)ᶜ +
        μ (initializationActualStrictHighSourceTailEvent n r M tau H)) +
        μ (initializationActualStrictComplementSourceTailEvent n r M tau C) :=
      (measure_union_le _ _).trans (add_le_add (measure_union_le _ _) le_rfl)
    _ ≤ (ENNReal.ofReal q + (ENNReal.ofReal q + ENNReal.ofReal delta)) +
        (ENNReal.ofReal (2 * delta) + ENNReal.ofReal p) :=
      add_le_add (add_le_add hfull hhigh) hcomp
    _ = ENNReal.ofReal ((q + (q + delta)) + (2 * delta + p)) := by
      rw [ENNReal.ofReal_add (by positivity) (by positivity),
        ENNReal.ofReal_add hq.le (by positivity), ENNReal.ofReal_add hq.le hdelta.le,
        ENNReal.ofReal_add (by positivity) hp]
    _ ≤ ENNReal.ofReal (3 * q + p) := by
      apply ENNReal.ofReal_le_ofReal
      dsimp only [delta]
      linarith

#print axioms eventually_measure_strictReferenceSourceGood_compl_le_canonicalLedger

end

end MMNNTrain

#print axioms MMNNTrain.eventually_measureReal_strictHighBlockMapError_bad_le_logTail
