import MMNNTrain.InitializationPositiveStrictFrozenHighCovarianceFineComparison
import MMNNTrain.InitializationPositiveStrictLocalizedDegreeSubpower
import MMNNTrain.InitializationFullEntryGaussianTrainableUniformBound
import MMNNTrain.ManuscriptScalarCandidate

/-!
# Power-small actual/frozen-high covariance comparison

The finite-rank source radius and the renewal complement radius leave an
inverse-power covariance error. The bound is selected below at the explicit
ridge parameter `n⁻¹ᐟ¹⁰⁰`.
-/

namespace MMNNTrain

open Filter Topology MeasureTheory Set

noncomputable section

/-- A common subpower cap on the logarithmic factors turns the renewal
complement radius into a much smaller covariance comparison error. -/
private theorem fineCovarianceError_le_half_inverseSquare
    (rank W expansion B S H x : ℝ)
    (hx : 4 ≤ x) (hrankOne : 1 ≤ rank) (hrank : rank ≤ x)
    (hW : 0 ≤ W) (hscale : 1 + rank * W ^ 2 ≤ x)
    (hexpansion : |expansion| ≤ x)
    (hB : 0 ≤ B) (hBcap : B ≤ x)
    (hS : 0 ≤ S) (hScap : S ≤ x)
    (hH : 0 ≤ H) (hHcap : H ≤ x ^ 5) :
    2 * ((rank * W) * (Real.sqrt rank * |expansion| *
      (2 * (1 / x ^ 20) * (B + S + 2 * H + 1 / x ^ 20)))) ≤
      1 / (2 * x ^ 2) := by
  have hxpos : 0 < x := by linarith
  have hxOne : 1 ≤ x := by linarith
  have hrank0 : 0 ≤ rank := by linarith
  have hWsq : W ^ 2 ≤ x := by
    have hmul : 0 ≤ (rank - 1) * W ^ 2 :=
      mul_nonneg (by linarith) (sq_nonneg _)
    nlinarith
  have hWcap : W ≤ x := by
    have hxx : x ≤ x ^ 2 := by nlinarith
    exact (sq_le_sq₀ hW hxpos.le).mp (hWsq.trans hxx)
  have hsqrt : Real.sqrt rank ≤ x :=
    (Real.sqrt_le_sqrt hrank).trans ((Real.sqrt_le_self_iff).2 (Or.inr hxOne))
  have hinv : 1 / x ^ 20 ≤ 1 := by
    have hpow : 1 ≤ x ^ 20 := by
      simpa using (pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1) hxOne 20)
    exact (div_le_iff₀ (pow_pos hxpos 20)).2 (by simpa using hpow)
  have hbracket : B + S + 2 * H + 1 / x ^ 20 ≤ 5 * x ^ 5 := by
    have hxFifth : x ≤ x ^ 5 := by
      have hpow : x ^ 1 ≤ x ^ 5 := pow_le_pow_right₀ hxOne (by omega)
      simpa using hpow
    linarith
  have hbracket0 : 0 ≤ B + S + 2 * H + 1 / x ^ 20 := by positivity
  have hbound :
      2 * ((rank * W) * (Real.sqrt rank * |expansion| *
        (2 * (1 / x ^ 20) * (B + S + 2 * H + 1 / x ^ 20)))) ≤
        2 * ((x * x) * (x * x * (2 * (1 / x ^ 20) * (5 * x ^ 5)))) := by
    gcongr
  have hsimplify :
      2 * ((x * x) * (x * x * (2 * (1 / x ^ 20) * (5 * x ^ 5)))) =
        20 / x ^ 11 := by
    field_simp
    norm_num
  have hforty : (40 : ℝ) ≤ x ^ 9 := by
    have hpow : (4 : ℝ) ^ 9 ≤ x ^ 9 := by gcongr
    norm_num at hpow
    linarith
  have hlast : 20 / x ^ 11 ≤ 1 / (2 * x ^ 2) := by
    have hsmall : 20 / x ^ 9 ≤ (1 / 2 : ℝ) := by
      apply (div_le_iff₀ (pow_pos hxpos 9)).2
      linarith
    calc
      20 / x ^ 11 = (20 / x ^ 9) * (1 / x ^ 2) := by field_simp
      _ ≤ (1 / 2) * (1 / x ^ 2) := by gcongr
      _ = 1 / (2 * x ^ 2) := by ring
  exact hbound.trans (hsimplify ▸ hlast)

/-- On the exact canonical positive-cutoff schedule, the deterministic
actual/frozen-high covariance error is eventually at most half the explicit
ridge scale `n⁻¹ᐟ¹⁰⁰`. -/
theorem eventually_positiveStrictFrozenHigh_covarianceError_le_half_hundredthPower
    (target : RealTrigPolynomial) {R D : ℝ} (hR : 2 ≤ R) (hD : 0 ≤ D) :
    ∀ᶠ n : ℕ in atTop,
      let r := logarithmicHiddenRank R n
      let q := logarithmicTailTolerance n (D + 5)
      let M := generalDeltaStrictTailDegree n r (q / 4) 1 (1 / (n : ℝ) ^ 20)
      let expansion := (Real.log (n : ℝ)) ^ (manuscriptLambdaExponent (D + 4) 1 1)
      let B := fullEntryGaussianTrainableThreshold n r q
      let W := fullEntryGaussianOuterThreshold n r q
      let H := initializationStrictHighFiniteRankGaussianSourceRadius r M W (q / 4)
      2 * (((r : ℝ) * W) * (Real.sqrt (r : ℝ) * |expansion| *
        (2 * ((n : ℝ) ^ (-(1 : ℝ) / 10)) *
          (B + target.coefficientSum + 2 * H +
            (n : ℝ) ^ (-(1 : ℝ) / 10))))) ≤
        ((n : ℝ) ^ (-(1 : ℝ) / 100)) / 2 := by
  let lambda := manuscriptLambdaExponent (D + 4) 1 1
  have hrank := eventually_logarithmicHiddenRank_succ_le_subpower R (1 / 200)
    (by norm_num)
  have hscale := eventually_scheduledOuterGaussianScale_le_subpower R D (1 / 200)
    (by linarith) hD (by norm_num)
  have hhigh := eventually_positiveStrictLocalizedHighSourceRadius_le_fortiethPower hR hD
  have hB := eventually_fullEntryGaussianTrainableThreshold_logarithmicRank_le_two
    (R := R) (D := D + 5) (by linarith)
  have hkickSmall :=
    (isLittleO_log_rpow_rpow_atTop lambda (by norm_num : (0 : ℝ) < 1 / 200)).comp_tendsto
      tendsto_natCast_atTop_atTop
  have hX : ∀ᶠ n : ℕ in atTop, 4 ≤ (n : ℝ) ^ ((1 : ℝ) / 200) :=
    ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 200)).comp
      tendsto_natCast_atTop_atTop).eventually (eventually_ge_atTop 4)
  have htarget : ∀ᶠ n : ℕ in atTop,
      target.coefficientSum ≤ (n : ℝ) ^ ((1 : ℝ) / 200) :=
    ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 200)).comp
      tendsto_natCast_atTop_atTop).eventually
        (eventually_ge_atTop target.coefficientSum)
  have hrankOne := (tendsto_logarithmicHiddenRank_atTop
    (by linarith : 0 < R)).eventually (eventually_ge_atTop 1)
  filter_upwards [hrank, hscale, hhigh, hB, hkickSmall.eventuallyLE,
    hX, htarget, hrankOne, eventually_ge_atTop 2] with
    n hrank hscale hhigh hB hkick hX htarget hrankOne hn
  dsimp only at hrank hscale hhigh hB ⊢
  let r := logarithmicHiddenRank R n
  let q := logarithmicTailTolerance n (D + 5)
  let M := generalDeltaStrictTailDegree n r (q / 4) 1 (1 / (n : ℝ) ^ 20)
  let expansion := (Real.log (n : ℝ)) ^ lambda
  let B := fullEntryGaussianTrainableThreshold n r q
  let W := fullEntryGaussianOuterThreshold n r q
  let H := initializationStrictHighFiniteRankGaussianSourceRadius r M W (q / 4)
  let x := (n : ℝ) ^ ((1 : ℝ) / 200)
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hkick' : |expansion| ≤ x := by
    simpa only [expansion, lambda, x, Function.comp_apply, Real.norm_eq_abs,
      abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) _)] using hkick
  have hrank' : (r : ℝ) ≤ x := by
    have h : (r : ℝ) + 1 ≤ x := by simpa only [r, x, Nat.cast_add, Nat.cast_one] using hrank
    linarith
  have hscale' : 1 + (r : ℝ) * W ^ 2 ≤ x := by
    simpa only [r, q, W, x] using hscale
  have hhigh' : H ≤ x ^ 5 := by
    have heq : x ^ 5 = (n : ℝ) ^ ((1 : ℝ) / 40) := by
      dsimp only [x]
      rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg n)]
      norm_num
    rw [heq]
    simpa only [H, M, W, q, r] using hhigh
  have hBtwo : B ≤ 2 := by simpa only [B, q, r] using hB
  have hB' : B ≤ x := hBtwo.trans (by linarith)
  have hE : (n : ℝ) ^ (-(1 : ℝ) / 10) = 1 / x ^ 20 := by
    dsimp only [x]
    rw [show -(1 : ℝ) / 10 = -((1 : ℝ) / 10) by ring,
      Real.rpow_neg (Nat.cast_nonneg n), ← Real.rpow_natCast,
      ← Real.rpow_mul (Nat.cast_nonneg n)]
    norm_num
  have hmu : (n : ℝ) ^ (-(1 : ℝ) / 100) / 2 = 1 / (2 * x ^ 2) := by
    dsimp only [x]
    have hp : ((n : ℝ) ^ ((1 : ℝ) / 200)) ^ 2 =
        (n : ℝ) ^ ((1 : ℝ) / 100) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg n)]
      norm_num
    rw [show -(1 : ℝ) / 100 = -((1 : ℝ) / 100) by ring,
      Real.rpow_neg (Nat.cast_nonneg n), hp]
    ring
  rw [hE, hmu]
  exact fineCovarianceError_le_half_inverseSquare (r : ℝ) W expansion B
    target.coefficientSum H x hX (by exact_mod_cast hrankOne) hrank'
    (Real.sqrt_nonneg _) hscale' hkick' (Real.sqrt_nonneg _) hB'
    target.coefficientSum_nonneg htarget
    (by dsimp [H, initializationStrictHighFiniteRankGaussianSourceRadius,
      initializationStrictHighFiniteRankGaussianAmplitudeRadius]; positivity)
    hhigh'

#print axioms eventually_positiveStrictFrozenHigh_covarianceError_le_half_hundredthPower

/-- The same canonical covariance error is below half the manuscript ridge
`mu = q / Lambda`, because every fixed inverse-logarithmic scale dominates
`n⁻¹ᐟ¹⁰⁰` eventually. -/
theorem eventually_positiveStrictFrozenHigh_covarianceError_le_half_manuscriptRidgeScale
    (target : RealTrigPolynomial) {R D : ℝ} (hR : 2 ≤ R) (hD : 0 ≤ D) :
    ∀ᶠ n : ℕ in atTop,
      let r := logarithmicHiddenRank R n
      let q := logarithmicTailTolerance n (D + 5)
      let M := generalDeltaStrictTailDegree n r (q / 4) 1 (1 / (n : ℝ) ^ 20)
      let expansion := (Real.log (n : ℝ)) ^ (manuscriptLambdaExponent (D + 4) 1 1)
      let B := fullEntryGaussianTrainableThreshold n r q
      let W := fullEntryGaussianOuterThreshold n r q
      let H := initializationStrictHighFiniteRankGaussianSourceRadius r M W (q / 4)
      2 * (((r : ℝ) * W) * (Real.sqrt (r : ℝ) * |expansion| *
        (2 * ((n : ℝ) ^ (-(1 : ℝ) / 10)) *
          (B + target.coefficientSum + 2 * H +
            (n : ℝ) ^ (-(1 : ℝ) / 10))))) ≤
        manuscriptRidgeScale n (D + 5)
          (manuscriptLambdaExponent (D + 4) 1 1) / 2 := by
  let lambda := manuscriptLambdaExponent (D + 4) 1 1
  let K := D + 5 + lambda
  have hbase := eventually_positiveStrictFrozenHigh_covarianceError_le_half_hundredthPower
    target hR hD
  have hsmall :=
    (isLittleO_log_rpow_rpow_atTop K (by norm_num : (0 : ℝ) < 1 / 100)).comp_tendsto
      tendsto_natCast_atTop_atTop
  filter_upwards [hbase, hsmall.eventuallyLE, eventually_ge_atTop 3] with
    n hbase hsmall hn
  dsimp only at hbase ⊢
  have hlog : 0 < Real.log (n : ℝ) := Real.log_pos (by
    exact_mod_cast (show 1 < n by omega))
  have hpow : (Real.log (n : ℝ)) ^ K ≤ (n : ℝ) ^ ((1 : ℝ) / 100) := by
    simpa only [Function.comp_apply, Real.norm_eq_abs,
      abs_of_nonneg (Real.rpow_nonneg hlog.le _),
      abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) _)] using hsmall
  have hridge : (n : ℝ) ^ (-(1 : ℝ) / 100) ≤
      manuscriptRidgeScale n (D + 5) lambda := by
    rw [manuscriptRidgeScale_eq_inverseLogPower hlog]
    rw [show -(1 : ℝ) / 100 = -((1 : ℝ) / 100) by ring,
      Real.rpow_neg (Nat.cast_nonneg n), Real.rpow_neg hlog.le]
    simpa only [one_div, K] using
      (one_div_le_one_div_of_le (Real.rpow_pos_of_pos hlog K) hpow)
  have hhalf := div_le_div_of_nonneg_right hridge (by norm_num : (0 : ℝ) ≤ 2)
  exact hbase.trans (by simpa only [K, lambda] using hhalf)

#print axioms eventually_positiveStrictFrozenHigh_covarianceError_le_half_manuscriptRidgeScale

end

end MMNNTrain
