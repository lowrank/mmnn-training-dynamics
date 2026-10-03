import MMNNTrain.Initialization.Reference.InitializationPositiveStrictLocalizedFineLogTail
import MMNNTrain.Initialization.EntryKick.Fields.InitializationPostKickMixedAnalyticCurveNetSchedule
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Finite-rank high-source radius: scalar subpower reduction

The explicit Gaussian source radius has four independent nonnegative factors
under its two square roots.  This lemma packages the precise factor bounds
needed by the scheduled positive-cutoff shell calculation.  Bounding the
canonical Taylor degree itself remains a separate analytic width-rate task.
-/

namespace MMNNTrain

open Filter Topology

noncomputable section

/-- A logarithmic rank, including its successor, is eventually below any
fixed positive power of the input width. -/
theorem eventually_logarithmicHiddenRank_succ_le_subpower
    (R alpha : ℝ) (halpha : 0 < alpha) :
    ∀ᶠ n : ℕ in atTop,
      ((logarithmicHiddenRank R n + 1 : ℕ) : ℝ) ≤ (n : ℝ) ^ alpha := by
  have hsmall :=
    ((isLittleO_log_rpow_rpow_atTop R halpha).comp_tendsto
      tendsto_natCast_atTop_atTop).const_mul_left 2
  have hlarge : ∀ᶠ n : ℕ in atTop, 4 ≤ (n : ℝ) ^ alpha :=
    ((tendsto_rpow_atTop halpha).comp tendsto_natCast_atTop_atTop).eventually
      (eventually_ge_atTop 4)
  filter_upwards [hsmall.eventuallyLE, hlarge, eventually_ge_atTop 2] with
    n hsmall hlarge hn
  have hnreal : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
  have hpow : (Real.log (n : ℝ)) ^ R ≤ (n : ℝ) ^ alpha / 2 := by
    have hbound : |2 * (Real.log (n : ℝ)) ^ R| ≤ (n : ℝ) ^ alpha := by
      simpa only [Function.comp_apply, Real.norm_eq_abs,
        abs_of_nonneg (Real.rpow_nonneg hnreal _)] using hsmall
    have hraw := (le_abs_self (2 * (Real.log (n : ℝ)) ^ R)).trans hbound
    linarith
  have hceil : (logarithmicHiddenRank R n : ℝ) <
      (Real.log (n : ℝ)) ^ R + 1 := by
    unfold logarithmicHiddenRank
    exact Nat.ceil_lt_add_one (Real.rpow_nonneg
      (Real.log_nonneg (by exact_mod_cast (show 1 ≤ n by omega))) _)
  push_cast
  linarith

/-- The logarithm in the finite-rank Gaussian amplitude quantile is itself
subpower on the scheduled inverse-log failure allocation. -/
theorem eventually_scheduledFiniteRankGaussianLog_le_subpower
    (D alpha : ℝ) (halpha : 0 < alpha) :
    ∀ᶠ n : ℕ in atTop,
      Real.log (logarithmicTailTolerance n (D + 5) / 4)⁻¹ + 1 / 2 ≤
        (n : ℝ) ^ alpha := by
  have hlogSmall :=
    ((isLittleO_log_rpow_atTop halpha).comp_tendsto
      tendsto_natCast_atTop_atTop).const_mul_left 8
  have hlarge : ∀ᶠ n : ℕ in atTop, 8 ≤ (n : ℝ) ^ alpha :=
    ((tendsto_rpow_atTop halpha).comp tendsto_natCast_atTop_atTop).eventually
      (eventually_ge_atTop 8)
  have hqPower :=
    ((isLittleO_log_rpow_rpow_atTop (D + 5) (by norm_num : (0 : ℝ) < 1)).comp_tendsto
      tendsto_natCast_atTop_atTop).const_mul_left 4
  filter_upwards [hlogSmall.eventuallyLE, hlarge, hqPower.eventuallyLE,
    eventually_ge_atTop 4] with n hlogSmall hlarge hqPower hn
  have hnreal : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hlogn : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  have hq : 0 < logarithmicTailTolerance n (D + 5) :=
    logarithmicTailTolerance_pos (by omega) (D + 5)
  have hqLower : 4 / (n : ℝ) ≤ logarithmicTailTolerance n (D + 5) := by
    have hp : 4 * (Real.log (n : ℝ)) ^ (D + 5) ≤ (n : ℝ) := by
      have hpNonneg : 0 ≤ 4 * (Real.log (n : ℝ)) ^ (D + 5) := by positivity
      have hnNonneg : 0 ≤ (n : ℝ) := hnreal.le
      simpa only [Function.comp_apply, Real.norm_eq_abs,
        abs_of_nonneg hpNonneg, abs_of_nonneg hnNonneg, Real.rpow_one] using hqPower
    dsimp only [logarithmicTailTolerance]
    rw [Real.rpow_neg hlogn.le]
    have hfrac : 4 / (n : ℝ) ≤ 1 / (Real.log (n : ℝ)) ^ (D + 5) := by
      apply (div_le_div_iff₀ hnreal (Real.rpow_pos_of_pos hlogn _)).mpr
      simpa only [one_mul] using hp
    simpa only [one_div] using hfrac
  have hinv : (logarithmicTailTolerance n (D + 5) / 4)⁻¹ ≤ (n : ℝ) := by
    have hdelta : 0 < logarithmicTailTolerance n (D + 5) / 4 := by positivity
    have hdeltaLower : (n : ℝ)⁻¹ ≤ logarithmicTailTolerance n (D + 5) / 4 := by
      calc
        (n : ℝ)⁻¹ = (4 / (n : ℝ)) / 4 := by ring
        _ ≤ logarithmicTailTolerance n (D + 5) / 4 := by gcongr
    simpa only [inv_inv] using
      (inv_le_inv₀ hdelta (inv_pos.mpr hnreal)).mpr hdeltaLower
  have hlogBound : Real.log (logarithmicTailTolerance n (D + 5) / 4)⁻¹ ≤
      Real.log (n : ℝ) := Real.log_le_log (by positivity) hinv
  have hlogPower : 8 * Real.log (n : ℝ) ≤ (n : ℝ) ^ alpha := by
    have hnonneg : 0 ≤ 8 * Real.log (n : ℝ) := by positivity
    simpa only [Function.comp_apply, Real.norm_eq_abs,
      abs_of_nonneg hnonneg,
      abs_of_nonneg (Real.rpow_nonneg hnreal.le _)] using hlogSmall
  linarith

/-- The rank-weighted outer Gaussian quantile contributes only one
subpower factor to the explicit source radius. -/
theorem eventually_scheduledOuterGaussianScale_le_subpower
    (R D alpha : ℝ) (hR : 0 < R) (hD : 0 ≤ D) (halpha : 0 < alpha) :
    ∀ᶠ n : ℕ in atTop,
      let r := logarithmicHiddenRank R n
      let q := logarithmicTailTolerance n (D + 5)
      1 + (r : ℝ) * (fullEntryGaussianOuterThreshold n r q) ^ 2 ≤
        (n : ℝ) ^ alpha := by
  have hlogSmall :=
    ((isLittleO_log_rpow_atTop halpha).comp_tendsto
      tendsto_natCast_atTop_atTop).const_mul_left 10
  have hqPower :=
    (isLittleO_log_rpow_rpow_atTop (D + 5) (by norm_num : (0 : ℝ) < 1)).comp_tendsto
      tendsto_natCast_atTop_atTop
  have hrank := eventually_logarithmicHiddenRank_cast_le_two_mul (R := R)
  have hrankPos := (tendsto_logarithmicHiddenRank_atTop hR).eventually
    (eventually_ge_atTop 1)
  have hlogAtTop : Tendsto (fun n : ℕ ↦ Real.log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [hlogSmall.eventuallyLE, hqPower.eventuallyLE, hrank, hrankPos,
    hlogAtTop.eventually (eventually_ge_atTop 1), eventually_ge_atTop 20] with
      n hlogSmall hqPower hrank hrankPos hlogOne hn
  dsimp only
  let r := logarithmicHiddenRank R n
  let q := logarithmicTailTolerance n (D + 5)
  let count := fullEntryGaussianCoordinateCount n r
  have hnpos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hnlarge : (20 : ℝ) ≤ n := by exact_mod_cast hn
  have hrpos : (0 : ℝ) < r := by exact_mod_cast hrankPos
  have hlogn : 0 < Real.log (n : ℝ) := by linarith
  have hqpos : 0 < q := logarithmicTailTolerance_pos (by omega) (D + 5)
  have hqone : q ≤ 1 := by
    dsimp only [q, logarithmicTailTolerance]
    exact Real.rpow_le_one_of_one_le_of_nonpos hlogOne (by linarith)
  have hqLower : 1 / (n : ℝ) ≤ q := by
    have hp : (Real.log (n : ℝ)) ^ (D + 5) ≤ (n : ℝ) := by
      have hpNonneg : 0 ≤ (Real.log (n : ℝ)) ^ (D + 5) := by positivity
      simpa only [Function.comp_apply, Real.norm_eq_abs,
        abs_of_nonneg hpNonneg, abs_of_nonneg hnpos.le, Real.rpow_one] using hqPower
    dsimp only [q, logarithmicTailTolerance]
    rw [Real.rpow_neg hlogn.le]
    simpa only [one_div] using
      (one_div_le_one_div_of_le (Real.rpow_pos_of_pos hlogn _) hp)
  have hqinv : q⁻¹ ≤ (n : ℝ) := by
    simpa only [one_div, inv_inv] using
      (inv_le_inv₀ hqpos (inv_pos.mpr hnpos)).mpr (by simpa only [one_div] using hqLower)
  have hcountPos : (0 : ℝ) < count := by
    dsimp only [count, fullEntryGaussianCoordinateCount]
    positivity
  have hcount : (count : ℝ) ≤ 10 * (n : ℝ) ^ 2 := by
    dsimp only [count, fullEntryGaussianCoordinateCount, r]
    push_cast
    nlinarith [mul_nonneg (sub_nonneg.mpr hrank) hnpos.le]
  have hratio : 2 * (count : ℝ) / q ≤ 20 * (n : ℝ) ^ 3 := by
    calc
      2 * (count : ℝ) / q = 2 * (count : ℝ) * q⁻¹ := by ring
      _ ≤ 2 * (10 * (n : ℝ) ^ 2) * (n : ℝ) := by gcongr
      _ = 20 * (n : ℝ) ^ 3 := by ring
  have hratioPos : 0 < 2 * (count : ℝ) / q := by positivity
  have hbudget : q ≤ 2 * (count : ℝ) := by
    have hcountTwo : (2 : ℝ) ≤ count := by
      dsimp only [count, fullEntryGaussianCoordinateCount]
      push_cast
      nlinarith [mul_nonneg (Nat.cast_nonneg n : (0 : ℝ) ≤ n)
        (Nat.cast_nonneg r : (0 : ℝ) ≤ r)]
    linarith
  have hlogRatioNonneg : 0 ≤ Real.log (2 * (count : ℝ) / q) :=
    Real.log_nonneg ((le_div_iff₀ hqpos).mpr (by simpa using hbudget))
  have hlogRatio : Real.log (2 * (count : ℝ) / q) ≤
      4 * Real.log (n : ℝ) := by
    calc
      Real.log (2 * (count : ℝ) / q) ≤ Real.log (20 * (n : ℝ) ^ 3) :=
        Real.log_le_log hratioPos hratio
      _ = Real.log 20 + 3 * Real.log (n : ℝ) := by
        rw [Real.log_mul (by norm_num : (20 : ℝ) ≠ 0) (pow_ne_zero 3 hnpos.ne'),
          Real.log_pow]
        ring
      _ ≤ 4 * Real.log (n : ℝ) := by
        have hlog20 : Real.log (20 : ℝ) ≤ Real.log (n : ℝ) :=
          Real.log_le_log (by norm_num) hnlarge
        linarith
  have hlogCap : 10 * Real.log (n : ℝ) ≤ (n : ℝ) ^ alpha := by
    have hnonneg : 0 ≤ 10 * Real.log (n : ℝ) := by positivity
    simpa only [Function.comp_apply, Real.norm_eq_abs,
      abs_of_nonneg hnonneg,
      abs_of_nonneg (Real.rpow_nonneg hnpos.le _)] using hlogSmall
  have hscaleEq : 1 + (r : ℝ) * (fullEntryGaussianOuterThreshold n r q) ^ 2 =
      1 + (2 / 3 : ℝ) * Real.log (2 * (count : ℝ) / q) := by
    unfold fullEntryGaussianOuterThreshold
    rw [Real.sq_sqrt (mul_nonneg
      (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2)
        (NNReal.coe_nonneg (outerWeightVariance r))) hlogRatioNonneg)]
    rw [outerWeightVariance_coe]
    field_simp
  rw [hscaleEq]
  calc
    1 + (2 / 3 : ℝ) * Real.log (2 * (count : ℝ) / q) ≤
        1 + (2 / 3 : ℝ) * (4 * Real.log (n : ℝ)) := by gcongr
    _ ≤ 10 * Real.log (n : ℝ) := by linarith
    _ ≤ (n : ℝ) ^ alpha := hlogCap

/-- A direct upper bound for the exact scalar Taylor-degree selector,
valid even when the logarithm in the ceiling is negative. -/
theorem invTwoPowElevenLogDegree_succ_le_absLog (C epsilon : ℝ) :
    ((invTwoPowElevenLogDegree C epsilon + 1 : ℕ) : ℝ) ≤
      12 + 4 * |Real.log
        (((4 : ℝ) ^ 11 * ((11 : ℕ).factorial : ℝ) * C) / epsilon)| := by
  let t := 4 * Real.log
    (((4 : ℝ) ^ 11 * ((11 : ℕ).factorial : ℝ) * C) / epsilon)
  have hceil : (Nat.ceil t : ℝ) ≤ |t| + 1 := by
    calc
      (Nat.ceil t : ℝ) ≤ (Nat.ceil |t| : ℝ) := by
        exact_mod_cast Nat.ceil_le_ceil (le_abs_self t)
      _ ≤ |t| + 1 := (Nat.ceil_lt_add_one (abs_nonneg t)).le
  unfold invTwoPowElevenLogDegree
  push_cast
  dsimp only [t] at hceil
  rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 4)] at hceil
  linarith

/-- Four common scalar caps imply a fifth-power cap on the explicit
finite-rank Gaussian high-source radius. -/
theorem initializationStrictHighFiniteRankGaussianSourceRadius_le_fifthPower
    (r M : ℕ) (W delta X : ℝ) (hX : 4 ≤ X)
    (hscale : 1 + (r : ℝ) * W ^ 2 ≤ X)
    (hrank : ((r + 1 : ℕ) : ℝ) ≤ X)
    (hdegree : ((M + 1 : ℕ) : ℝ) ≤ X)
    (hlogNonneg : 0 ≤ Real.log delta⁻¹ + 1 / 2)
    (hlog : Real.log delta⁻¹ + 1 / 2 ≤ X) :
    initializationStrictHighFiniteRankGaussianSourceRadius r M W delta ≤ X ^ 5 := by
  let a : ℝ := ((r + 1 : ℕ) : ℝ)
  let b : ℝ := ((M + 1 : ℕ) : ℝ)
  let c : ℝ := 1 + (r : ℝ) * W ^ 2
  let d : ℝ := Real.log delta⁻¹ + 1 / 2
  have ha : 0 ≤ a := by dsimp [a]; positivity
  have hb : 0 ≤ b := by dsimp [b]; positivity
  have hc : 0 ≤ c := by dsimp [c]; positivity
  have hXnonneg : 0 ≤ X := by linarith
  have hprod : c * ((4 / 3 : ℝ) * (a * b) * d) ≤ 2 * X ^ 4 := by
    calc
      c * ((4 / 3 : ℝ) * (a * b) * d) ≤
          X * ((4 / 3 : ℝ) * (X * X) * X) := by
            gcongr
      _ ≤ 2 * X ^ 4 := by nlinarith [sq_nonneg X]
  have hrad : 0 ≤ (4 / 3 : ℝ) * (a * b) * d := by positivity
  have hsqrtBound : Real.sqrt c * Real.sqrt ((4 / 3 : ℝ) * (a * b) * d) ≤
      2 * X ^ 2 := by
    have hsq : (Real.sqrt c * Real.sqrt ((4 / 3 : ℝ) * (a * b) * d)) ^ 2 ≤
        (2 * X ^ 2) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hc, Real.sq_sqrt hrad]
      nlinarith [sq_nonneg (X ^ 2)]
    nlinarith [Real.sqrt_nonneg c,
      Real.sqrt_nonneg ((4 / 3 : ℝ) * (a * b) * d),
      mul_nonneg (Real.sqrt_nonneg c)
        (Real.sqrt_nonneg ((4 / 3 : ℝ) * (a * b) * d))]
  have hpower : 2 * X ^ 2 + 1 ≤ X ^ 5 := by
    have hXsq : 1 ≤ X ^ 2 := by nlinarith
    have hXcube : (3 : ℝ) ≤ X ^ 3 := by
      have hbound := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 3) (by linarith : 3 ≤ X) 3
      nlinarith
    calc
      2 * X ^ 2 + 1 ≤ 3 * X ^ 2 := by linarith
      _ ≤ X ^ 3 * X ^ 2 := mul_le_mul_of_nonneg_right hXcube (by positivity)
      _ = X ^ 5 := by ring
  unfold initializationStrictHighFiniteRankGaussianSourceRadius
    initializationStrictHighFiniteRankGaussianAmplitudeRadius
  have hcast : (((r + 1) * (M + 1) : ℕ) : ℝ) = a * b := by
    simp only [a, b, Nat.cast_mul]
  rw [show 1 + (r : ℝ) * W ^ 2 = c from rfl, hcast]
  calc
    Real.sqrt c * Real.sqrt ((4 * (a * b) / 3) * d) + 1 ≤
        2 * X ^ 2 + 1 := by
          convert add_le_add_right hsqrtBound 1 using 1 <;> ring
    _ ≤ X ^ 5 := hpower

/-- The requested radius cap follows from one explicit asymptotic estimate:
the canonical general-`δ` Taylor degree must be subpower.  The other three
factors are discharged above without additional hypotheses. -/
theorem eventually_scheduledFiniteRankGaussianSourceRadius_le_fortiethPower_of_degree
    {R D : ℝ} (hR : 2 ≤ R) (hD : 0 ≤ D)
    (hdegree : ∀ᶠ n : ℕ in atTop,
      let r := logarithmicHiddenRank R n
      let q := logarithmicTailTolerance n (D + 5)
      ((generalDeltaStrictTailDegree n r (q / 4) 1 (1 / (n : ℝ) ^ 20) + 1 : ℕ) : ℝ) ≤
        (n : ℝ) ^ ((1 : ℝ) / 200)) :
    ∀ᶠ n : ℕ in atTop,
      let r := logarithmicHiddenRank R n
      let q := logarithmicTailTolerance n (D + 5)
      let W := fullEntryGaussianOuterThreshold n r q
      let M := generalDeltaStrictTailDegree n r (q / 4) 1 (1 / (n : ℝ) ^ 20)
      initializationStrictHighFiniteRankGaussianSourceRadius r M W (q / 4) ≤
        (n : ℝ) ^ ((1 : ℝ) / 40) := by
  have hqOne := eventually_logarithmicTailTolerance_lt
    (show 0 < D + 5 by linarith) zero_lt_one
  have hX : ∀ᶠ n : ℕ in atTop, 4 ≤ (n : ℝ) ^ ((1 : ℝ) / 200) :=
    ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 200)).comp
      tendsto_natCast_atTop_atTop).eventually (eventually_ge_atTop 4)
  filter_upwards [hdegree,
    eventually_logarithmicHiddenRank_succ_le_subpower R (1 / 200) (by norm_num),
    eventually_scheduledOuterGaussianScale_le_subpower R D (1 / 200)
      (by linarith) hD (by norm_num),
    eventually_scheduledFiniteRankGaussianLog_le_subpower D (1 / 200) (by norm_num),
    hqOne, hX, eventually_ge_atTop 2] with
      n hdegree hrank hscale hlog hqOne hX hn
  dsimp only at hdegree hrank hscale hlog ⊢
  let r := logarithmicHiddenRank R n
  let q := logarithmicTailTolerance n (D + 5)
  let W := fullEntryGaussianOuterThreshold n r q
  let M := generalDeltaStrictTailDegree n r (q / 4) 1 (1 / (n : ℝ) ^ 20)
  have hqpos : 0 < q := logarithmicTailTolerance_pos (by omega) (D + 5)
  have hdelta : 0 < q / 4 := by positivity
  have hdeltaOne : q / 4 ≤ 1 := by dsimp only [q]; linarith
  have hlogNonneg : 0 ≤ Real.log (q / 4)⁻¹ + 1 / 2 := by
    have hinv : (1 : ℝ) ≤ (q / 4)⁻¹ := (one_le_inv₀ hdelta).mpr hdeltaOne
    have hlogNonneg : 0 ≤ Real.log (q / 4)⁻¹ := Real.log_nonneg hinv
    linarith
  have hpower : ((n : ℝ) ^ ((1 : ℝ) / 200)) ^ 5 =
      (n : ℝ) ^ ((1 : ℝ) / 40) := by
    rw [← Real.rpow_natCast,
      ← Real.rpow_mul (show (0 : ℝ) ≤ n by positivity)]
    norm_num
  rw [← hpower]
  exact initializationStrictHighFiniteRankGaussianSourceRadius_le_fifthPower
    r M W (q / 4) ((n : ℝ) ^ ((1 : ℝ) / 200)) hX hscale hrank hdegree
    hlogNonneg hlog

#print axioms eventually_logarithmicHiddenRank_succ_le_subpower
#print axioms eventually_scheduledFiniteRankGaussianLog_le_subpower
#print axioms eventually_scheduledOuterGaussianScale_le_subpower
#print axioms initializationStrictHighFiniteRankGaussianSourceRadius_le_fifthPower
#print axioms eventually_scheduledFiniteRankGaussianSourceRadius_le_fortiethPower_of_degree

end

end MMNNTrain
