import MMNNTrain.Initialization.Conditioning.OuterWeights.InitializationOuterRowAllUnitFourthScalarCalibration
import MMNNTrain.Initialization.Reference.InitializationPositiveStrictLocalizedProjectionErrorScale

/-!
# Logarithmic-rank size of the calibrated outer-row fourth tolerance

The calibrated net tolerance is lower order than the Gaussian fourth-moment
baseline at logarithmic hidden rank. This is a scalar comparison only.
-/

namespace MMNNTrain

open Filter Topology

noncomputable section

private theorem log_calibrated_row_threshold_le_two_subpower
    (n r : ℕ) {δ x : ℝ}
    (hn : 0 < (n : ℝ)) (hr : 0 < (r : ℝ)) (hδ : 0 < δ)
    (hx : 2 ≤ x) (hlogn : Real.log (n : ℝ) ≤ x)
    (hrx : (r : ℝ) ≤ x) (hlogδinv : Real.log δ⁻¹ ≤ x) :
    initializationAllOuterWeightRowEnergyThreshold n r δ ≤ 2 * x ^ 2 := by
  have hfour : 0 < 4 * (n : ℝ) := by positivity
  have hratio : 0 < (r : ℝ) / δ := div_pos hr hδ
  have hlog4n : Real.log (4 * (n : ℝ)) ≤ 3 + x := by
    rw [Real.log_mul (by norm_num : (4 : ℝ) ≠ 0) hn.ne']
    have hlog4 : Real.log (4 : ℝ) ≤ 3 := by
      have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 4)
      linarith
    linarith
  have hlogratio : Real.log ((r : ℝ) / δ) ≤ x ^ 2 := by
    rw [show (r : ℝ) / δ = (r : ℝ) * δ⁻¹ by ring,
      Real.log_mul hr.ne' (inv_pos.mpr hδ).ne']
    have hlogr : Real.log (r : ℝ) ≤ (r : ℝ) - 1 :=
      Real.log_le_sub_one_of_pos hr
    nlinarith [sq_nonneg (x - 2)]
  have hlog : Real.log (4 * (n : ℝ) * (r : ℝ) / δ) ≤
      3 + x + x ^ 2 := by
    have heq : 4 * (n : ℝ) * (r : ℝ) / δ =
        (4 * (n : ℝ)) * ((r : ℝ) / δ) := by ring
    rw [heq, Real.log_mul hfour.ne' hratio.ne']
    linarith
  unfold initializationAllOuterWeightRowEnergyThreshold
  have hlast : (2 / 3 : ℝ) * (3 + x + x ^ 2) ≤ 2 * x ^ 2 := by
    nlinarith [sq_nonneg (x - 2)]
  exact (mul_le_mul_of_nonneg_left hlog (by norm_num)).trans hlast

private theorem log_calibrated_net_ratio_le_ten_subpower
    (_n r : ℕ) {δ x : ℝ}
    (hr : 0 < (r : ℝ)) (hδ : 0 < δ)
    (hx : 2 ≤ x) (hrx : (r : ℝ) ≤ x) (hlogδinv : Real.log δ⁻¹ ≤ x) :
    Real.log (2 * (((8 * r + 1) ^ r : ℕ) : ℝ) / δ) ≤ 10 * x ^ 2 := by
  let a : ℝ := ((8 * r + 1 : ℕ) : ℝ)
  have ha : 0 < a := by dsimp [a]; positivity
  have hG : 0 < (((8 * r + 1) ^ r : ℕ) : ℝ) := by positivity
  have hlogBase : Real.log a ≤ 8 * (r : ℝ) := by
    have h := Real.log_le_sub_one_of_pos ha
    calc
      Real.log a ≤ a - 1 := h
      _ = 8 * (r : ℝ) := by dsimp [a]; push_cast; ring
  have hlogInv : Real.log δ⁻¹ ≤ x := hlogδinv
  have heq : 2 * (((8 * r + 1) ^ r : ℕ) : ℝ) / δ =
      2 * (a ^ r) * δ⁻¹ := by
    dsimp [a]
    push_cast
    ring
  rw [heq]
  calc
    Real.log (2 * a ^ r * δ⁻¹) =
        Real.log (2 * a ^ r) + Real.log δ⁻¹ :=
      Real.log_mul (mul_pos (by norm_num : (0 : ℝ) < 2) (pow_pos ha _)).ne'
        (inv_pos.mpr hδ).ne'
    _ = Real.log 2 + (r : ℝ) * Real.log a + Real.log δ⁻¹ := by
      rw [Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) (pow_pos ha _).ne',
        Real.log_pow]
    _ ≤ 10 * x ^ 2 := by
      have hlog2 : Real.log (2 : ℝ) ≤ 1 := by
        have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
        linarith
      have hrr : (r : ℝ) * Real.log a ≤ 8 * x ^ 2 := by
        calc
          (r : ℝ) * Real.log a ≤ (r : ℝ) * (8 * (r : ℝ)) :=
            mul_le_mul_of_nonneg_left hlogBase hr.le
          _ = 8 * (r : ℝ) ^ 2 := by ring
          _ ≤ 8 * x ^ 2 := by gcongr
      nlinarith [sq_nonneg (x - 2)]

private theorem outerRowFourthNetTolerance_le_gaussianBaseline_of_caps
    (n r : ℕ) (δ x : ℝ) (hn : 3 ≤ n) (hr : 1 ≤ r)
    (hδ : 0 < δ) (hδone : δ ≤ 1) (hx : 2 ≤ x)
    (hlog : Real.log (n : ℝ) ≤ x) (hrx : (r : ℝ) ≤ x)
    (hlogδinv : Real.log δ⁻¹ ≤ x) (hpow : x ^ 40 = (n : ℝ)) :
    outerRowFourthNetTolerance n r δ ≤
      (n : ℝ) * (outerWeightVariance r : ℝ) ^ 2 := by
  have hnreal : 0 < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hrreal : 0 < (r : ℝ) := by exact_mod_cast (by omega : 0 < r)
  have hτcap : initializationAllOuterWeightRowEnergyThreshold n r δ ≤ 2 * x ^ 2 :=
    log_calibrated_row_threshold_le_two_subpower n r hnreal hrreal hδ hx hlog hrx
      hlogδinv
  have hLcap : Real.log (2 * (((8 * r + 1) ^ r : ℕ) : ℝ) / δ) ≤ 10 * x ^ 2 :=
    log_calibrated_net_ratio_le_ten_subpower n r hrreal hδ hx hrx hlogδinv
  have hδle : δ ≤ 4 * (n : ℝ) * (r : ℝ) := by
    have hnOne : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
    have hrOne : (1 : ℝ) ≤ r := by exact_mod_cast hr
    have hprod := one_le_mul_of_one_le_of_one_le hnOne hrOne
    nlinarith
  have hτnonneg : 0 ≤ initializationAllOuterWeightRowEnergyThreshold n r δ :=
    initializationAllOuterWeight_rowEnergyThreshold_nonneg n r (by omega) (by omega)
      hδ hδle
  have hLnonneg : 0 ≤ Real.log (2 * (((8 * r + 1) ^ r : ℕ) : ℝ) / δ) := by
    have hG : (1 : ℝ) ≤ (((8 * r + 1) ^ r : ℕ) : ℝ) := by
      exact_mod_cast Nat.one_le_pow' r (8 * r)
    apply Real.log_nonneg
    apply (le_div_iff₀ hδ).mpr
    nlinarith
  have hτsq : outerRowFourthTruncationThreshold n r δ ^ 2 =
      initializationAllOuterWeightRowEnergyThreshold n r δ := by
    simp only [outerRowFourthTruncationThreshold, Real.sq_sqrt hτnonneg]
  have hτfour : outerRowFourthTruncationThreshold n r δ ^ 4 ≤ 4 * x ^ 4 := by
    calc
      outerRowFourthTruncationThreshold n r δ ^ 4 =
          (initializationAllOuterWeightRowEnergyThreshold n r δ) ^ 2 := by
        rw [← hτsq]
        ring
      _ ≤ (2 * x ^ 2) ^ 2 := by gcongr
      _ = 4 * x ^ 4 := by ring
  have hroot : Real.sqrt (((n : ℝ) / 2) *
      Real.log (2 * (((8 * r + 1) ^ r : ℕ) : ℝ) / δ)) ≤
        Real.sqrt ((n : ℝ) / 2 * (10 * x ^ 2)) := by
    apply Real.sqrt_le_sqrt
    exact mul_le_mul_of_nonneg_left hLcap (by positivity)
  have hxnonneg : 0 ≤ x := by linarith
  have hroot2 : Real.sqrt ((n : ℝ) / 2 * (10 * x ^ 2)) ≤
      Real.sqrt (5 * (n : ℝ)) * x := by
    rw [show (n : ℝ) / 2 * (10 * x ^ 2) = (5 * (n : ℝ)) * x ^ 2 by ring,
      Real.sqrt_mul (by positivity : 0 ≤ 5 * (n : ℝ)), Real.sqrt_sq_eq_abs,
      abs_of_nonneg hxnonneg]
  have htolerance : outerRowFourthNetTolerance n r δ ≤
      4 * x ^ 5 * Real.sqrt (5 * (n : ℝ)) := by
    unfold outerRowFourthNetTolerance
    have hroot' := hroot.trans hroot2
    calc
      outerRowFourthTruncationThreshold n r δ ^ 4 *
          Real.sqrt (((n : ℝ) / 2) *
            Real.log (2 * (((8 * r + 1) ^ r : ℕ) : ℝ) / δ)) ≤
          (4 * x ^ 4) * (Real.sqrt (5 * (n : ℝ)) * x) := by
        apply mul_le_mul hτfour hroot' (Real.sqrt_nonneg _) (by positivity)
      _ = 4 * x ^ 5 * Real.sqrt (5 * (n : ℝ)) := by ring
  have hx26 : (6480 : ℝ) ≤ x ^ 26 := by
    have h := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) hx 26
    norm_num at h ⊢
    linarith
  have hpoly : 16 * x ^ 10 * (5 * (n : ℝ)) * (9 * (r : ℝ) ^ 2) ^ 2 ≤
      (n : ℝ) ^ 2 := by
    have hr4 : (r : ℝ) ^ 4 ≤ x ^ 4 := by gcongr
    have hcoef : (6480 : ℝ) * x ^ 14 ≤ x ^ 40 := by
      calc
        (6480 : ℝ) * x ^ 14 ≤ x ^ 26 * x ^ 14 :=
          mul_le_mul_of_nonneg_right hx26 (by positivity)
        _ = x ^ 40 := by ring
    rw [← hpow]
    nlinarith [mul_nonneg (sub_nonneg.mpr hr4)
      (show 0 ≤ x ^ 10 * x ^ 40 by positivity)]
  have hscalar : 4 * x ^ 5 * Real.sqrt (5 * (n : ℝ)) ≤
      (n : ℝ) / (9 * (r : ℝ) ^ 2) := by
    have hleft : 0 ≤ 4 * x ^ 5 * Real.sqrt (5 * (n : ℝ)) := by positivity
    have hright : 0 ≤ (n : ℝ) / (9 * (r : ℝ) ^ 2) := by positivity
    apply (sq_le_sq₀ hleft hright).mp
    rw [mul_pow, Real.sq_sqrt (by positivity : 0 ≤ 5 * (n : ℝ))]
    rw [div_pow]
    apply (le_div_iff₀ (by positivity : 0 < (9 * (r : ℝ) ^ 2) ^ 2)).mpr
    nlinarith only [hpoly]
  have hvariance : (n : ℝ) * (outerWeightVariance r : ℝ) ^ 2 =
      (n : ℝ) / (9 * (r : ℝ) ^ 2) := by
    rw [outerWeightVariance_coe]
    field_simp
    <;> ring
  calc
    outerRowFourthNetTolerance n r δ ≤ 4 * x ^ 5 * Real.sqrt (5 * (n : ℝ)) := htolerance
    _ ≤ (n : ℝ) / (9 * (r : ℝ) ^ 2) := hscalar
    _ = (n : ℝ) * (outerWeightVariance r : ℝ) ^ 2 := hvariance.symm

/-- The explicit net tolerance is eventually at most the Gaussian fourth
moment baseline `n/(9r²)` at polylogarithmic hidden rank. -/
theorem eventually_outerRowFourthNetTolerance_le_gaussianBaseline
    (R D : ℝ) (hR : 0 < R) (hD : 0 ≤ D) :
    ∀ᶠ n : ℕ in atTop,
      let r := logarithmicHiddenRank R n
      let δ := (Real.log (n : ℝ)) ^ (-D)
      outerRowFourthNetTolerance n r δ ≤
        (n : ℝ) * (outerWeightVariance r : ℝ) ^ 2 := by
  have hrank := eventually_logarithmicHiddenRank_cast_le_fortiethPower R
  have hlog := eventually_abs_log_rpow_le_fortiethPower (1 : ℝ)
  have hδinv := eventually_abs_log_rpow_le_fortiethPower D
  have hrpos : ∀ᶠ n : ℕ in atTop, 0 < logarithmicHiddenRank R n :=
    (tendsto_logarithmicHiddenRank_atTop hR).eventually (eventually_gt_atTop 0)
  have hxlarge : ∀ᶠ n : ℕ in atTop,
      2 ≤ (n : ℝ) ^ ((1 : ℝ) / 40) :=
    ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < (1 : ℝ) / 40)).comp
      tendsto_natCast_atTop_atTop).eventually (eventually_ge_atTop 2)
  have hloglarge : ∀ᶠ n : ℕ in atTop,
      1 ≤ Real.log (n : ℝ) :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually
      (eventually_ge_atTop 1)
  filter_upwards [hrank, hlog, hδinv, hrpos, hxlarge, hloglarge,
    eventually_ge_atTop 3] with n hrank hlog hδinv hrpos hxlarge hloglarge hn
  let r := logarithmicHiddenRank R n
  let ell := Real.log (n : ℝ)
  let δ := ell ^ (-D)
  let x := (n : ℝ) ^ ((1 : ℝ) / 40)
  have hnreal : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hrreal : 0 < (r : ℝ) := Nat.cast_pos.mpr hrpos
  have hell : 0 < ell := Real.log_pos (by exact_mod_cast (show 1 < n by omega))
  have hδ : 0 < δ := Real.rpow_pos_of_pos hell _
  have hδinv' : δ⁻¹ ≤ x := by
    have hpow : δ⁻¹ = ell ^ D := by
      dsimp [δ]
      rw [Real.rpow_neg hell.le, inv_inv]
    rw [hpow]
    simpa only [ell, x, Real.rpow_one,
      abs_of_nonneg (Real.rpow_nonneg hell.le _)] using hδinv
  have hlogδinv' : Real.log δ⁻¹ ≤ x := by
    have hlogle := Real.log_le_sub_one_of_pos (inv_pos.mpr hδ)
    linarith
  have hlog' : ell ≤ x := by
    simpa only [ell, x, Real.rpow_one, abs_of_nonneg hell.le] using hlog
  have hδone : δ ≤ 1 := by
    exact Real.rpow_le_one_of_one_le_of_nonpos hloglarge (neg_nonpos.mpr hD)
  have hτcap : initializationAllOuterWeightRowEnergyThreshold n r δ ≤ 2 * x ^ 2 :=
    log_calibrated_row_threshold_le_two_subpower n r hnreal hrreal hδ hxlarge
      hlog' hrank hlogδinv'
  have hLcap : Real.log (2 * (((8 * r + 1) ^ r : ℕ) : ℝ) / δ) ≤
      10 * x ^ 2 :=
    log_calibrated_net_ratio_le_ten_subpower n r hrreal hδ hxlarge hrank hlogδinv'
  have hτnonneg : 0 ≤ initializationAllOuterWeightRowEnergyThreshold n r δ := by
    apply initializationAllOuterWeight_rowEnergyThreshold_nonneg n r
      (by omega) (by omega) hδ
    have hnOne : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
    have hrOne : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hrpos
    have hprod := one_le_mul_of_one_le_of_one_le hnOne hrOne
    nlinarith
  have hLnonneg : 0 ≤ Real.log (2 * (((8 * r + 1) ^ r : ℕ) : ℝ) / δ) := by
    have hG : (1 : ℝ) ≤ (((8 * r + 1) ^ r : ℕ) : ℝ) := by
      exact_mod_cast Nat.one_le_pow' r (8 * r)
    apply Real.log_nonneg
    apply (le_div_iff₀ hδ).mpr
    nlinarith
  have hτsq : outerRowFourthTruncationThreshold n r δ ^ 2 =
      initializationAllOuterWeightRowEnergyThreshold n r δ := by
    simp only [outerRowFourthTruncationThreshold, Real.sq_sqrt hτnonneg]
  have hτfour : outerRowFourthTruncationThreshold n r δ ^ 4 ≤ 4 * x ^ 4 := by
    calc
      outerRowFourthTruncationThreshold n r δ ^ 4 =
          (initializationAllOuterWeightRowEnergyThreshold n r δ) ^ 2 := by
        rw [← hτsq]; ring
      _ ≤ (2 * x ^ 2) ^ 2 := by gcongr
      _ = 4 * x ^ 4 := by ring
  have hroot : Real.sqrt (((n : ℝ) / 2) *
      Real.log (2 * (((8 * r + 1) ^ r : ℕ) : ℝ) / δ)) ≤
      Real.sqrt ((n : ℝ) / 2 * (10 * x ^ 2)) := by
    apply Real.sqrt_le_sqrt
    exact mul_le_mul_of_nonneg_left hLcap (by positivity)
  have hroot2 : Real.sqrt ((n : ℝ) / 2 * (10 * x ^ 2)) ≤
      Real.sqrt (5 * (n : ℝ)) * x := by
    have hxnonneg : 0 ≤ x := by linarith
    rw [show (n : ℝ) / 2 * (10 * x ^ 2) = (5 * (n : ℝ)) * x ^ 2 by ring,
      Real.sqrt_mul (by positivity : 0 ≤ 5 * (n : ℝ)), Real.sqrt_sq_eq_abs,
      abs_of_nonneg hxnonneg]
  have htolerance : outerRowFourthNetTolerance n r δ ≤
      4 * x ^ 5 * Real.sqrt (5 * (n : ℝ)) := by
    unfold outerRowFourthNetTolerance
    have hTnonneg : 0 ≤ outerRowFourthTruncationThreshold n r δ ^ 4 := by positivity
    have hroot' := hroot.trans hroot2
    calc
      outerRowFourthTruncationThreshold n r δ ^ 4 *
          Real.sqrt (((n : ℝ) / 2) *
            Real.log (2 * (((8 * r + 1) ^ r : ℕ) : ℝ) / δ)) ≤
          (4 * x ^ 4) * (Real.sqrt (5 * (n : ℝ)) * x) := by
        apply mul_le_mul hτfour hroot' (Real.sqrt_nonneg _) (by positivity)
      _ = 4 * x ^ 5 * Real.sqrt (5 * (n : ℝ)) := by ring
  have hrxpos : 0 < (r : ℝ) := hrreal
  have hxpos : 0 < x := by linarith
  have hpow : x ^ 40 = (n : ℝ) := by
    dsimp [x]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hnreal)]
    norm_num
  have hx26 : (6480 : ℝ) ≤ x ^ 26 := by
    have h := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) hxlarge 26
    norm_num at h ⊢
    linarith
  have hpoly : 16 * x ^ 10 * (5 * (n : ℝ)) * (9 * (r : ℝ) ^ 2) ^ 2 ≤
      (n : ℝ) ^ 2 := by
    have hr4 : (r : ℝ) ^ 4 ≤ x ^ 4 := by gcongr
    have hcoef : (6480 : ℝ) * x ^ 14 ≤ x ^ 40 := by
      calc
        (6480 : ℝ) * x ^ 14 ≤ x ^ 26 * x ^ 14 :=
          mul_le_mul_of_nonneg_right hx26 (by positivity)
        _ = x ^ 40 := by ring
    rw [← hpow]
    nlinarith [mul_nonneg (sub_nonneg.mpr hr4)
      (show 0 ≤ x ^ 10 * x ^ 40 by positivity)]
  have hscalar : 4 * x ^ 5 * Real.sqrt (5 * (n : ℝ)) ≤
      (n : ℝ) / (9 * (r : ℝ) ^ 2) := by
    have hleft : 0 ≤ 4 * x ^ 5 * Real.sqrt (5 * (n : ℝ)) := by positivity
    have hright : 0 ≤ (n : ℝ) / (9 * (r : ℝ) ^ 2) := by positivity
    apply (sq_le_sq₀ hleft hright).mp
    rw [mul_pow, Real.sq_sqrt (by positivity : 0 ≤ 5 * (n : ℝ))]
    rw [div_pow]
    apply (le_div_iff₀ (by positivity : 0 < (9 * (r : ℝ) ^ 2) ^ 2)).mpr
    nlinarith only [hpoly]
  have hvariance : (n : ℝ) * (outerWeightVariance r : ℝ) ^ 2 =
      (n : ℝ) / (9 * (r : ℝ) ^ 2) := by
    rw [outerWeightVariance_coe]
    push_cast
    field_simp
    <;> ring
  simpa only [r, δ] using htolerance.trans (hscalar.trans_eq hvariance.symm)

#print axioms eventually_outerRowFourthNetTolerance_le_gaussianBaseline

/-- The same net tolerance remains below the fourth-moment baseline when
the failure budget is `exp(-(log n)^2)`, hence smaller than every fixed
inverse width power. This is the probability scale needed by `lem: net`. -/
theorem eventually_outerRowFourthNetTolerance_logSquare_le_gaussianBaseline
    (R : ℝ) (hR : 2 ≤ R) :
    ∀ᶠ n : ℕ in atTop,
      let r := logarithmicHiddenRank R n
      let δ := Real.exp (-(Real.log (n : ℝ)) ^ 2)
      outerRowFourthNetTolerance n r δ ≤
        (n : ℝ) * (outerWeightVariance r : ℝ) ^ 2 := by
  have hrank := eventually_logarithmicHiddenRank_cast_le_fortiethPower R
  have hlog := eventually_abs_log_rpow_le_fortiethPower (1 : ℝ)
  have hrankLower := eventually_logarithmicHiddenRank_cast_ge_log_sq hR
  have hrpos : ∀ᶠ n : ℕ in atTop, 0 < logarithmicHiddenRank R n :=
    (tendsto_logarithmicHiddenRank_atTop (by linarith : 0 < R)).eventually
      (eventually_gt_atTop 0)
  have hxlarge : ∀ᶠ n : ℕ in atTop,
      2 ≤ (n : ℝ) ^ ((1 : ℝ) / 40) :=
    ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 40)).comp
      tendsto_natCast_atTop_atTop).eventually (eventually_ge_atTop 2)
  filter_upwards [hrank, hlog, hrankLower, hrpos, hxlarge,
    eventually_ge_atTop 3] with n hrank hlog hrankLower hrpos hxlarge hn
  let r := logarithmicHiddenRank R n
  let ell := Real.log (n : ℝ)
  let δ := Real.exp (-ell ^ 2)
  let x := (n : ℝ) ^ ((1 : ℝ) / 40)
  have hnreal : 0 < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hell : 0 < ell := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  have hrankLower' : ell ^ 2 ≤ (r : ℝ) := by simpa only [r, ell] using hrankLower
  have hrank' : (r : ℝ) ≤ x := by simpa only [r, x] using hrank
  have hlog' : ell ≤ x := by
    simpa only [ell, x, Real.rpow_one, abs_of_nonneg (le_of_lt hell)] using hlog
  have hδ : 0 < δ := by positivity
  have hδone : δ ≤ 1 := by
    dsimp [δ]
    calc
      Real.exp (-ell ^ 2) ≤ Real.exp 0 :=
        Real.exp_le_exp.mpr (by nlinarith [sq_nonneg ell])
      _ = 1 := by simp
  have hinv : δ⁻¹ = Real.exp (ell ^ 2) := by
    dsimp [δ]
    rw [Real.exp_neg]
    simp
  have hlogδinv : Real.log δ⁻¹ ≤ x := by
    rw [hinv, Real.log_exp]
    exact hrankLower'.trans hrank'
  have hpow : x ^ 40 = (n : ℝ) := by
    dsimp [x]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hnreal)]
    norm_num
  have hr : 1 ≤ r := Nat.succ_le_of_lt hrpos
  exact outerRowFourthNetTolerance_le_gaussianBaseline_of_caps n r δ x hn hr
    hδ hδone hxlarge hlog' hrank' hlogδinv hpow

#print axioms eventually_outerRowFourthNetTolerance_logSquare_le_gaussianBaseline

end

end MMNNTrain
