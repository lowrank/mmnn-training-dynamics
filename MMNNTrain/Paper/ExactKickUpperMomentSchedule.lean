import MMNNTrain.Paper.ExactKickUpperMoment
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
## Mathematical correspondence

Role: Paper-specific moment, environment, or chord proof step.
Mathematical content: Specializes fixed-section coordinate moments to the one-hot test at the
inverse-square-root-rank scale, with explicit row hypotheses.
Lean entry:
`lintegral_initialHiddenKickScore_coordinate_abs_rpow_le_of_scheduled_rowCovariance_rowFourth`.
Manuscript references (secondary): `lem: exact kick upper`.
A supporting module is not by itself a proof of the full referenced paper statement.
-/

/-!
# A fixed one-coordinate schedule for exact-kick score moments

This file specializes the fixed-section coordinate moment theorem to the
one-hot test at the natural `rank⁻¹ᐟ²` scale.  The row-covariance,
row-fourth, and residual-cap hypotheses remain explicit: this theorem does
not claim that their simultaneous event is already scheduled.
-/

namespace MMNNTrain

open MeasureTheory
open scoped ENNReal

noncomputable section

/-- A scale-matched fixed schedule for the exact-kick coordinate moment.
The assumptions `R ≥ 2` and `R² ≤ r/4` give `rate = √(r/(4R²))/3`,
`tau = 6 rate`, and `traceLevel = 1/√r`.  In particular the fixed-coordinate
moment has the manuscript scale `O_p((R/√r)^p)`.  All probabilistic row
controls remain visible hypotheses. -/
theorem lintegral_initialHiddenKickScore_coordinate_abs_rpow_le_of_scheduled_rowCovariance_rowFourth
    {n r : ℕ} (hn : 0 < n) (hr : 0 < r)
    (e : NonAmplitudeEnvironment n r) (target v : ℝ → ℝ) (i : Fin r)
    (htarget : Continuous target) (hv : Continuous v)
    (hunit : ∀ y, |v y| ≤ 1) {R p : ℝ}
    (hR : 2 ≤ R)
    (hresidual : ∀ y, |initialResidualOffset e target y| ≤ R)
    (hcov : paperOuterRowCovarianceBound
      (fun k j ↦ initialOuterWeightFromEnvironment e k j))
    (hfourth : exactKickOuterRowFourthBound
      (fun k j ↦ initialOuterWeightFromEnvironment e k j))
    (hRscale : R ^ 2 ≤ (r : ℝ) / 4)
    (hp : 0 < p) :
    let μ : Measure (InitializationCoordinate n r → ℝ) := initializationProbabilitySpace n r
    ∫⁻ z, ENNReal.ofReal
      (|initialHiddenKickScore e target (initializationOutputAmplitudeVector n r z) v i| ^ p)
      ∂μ ≤ ENNReal.ofReal
        (6 * p * (6 * R / Real.sqrt (r : ℝ)) ^ p * Real.Gamma p) := by
  dsimp only
  have hnReal : 0 < (n : ℝ) := by exact_mod_cast hn
  have hrReal : 0 < (r : ℝ) := by exact_mod_cast hr
  have hRpos : 0 < R := lt_of_lt_of_le (by norm_num) hR
  have hrank : 16 ≤ (r : ℝ) := by
    have hRlower : 4 ≤ R ^ 2 := by nlinarith [sq_nonneg (R - 2)]
    nlinarith
  let a : ℝ := (r : ℝ) / (4 * R ^ 2)
  let rate : ℝ := Real.sqrt a / 3
  let tau : ℝ := 6 * rate
  let traceLevel : ℝ := 1 / Real.sqrt (r : ℝ)
  let mass : ℝ := Real.sqrt (2 * (n : ℝ) ^ 2 / (r : ℝ) ^ 2) / (n : ℝ)
  let tailConstant : ℝ := Real.exp (rate * traceLevel) +
    2 * Real.exp (rate ^ 2 / (4 * a)) + 2 * Real.exp (tau ^ 2 / 9 *
      (Real.sqrt (2 * (n : ℝ) ^ 2 / (r : ℝ) ^ 2) / (n : ℝ)))
  have hAsqrt : Real.sqrt a = Real.sqrt (r : ℝ) / (2 * R) := by
    dsimp [a]
    rw [Real.sqrt_div hrReal.le,
      show 4 * R ^ 2 = (2 * R) ^ 2 by ring,
      Real.sqrt_sq_eq_abs, abs_of_pos (by positivity : 0 < 2 * R)]
  have hrateEq : rate = Real.sqrt (r : ℝ) / (6 * R) := by
    dsimp [rate]
    rw [hAsqrt]
    ring
  have hmassEq :
      Real.sqrt (2 * (n : ℝ) ^ 2 / (r : ℝ) ^ 2) / (n : ℝ) =
        Real.sqrt 2 / (r : ℝ) := by
    have hfactor :
        2 * (n : ℝ) ^ 2 / (r : ℝ) ^ 2 =
          2 * ((n : ℝ) / (r : ℝ)) ^ 2 := by ring
    rw [hfactor, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2),
      Real.sqrt_sq_eq_abs, abs_of_pos (div_pos hnReal hrReal)]
    field_simp [hnReal.ne', hrReal.ne']
  have hmassSqrtEq :
      Real.sqrt (Real.sqrt 2 / (r : ℝ)) =
        Real.sqrt (Real.sqrt 2) / Real.sqrt (r : ℝ) := by
    rw [Real.sqrt_div (Real.sqrt_nonneg 2)]
  have hrootBound : Real.sqrt (Real.sqrt 2) ≤ 2 := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨by norm_num, ?_⟩
    exact (Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩)
  have hrateTrace : rate * traceLevel = 1 / (6 * R) := by
    dsimp [traceLevel]
    rw [hrateEq]
    field_simp [hrReal.ne', hRpos.ne']
  have hrateQuadratic : rate ^ 2 / (4 * a) = 1 / 36 := by
    dsimp [rate]
    rw [div_pow, Real.sq_sqrt (show 0 ≤ a by dsimp [a]; positivity)]
    dsimp [a]
    field_simp [hRpos.ne', hrReal.ne']
    <;> ring
  have hquadOffset :
      tau ^ 2 / 9 * (Real.sqrt (2 * (n : ℝ) ^ 2 / (r : ℝ) ^ 2) / (n : ℝ)) =
        Real.sqrt 2 / (9 * R ^ 2) := by
    have hrateSq : rate ^ 2 = (r : ℝ) / (36 * R ^ 2) := by
      rw [hrateEq, div_pow, Real.sq_sqrt hrReal.le]
      ring
    have htauSq : tau ^ 2 = (r : ℝ) / R ^ 2 := by
      calc
        tau ^ 2 = 36 * rate ^ 2 := by dsimp [tau]; ring
        _ = 36 * ((r : ℝ) / (36 * R ^ 2)) := by rw [hrateSq]
        _ = (r : ℝ) / R ^ 2 := by
          field_simp [hRpos.ne']
    rw [htauSq, hmassEq]
    field_simp [hRpos.ne', hrReal.ne']
    <;> ring
  have harg1 : 0 ≤ rate * traceLevel := by
    rw [hrateTrace]
    positivity
  have harg1Upper : rate * traceLevel ≤ 1 / 6 := by
    rw [hrateTrace]
    apply (div_le_iff₀ (by positivity : 0 < 6 * R)).2
    norm_num
    nlinarith [hR]
  have harg2 : 0 ≤ rate ^ 2 / (4 * a) := by positivity
  have harg2Upper : rate ^ 2 / (4 * a) ≤ 1 / 6 := by
    rw [hrateQuadratic]
    norm_num
  have hsqrtTwo : Real.sqrt 2 ≤ 2 := by
    apply Real.sqrt_le_iff.mpr
    exact ⟨by norm_num, by norm_num⟩
  have harg3 : 0 ≤ Real.sqrt 2 / (9 * R ^ 2) := by positivity
  have harg3Upper : Real.sqrt 2 / (9 * R ^ 2) ≤ 1 / 6 := by
    have hden : 36 ≤ 9 * R ^ 2 := by nlinarith [hR, sq_nonneg R]
    apply (div_le_iff₀ (by positivity : 0 < 9 * R ^ 2)).2
    nlinarith [hsqrtTwo, hden]
  have hexpLeSixFifths {x : ℝ} (hx : 0 ≤ x) (hxUpper : x ≤ 1 / 6) :
      Real.exp x ≤ 6 / 5 := by
    have hxlt : x < 1 := by linarith
    calc
      Real.exp x ≤ 1 / (1 - x) :=
        Real.exp_bound_div_one_sub_of_interval hx hxlt
      _ ≤ 1 / (1 - (1 / 6 : ℝ)) := by
        apply one_div_le_one_div_of_le (by norm_num)
        linarith
      _ = 6 / 5 := by norm_num
  have hconst : tailConstant ≤ 6 := by
    dsimp [tailConstant]
    rw [hrateTrace, hrateQuadratic, hquadOffset]
    have hExp1 : Real.exp (1 / (6 * R)) ≤ 6 / 5 :=
      by simpa only [hrateTrace] using hexpLeSixFifths harg1 harg1Upper
    have hExp2 : Real.exp (1 / 36) ≤ 6 / 5 :=
      by simpa only [hrateQuadratic] using hexpLeSixFifths harg2 harg2Upper
    have hExp3 : Real.exp (Real.sqrt 2 / (9 * R ^ 2)) ≤ 6 / 5 :=
      by simpa only [hquadOffset] using hexpLeSixFifths harg3 harg3Upper
    linarith
  have hsum : ∑ j : Fin r, (if j = i then (1 : ℝ) else 0) ^ 2 = 1 := by
    classical
    simp
  have hprojectionSum :
      ∑ j : Fin r, exactKickCoordinateProjectionVector i j ^ 2 = 1 := by
    exact sum_sq_exactKickCoordinateProjectionVector i
  have htrace : Real.sqrt
      (2 * (∑ j : Fin r, (if j = i then (1 : ℝ) else 0) ^ 2) /
        (3 * (r : ℝ))) ≤ traceLevel := by
    classical
    dsimp [traceLevel]
    rw [hsum]
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity, ?_⟩
    rw [div_pow, one_pow, Real.sq_sqrt hrReal.le]
    field_simp [hrReal.ne']
    norm_num
  have hschedule : tau * Real.sqrt mass / 3 ≤ 1 / 2 := by
    dsimp [mass, tau]
    rw [hmassEq, hmassSqrtEq, hrateEq]
    have hrootR : Real.sqrt (Real.sqrt 2) ≤ R := hrootBound.trans (by linarith)
    have hratio : Real.sqrt (Real.sqrt 2) / (3 * R) ≤ 1 / 3 := by
      apply (div_le_iff₀ (by positivity : 0 < 3 * R)).2
      nlinarith [hrootR]
    calc
      (6 * (Real.sqrt (r : ℝ) / (6 * R)) *
          (Real.sqrt (Real.sqrt 2) / Real.sqrt (r : ℝ))) / 3 ≤ 1 / 3 := by
        have hEq :
            (6 * (Real.sqrt (r : ℝ) / (6 * R)) *
              (Real.sqrt (Real.sqrt 2) / Real.sqrt (r : ℝ))) / 3 =
                Real.sqrt (Real.sqrt 2) / (3 * R) := by
          field_simp [hrReal.ne', hRpos.ne']
        rw [hEq]
        exact hratio
      _ ≤ 1 / 2 := by norm_num
  have hmoment :=
    lintegral_initialHiddenKickScore_coordinate_abs_rpow_le_of_rowCovariance_rowFourth
      hn hr e target v i htarget hv hunit (R := R) (traceLevel := traceLevel)
      (tau := tau) (rate := rate) (p := p) hRpos hresidual hcov hfourth htrace
      (by positivity)
      (by
        classical
        simpa [mass, sum_sq_exactKickCoordinateProjectionVector] using hschedule)
      (by positivity)
      (by dsimp [tau]; norm_num) hp
  have hrateInv : 1 / rate = 6 * R / Real.sqrt (r : ℝ) := by
    rw [hrateEq]
    field_simp [hrReal.ne', hRpos.ne']
  have hmoment' :
      ∫⁻ z, ENNReal.ofReal
          (|initialHiddenKickScore e target
            (initializationOutputAmplitudeVector n r z) v i| ^ p)
        ∂(initializationProbabilitySpace n r) ≤
        ENNReal.ofReal (tailConstant * p * (1 / rate) ^ p * Real.Gamma p) := by
    simpa [tailConstant, a, mass, sum_sq_exactKickCoordinateProjectionVector, hmassEq]
      using hmoment
  calc
    _ ≤ ENNReal.ofReal
        (tailConstant * p * (1 / rate) ^ p * Real.Gamma p) := hmoment'
    _ ≤ ENNReal.ofReal (6 * p * (1 / rate) ^ p * Real.Gamma p) := by
      apply ENNReal.ofReal_le_ofReal
      have hfactor : 0 ≤ p * (1 / rate) ^ p * Real.Gamma p := by positivity
      calc
        tailConstant * p * (1 / rate) ^ p * Real.Gamma p =
            tailConstant * (p * (1 / rate) ^ p * Real.Gamma p) := by ring
        _ ≤ 6 * (p * (1 / rate) ^ p * Real.Gamma p) :=
          mul_le_mul_of_nonneg_right hconst hfactor
        _ = 6 * p * (1 / rate) ^ p * Real.Gamma p := by ring
    _ = ENNReal.ofReal (6 * p *
        (6 * R / Real.sqrt (r : ℝ)) ^ p * Real.Gamma p) := by
      rw [hrateInv]

end

end MMNNTrain
