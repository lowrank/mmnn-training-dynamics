import MMNNTrain.Dynamics.Schedules.LogarithmicHiddenRank
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# First-update correction scale

The entry-package ledger has a bias term of size `sqrt r * Lambda / n` and an
amplitude-renewal term of size `3 * sqrt r * Lambda * n⁻²ᐟ⁵`, both multiplied
by the initialized residual norm.  This file records the exponent absorption
for those exact two scales at the manuscript logarithmic-rank/polylog schedule.

It is only a scalar schedule lemma: a caller must still supply the applicable
residual envelope and the analytic/event estimates that produce the two
correction bounds.
-/

namespace MMNNTrain

open Filter Topology

noncomputable section

private theorem eventually_logarithmicHiddenRank_le_two_log_pow_of_nonneg
    {R : ℝ} (hR : 0 ≤ R) :
    ∀ᶠ n : ℕ in atTop,
      (logarithmicHiddenRank R n : ℝ) ≤ 2 * (Real.log (n : ℝ)) ^ R := by
  have hlog : Tendsto (fun n : ℕ ↦ Real.log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [hlog.eventually (eventually_ge_atTop 1)] with n hn
  have hpow : 1 ≤ (Real.log (n : ℝ)) ^ R := Real.one_le_rpow hn hR
  have hceil : (logarithmicHiddenRank R n : ℝ) <
      (Real.log (n : ℝ)) ^ R + 1 := by
    unfold logarithmicHiddenRank
    exact Nat.ceil_lt_add_one (Real.rpow_nonneg (by linarith) _)
  linarith

/-- For every fixed polynomial-log envelope on the initialized residual, the
two first-update correction scales in TeX Step 2 sum to at most `n⁻¹ᐟ³`
eventually.  The explicit schedule is `r = ceil((log n)^R)`,
`Lambda = (log n)^lambda`, and `delta_ren = n⁻²ᐟ⁵`.

In an application, `C * (log n)^d` is the residual-norm envelope, while the
bias and amplitude correction estimates must separately provide the two
displayed scalar factors. -/
theorem eventually_firstUpdateCorrection_sum_le_n_inv_third_of_logarithmicSchedule
    {R lambda d C : ℝ} (hR : 0 ≤ R) (hlambda : 0 ≤ lambda)
    (hd : 0 ≤ d) (hC : 0 ≤ C) :
    ∀ᶠ n : ℕ in atTop,
      C * (Real.log (n : ℝ)) ^ d *
          (Real.sqrt (logarithmicHiddenRank R n : ℝ) *
              (Real.log (n : ℝ)) ^ lambda / (n : ℝ) +
            3 * Real.sqrt (logarithmicHiddenRank R n : ℝ) *
              (Real.log (n : ℝ)) ^ lambda /
                (n : ℝ) ^ ((2 : ℝ) / 5)) ≤
        (n : ℝ) ^ (-(1 : ℝ) / 3) := by
  let p : ℝ := R + lambda + d
  have hp : 0 ≤ p := by dsimp [p]; linarith
  have hlog : Tendsto (fun n : ℕ ↦ Real.log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hpoly :=
    ((isLittleO_log_rpow_rpow_atTop p
      (by norm_num : (0 : ℝ) < 1 / 15)).comp_tendsto
      tendsto_natCast_atTop_atTop).const_mul_left (8 * C)
  have hpoly' : ∀ᶠ n : ℕ in atTop,
      8 * C * (Real.log (n : ℝ)) ^ p ≤ (n : ℝ) ^ ((1 : ℝ) / 15) := by
    filter_upwards [hpoly.eventuallyLE,
      hlog.eventually (eventually_ge_atTop 1)] with n hn hlogone
    have hleft : 0 ≤ 8 * C * (Real.log (n : ℝ)) ^ p :=
      mul_nonneg (by positivity) (Real.rpow_nonneg (by linarith) _)
    have hright : 0 ≤ (n : ℝ) ^ ((1 : ℝ) / 15) := by positivity
    simpa only [Real.norm_eq_abs, abs_of_nonneg hleft,
      abs_of_nonneg hright, Function.comp_apply] using hn
  have hrank := eventually_logarithmicHiddenRank_le_two_log_pow_of_nonneg hR
  filter_upwards [hpoly', hrank,
    hlog.eventually (eventually_ge_atTop 1), eventually_ge_atTop (1 : ℕ)] with
      n hpolyN hrankN hlogone hn
  let ell : ℝ := Real.log (n : ℝ)
  let r : ℕ := logarithmicHiddenRank R n
  let A : ℝ := Real.sqrt (r : ℝ) * ell ^ lambda
  let N : ℝ := (n : ℝ) ^ ((2 : ℝ) / 5)
  have hnreal : 1 ≤ (n : ℝ) := by exact_mod_cast hn
  have hnpos : 0 < (n : ℝ) := by linarith
  have hellone : 1 ≤ ell := by dsimp [ell]; exact hlogone
  have hellpos : 0 < ell := lt_of_lt_of_le zero_lt_one hellone
  have hrankOne : (1 : ℝ) ≤ (r : ℝ) := by
    dsimp only [r, logarithmicHiddenRank]
    have hpower : 1 ≤ ell ^ R := Real.one_le_rpow hellone hR
    exact_mod_cast (show 1 ≤ Nat.ceil (ell ^ R) by
      exact_mod_cast (Nat.le_ceil (ell ^ R)).trans' hpower)
  have hrankUpper : (r : ℝ) ≤ 2 * ell ^ R := by
    simpa only [r, ell] using hrankN
  have hsqrtRank : Real.sqrt (r : ℝ) ≤ (r : ℝ) := by
    apply Real.sqrt_le_iff.mpr
    constructor
    · exact Nat.cast_nonneg _
    · nlinarith [mul_nonneg (sub_nonneg.mpr hrankOne) (Nat.cast_nonneg r)]
  have hlogLambda : 0 ≤ ell ^ lambda := Real.rpow_nonneg (by linarith) _
  have hA : 0 ≤ A := mul_nonneg (Real.sqrt_nonneg _) hlogLambda
  have hAupper : A ≤ 2 * ell ^ (R + lambda) := by
    dsimp only [A]
    calc
      Real.sqrt (r : ℝ) * ell ^ lambda ≤ (2 * ell ^ R) * ell ^ lambda :=
        mul_le_mul_of_nonneg_right (hsqrtRank.trans hrankUpper) hlogLambda
      _ = 2 * ell ^ (R + lambda) := by
        rw [Real.rpow_add hellpos]
        ring
  have hNpos : 0 < N := by dsimp [N]; positivity
  have hNnonneg : 0 ≤ N := le_of_lt hNpos
  have hNle : N ≤ (n : ℝ) := by
    dsimp only [N]
    exact Real.rpow_le_self_of_one_le hnreal (by norm_num)
  have hinv : 1 / (n : ℝ) ≤ 1 / N :=
    one_div_le_one_div_of_le hNpos hNle
  have hfirst : A / (n : ℝ) ≤ A / N := by
    rw [div_eq_mul_inv, div_eq_mul_inv]
    have hinv' : (n : ℝ)⁻¹ ≤ N⁻¹ := by
      simpa only [one_div] using hinv
    exact mul_le_mul_of_nonneg_left hinv' hA
  have hterms : A / (n : ℝ) + 3 * A / N ≤ 4 * A / N := by
    calc
      A / (n : ℝ) + 3 * A / N ≤ A / N + 3 * A / N :=
        add_le_add hfirst (le_refl _)
      _ = 4 * A / N := by ring
  have hpref : 0 ≤ C * ell ^ d :=
    mul_nonneg hC (Real.rpow_nonneg (by linarith) _)
  have hfourA : 4 * A ≤ 8 * ell ^ (R + lambda) := by
    nlinarith [hAupper]
  have hscale : C * ell ^ d * (A / (n : ℝ) + 3 * A / N) ≤
      8 * C * ell ^ p / N := by
    calc
      C * ell ^ d * (A / (n : ℝ) + 3 * A / N) ≤
          C * ell ^ d * (4 * A / N) :=
        mul_le_mul_of_nonneg_left hterms hpref
      _ ≤ C * ell ^ d * (8 * ell ^ (R + lambda) / N) := by
        apply mul_le_mul_of_nonneg_left _ hpref
        exact div_le_div_of_nonneg_right hfourA hNnonneg
      _ = 8 * C * ell ^ p / N := by
        have hpower : ell ^ (R + lambda) * ell ^ d = ell ^ p := by
          rw [← Real.rpow_add hellpos]
        calc
          C * ell ^ d * (8 * ell ^ (R + lambda) / N) =
              8 * C * (ell ^ (R + lambda) * ell ^ d) / N := by ring
          _ = 8 * C * ell ^ p / N := by rw [hpower]
  have hpowerRelation : (n : ℝ) ^ (-(1 : ℝ) / 3) * N =
      (n : ℝ) ^ ((1 : ℝ) / 15) := by
    dsimp only [N]
    rw [← Real.rpow_add hnpos]
    congr 1
    norm_num
  have hfinal : 8 * C * ell ^ p / N ≤ (n : ℝ) ^ (-(1 : ℝ) / 3) := by
    apply (div_le_iff₀ hNpos).2
    calc
      8 * C * ell ^ p ≤ (n : ℝ) ^ ((1 : ℝ) / 15) := by
        simpa only [ell, p] using hpolyN
      _ = (n : ℝ) ^ (-(1 : ℝ) / 3) * N := hpowerRelation.symm
  change C * ell ^ d *
      (Real.sqrt (r : ℝ) * ell ^ lambda / (n : ℝ) +
        3 * Real.sqrt (r : ℝ) * ell ^ lambda / N) ≤
      (n : ℝ) ^ (-(1 : ℝ) / 3)
  calc
    C * ell ^ d * (Real.sqrt (r : ℝ) * ell ^ lambda / (n : ℝ) +
        3 * Real.sqrt (r : ℝ) * ell ^ lambda / N) =
      C * ell ^ d * (A / (n : ℝ) + 3 * A / N) := by
        dsimp only [A]
        ring
    _ ≤ (n : ℝ) ^ (-(1 : ℝ) / 3) := hscale.trans hfinal

end

end MMNNTrain
