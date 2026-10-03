import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Analysis.Convex.Mul
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Function.L2Space

/-!
# Hilbert-space Bernstein concentration

Role: reusable probability/concentration scaffold.
Manuscript support: `MMNN_GD.tex`, `lem: Bern` (not the entire paper lemma).
This module is independent of the MMNN architecture and initialization.

This file isolates the Chernoff step in the manuscript's Hilbert-space
Bernstein argument.  It proves the dimension-free tail conversion from a
cosh-norm moment-generating bound.  The remaining core of `lem: Bern` is the
Hilbert-valued Taylor/independence argument deriving that bound from the
all-orders moment hypotheses.
-/

namespace MMNNTrain

open MeasureTheory
open scoped Topology

noncomputable section

private lemma hasSum_cosh_sqrt_series {q t : ℝ} (hq : 0 ≤ q) :
    HasSum (fun k : ℕ ↦ (t ^ 2) ^ k * q ^ k / (Nat.factorial (2 * k) : ℝ))
      (Real.cosh (t * Real.sqrt q)) := by
  simpa only [pow_mul, mul_pow, Real.sq_sqrt hq] using
    (Real.hasSum_cosh (t * Real.sqrt q))

/-- Convexity of the radial hyperbolic cosine as a function of squared radius.

The proof expands `cosh (sqrt q)` into its nonnegative power series. Each power
of `q` is convex on the nonnegative half-line, so the limit is convex too. This
scalar lemma is the radial calculus input for the Hilbert-space Taylor bound. -/
theorem cosh_sqrt_convex_bound {t q₀ q₁ a b : ℝ}
    (hq₀ : 0 ≤ q₀) (hq₁ : 0 ≤ q₁)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    Real.cosh (t * Real.sqrt (a * q₀ + b * q₁)) ≤
      a * Real.cosh (t * Real.sqrt q₀) + b * Real.cosh (t * Real.sqrt q₁) := by
  have hq : 0 ≤ a * q₀ + b * q₁ := by positivity
  have hseries q (hq : 0 ≤ q) := hasSum_cosh_sqrt_series (t := t) hq
  have hs₀ := (hseries q₀ hq₀).summable
  have hs₁ := (hseries q₁ hq₁).summable
  have hs := (hseries (a * q₀ + b * q₁) hq).summable
  have hterm (k : ℕ) :
      (t ^ 2) ^ k * (a * q₀ + b * q₁) ^ k / (Nat.factorial (2 * k) : ℝ) ≤
        a * ((t ^ 2) ^ k * q₀ ^ k / (Nat.factorial (2 * k) : ℝ)) +
          b * ((t ^ 2) ^ k * q₁ ^ k / (Nat.factorial (2 * k) : ℝ)) := by
    have hp := (convexOn_pow k).2 (show q₀ ∈ Set.Ici (0 : ℝ) from hq₀)
      (show q₁ ∈ Set.Ici (0 : ℝ) from hq₁) ha hb hab
    have hc : 0 ≤ (t ^ 2) ^ k / (Nat.factorial (2 * k) : ℝ) := by positivity
    have hp' : (a * q₀ + b * q₁) ^ k ≤ a * q₀ ^ k + b * q₁ ^ k := by
      simpa [smul_eq_mul] using hp
    have := mul_le_mul_of_nonneg_left hp' hc
    calc
      (t ^ 2) ^ k * (a * q₀ + b * q₁) ^ k /
          (Nat.factorial (2 * k) : ℝ) =
        ((t ^ 2) ^ k / (Nat.factorial (2 * k) : ℝ)) *
          (a * q₀ + b * q₁) ^ k := by ring
      _ ≤ ((t ^ 2) ^ k / (Nat.factorial (2 * k) : ℝ)) *
          (a * q₀ ^ k + b * q₁ ^ k) := this
      _ = a * ((t ^ 2) ^ k * q₀ ^ k / (Nat.factorial (2 * k) : ℝ)) +
          b * ((t ^ 2) ^ k * q₁ ^ k / (Nat.factorial (2 * k) : ℝ)) := by ring
  have hsum := hs.tsum_le_tsum hterm ((hs₀.mul_left a).add (hs₁.mul_left b))
  calc
    Real.cosh (t * Real.sqrt (a * q₀ + b * q₁)) =
        ∑' k, (t ^ 2) ^ k * (a * q₀ + b * q₁) ^ k /
          (Nat.factorial (2 * k) : ℝ) := (hseries _ hq).tsum_eq.symm
    _ ≤ ∑' k, (
        a * ((t ^ 2) ^ k * q₀ ^ k / (Nat.factorial (2 * k) : ℝ)) +
          b * ((t ^ 2) ^ k * q₁ ^ k / (Nat.factorial (2 * k) : ℝ))) := hsum
    _ = a * Real.cosh (t * Real.sqrt q₀) + b * Real.cosh (t * Real.sqrt q₁) := by
      rw [(hs₀.mul_left a).tsum_add (hs₁.mul_left b)]
      rw [hs₀.tsum_mul_left a, hs₁.tsum_mul_left b,
        ← (hseries q₀ hq₀).tsum_eq, ← (hseries q₁ hq₁).tsum_eq]

/-- A single all-orders moment hypothesis controls its corresponding term in
the geometric cumulant series. This is the algebraic step used after the
radial Taylor estimate; it does not assume a cosh-MGF bound. -/
theorem hilbertBernstein_momentTerm_le_geometric
    {p : ℕ} {t sigmaSquared L moment : ℝ}
    (hp : 2 ≤ p) (ht : 0 ≤ t)
    (hmoment : moment ≤ (p.factorial : ℝ) * sigmaSquared * L ^ (p - 2) / 2) :
    t ^ p * moment / (p.factorial : ℝ) ≤
      sigmaSquared * t ^ 2 / 2 * (t * L) ^ (p - 2) := by
  have hfac : 0 < (p.factorial : ℝ) := by positivity
  have hpEq : p = (p - 2) + 2 := by omega
  have hpSub : p - 2 + 2 - 2 = p - 2 := by omega
  have htp : t ^ p = t ^ (p - 2) * t ^ 2 := by rw [hpEq, pow_add, hpSub]
  apply (div_le_iff₀ hfac).2
  calc
    t ^ p * moment ≤ t ^ p *
        ((p.factorial : ℝ) * sigmaSquared * L ^ (p - 2) / 2) :=
      mul_le_mul_of_nonneg_left hmoment (pow_nonneg ht _)
    _ = (sigmaSquared * t ^ 2 / 2 * (t * L) ^ (p - 2)) *
        (p.factorial : ℝ) := by
      rw [htp, mul_pow]
      ring

/-- A finite truncation of the all-orders moment hypothesis is bounded by the
geometric cumulant series used in the Hilbert-space Bernstein argument.

This is only the scalar summation step: it does not assert that the norm-cosh
MGF of a sum is bounded by this quantity. -/
theorem hilbertBernstein_momentSeries_le_geometric
    {N : ℕ} {t sigmaSquared L : ℝ} {moment : ℕ → ℝ}
    (hsigma : 0 ≤ sigmaSquared) (hL : 0 ≤ L) (ht : 0 ≤ t)
    (htL : t * L < 1)
    (hmoment : ∀ p, 2 ≤ p →
      moment p ≤ (p.factorial : ℝ) * sigmaSquared * L ^ (p - 2) / 2) :
    ∑ k ∈ Finset.range N,
        t ^ (k + 2) * moment (k + 2) / ((k + 2).factorial : ℝ) ≤
      sigmaSquared * t ^ 2 / (2 * (1 - t * L)) := by
  let q : ℝ := t * L
  have hq0 : 0 ≤ q := mul_nonneg ht hL
  have hq1 : q < 1 := by simpa [q] using htL
  have hden : 0 < 1 - q := sub_pos.mpr hq1
  have hgeom :
      (∑ k ∈ Finset.range N, q ^ k) = (1 - q ^ N) / (1 - q) :=
    eq_div_of_mul_eq hden.ne' (geom_sum_mul_of_le_one hq1.le N)
  have hgeomBound :
      (∑ k ∈ Finset.range N, q ^ k) ≤ 1 / (1 - q) := by
    rw [hgeom]
    apply (div_le_div_iff₀ hden hden).2
    nlinarith [pow_nonneg hq0 N]
  have hterm (k : ℕ) :
      t ^ (k + 2) * moment (k + 2) / ((k + 2).factorial : ℝ) ≤
        sigmaSquared * t ^ 2 / 2 * q ^ k := by
    have hk : 2 ≤ k + 2 := by omega
    have h := hilbertBernstein_momentTerm_le_geometric
      (p := k + 2) (t := t) (sigmaSquared := sigmaSquared) (L := L)
      (moment := moment (k + 2)) hk ht (hmoment (k + 2) hk)
    simpa [q] using h
  have hsum :
      (∑ k ∈ Finset.range N,
          t ^ (k + 2) * moment (k + 2) / ((k + 2).factorial : ℝ)) ≤
        sigmaSquared * t ^ 2 / 2 * (∑ k ∈ Finset.range N, q ^ k) := by
    calc
      _ ≤ ∑ k ∈ Finset.range N, sigmaSquared * t ^ 2 / 2 * q ^ k :=
        Finset.sum_le_sum fun k hk => hterm k
      _ = sigmaSquared * t ^ 2 / 2 * (∑ k ∈ Finset.range N, q ^ k) := by
        rw [Finset.mul_sum]
  calc
    _ ≤ sigmaSquared * t ^ 2 / 2 * (1 / (1 - q)) :=
      hsum.trans (mul_le_mul_of_nonneg_left hgeomBound (by positivity))
    _ = sigmaSquared * t ^ 2 / (2 * (1 - t * L)) := by
      dsimp [q]
      field_simp [ne_of_lt htL]

/-- The all-orders moment hypothesis bounds the full nonnegative power series
used in the Hilbert cosh-MGF estimate. -/
theorem hilbertBernstein_infiniteMomentSeries_le_geometric
    {t sigmaSquared L : ℝ} {moment : ℕ → ℝ}
    (hsigma : 0 ≤ sigmaSquared) (hL : 0 ≤ L) (ht : 0 ≤ t)
    (htL : t * L < 1)
    (hmoment_nonneg : ∀ p, 2 ≤ p → 0 ≤ moment p)
    (hmoment : ∀ p, 2 ≤ p →
      moment p ≤ (p.factorial : ℝ) * sigmaSquared * L ^ (p - 2) / 2) :
    ∑' k : ℕ, t ^ (k + 2) * moment (k + 2) / ((k + 2).factorial : ℝ) ≤
      sigmaSquared * t ^ 2 / (2 * (1 - t * L)) := by
  let q : ℝ := t * L
  let A : ℝ := sigmaSquared * t ^ 2 / 2
  have hq0 : 0 ≤ q := mul_nonneg ht hL
  have hq1 : q < 1 := by simpa [q] using htL
  have hA : 0 ≤ A := by positivity
  have hgeom : Summable fun k : ℕ ↦ A * q ^ k :=
    (summable_geometric_of_lt_one hq0 hq1).mul_left A
  have hterm (k : ℕ) :
      t ^ (k + 2) * moment (k + 2) / ((k + 2).factorial : ℝ) ≤ A * q ^ k := by
    have hk : 2 ≤ k + 2 := by omega
    have h := hilbertBernstein_momentTerm_le_geometric
      (p := k + 2) (t := t) (sigmaSquared := sigmaSquared) (L := L)
      (moment := moment (k + 2)) hk ht (hmoment (k + 2) hk)
    simpa [A, q] using h
  have hseries : Summable fun k : ℕ ↦
      t ^ (k + 2) * moment (k + 2) / ((k + 2).factorial : ℝ) :=
    Summable.of_nonneg_of_le
      (fun k ↦ div_nonneg
        (mul_nonneg (pow_nonneg ht _) (hmoment_nonneg (k + 2) (by omega))) (by positivity))
      hterm hgeom
  calc
    ∑' k : ℕ, t ^ (k + 2) * moment (k + 2) / ((k + 2).factorial : ℝ) ≤
        ∑' k : ℕ, A * q ^ k := hseries.tsum_le_tsum hterm hgeom
    _ = A * (1 - q)⁻¹ := by
      rw [tsum_mul_left, tsum_geometric_of_lt_one hq0 hq1]
    _ = sigmaSquared * t ^ 2 / (2 * (1 - t * L)) := by
      dsimp [A, q]
      field_simp [ne_of_lt htL]

private theorem sinh_le_mul_cosh_of_nonneg {z : ℝ} (hz : 0 ≤ z) :
    Real.sinh z ≤ z * Real.cosh z := by
  let f := fun x : ℝ ↦ x * Real.cosh x - Real.sinh x
  have hcont : ContinuousOn f (Set.Ici 0) := by fun_prop
  have hdiff : DifferentiableOn ℝ f (interior (Set.Ici 0)) := by fun_prop
  have hderiv : ∀ x ∈ interior (Set.Ici 0), 0 ≤ deriv f x := by
    intro x hx
    rw [interior_Ici, Set.mem_Ioi] at hx
    have hformula : deriv f x = x * Real.sinh x := by
      dsimp [f]
      rw [deriv_fun_sub (by fun_prop) (by fun_prop)]
      rw [deriv_fun_mul (by fun_prop) (by fun_prop)]
      simp only [deriv_id'', Real.deriv_cosh, Real.deriv_sinh]
      ring
    rw [hformula]
    exact mul_nonneg hx.le (Real.sinh_nonneg_iff.mpr hx.le)
  have hmono := monotoneOn_of_deriv_nonneg (convex_Ici 0) hcont hdiff hderiv
  have h := hmono (show (0 : ℝ) ∈ Set.Ici 0 by simp) (show z ∈ Set.Ici 0 by simpa)
    hz
  dsimp [f] at h
  simpa using h

/-- The radial Hessian of `x ↦ cosh (t ‖x‖)` is bounded by `t² cosh (t‖x‖)`.

This is the scalar quadratic-form estimate for a nonzero radial point. The
remaining analytic issue for the manuscript proof is extending the radial
derivative formulas through the origin and applying Taylor's theorem along a
segment. -/
theorem radialCoshHessian_quadratic_bound
    {t r w d : ℝ} (ht : 0 ≤ t) (hr : 0 < r)
    (hd : d ^ 2 ≤ 4 * r ^ 2 * w) :
    (t * Real.sinh (t * r) / r) * w +
        (t ^ 2 * Real.cosh (t * r) - t * Real.sinh (t * r) / r) *
          (d ^ 2 / (4 * r ^ 2)) ≤ t ^ 2 * Real.cosh (t * r) * w := by
  let z := t * r
  have hz : 0 ≤ z := mul_nonneg ht hr.le
  have hsinh := sinh_le_mul_cosh_of_nonneg hz
  have hdiv : t * Real.sinh z / r ≤ t ^ 2 * Real.cosh z := by
    apply (div_le_iff₀ hr).2
    calc
      t * Real.sinh z ≤ t * (z * Real.cosh z) := mul_le_mul_of_nonneg_left hsinh ht
      _ = t ^ 2 * Real.cosh z * r := by dsimp [z]; ring
  have hA : 0 ≤ t * Real.sinh z / r := by
    apply div_nonneg
    · exact mul_nonneg ht (Real.sinh_nonneg_iff.mpr hz)
    · exact hr.le
  have hB : 0 ≤ t ^ 2 * Real.cosh z - t * Real.sinh z / r := sub_nonneg.mpr hdiv
  have hquot : d ^ 2 / (4 * r ^ 2) ≤ w := by
    apply (div_le_iff₀ (by positivity : 0 < 4 * r ^ 2)).2
    nlinarith
  calc
    (t * Real.sinh (t * r) / r) * w +
        (t ^ 2 * Real.cosh (t * r) - t * Real.sinh (t * r) / r) *
          (d ^ 2 / (4 * r ^ 2)) =
      (t * Real.sinh z / r) * w +
        (t ^ 2 * Real.cosh z - t * Real.sinh z / r) * (d ^ 2 / (4 * r ^ 2)) := by
          simp only [z]
    _ ≤ (t * Real.sinh z / r) * w +
        (t ^ 2 * Real.cosh z - t * Real.sinh z / r) * w :=
      add_le_add le_rfl (mul_le_mul_of_nonneg_left hquot hB)
    _ = t ^ 2 * Real.cosh z * w := by ring
    _ = t ^ 2 * Real.cosh (t * r) * w := by rfl

private theorem hasDerivAt_normCosh_line
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (x y : E) (t s : ℝ) (hz : x + s • y ≠ 0) :
    HasDerivAt (fun u : ℝ ↦ Real.cosh (t * ‖x + u • y‖))
      (Real.sinh (t * ‖x + s • y‖) *
        (t * inner ℝ (x + s • y) y / ‖x + s • y‖)) s := by
  have hzpos : 0 < ‖x + s • y‖ := norm_pos_iff.mpr hz
  have hline : HasDerivAt (fun u : ℝ ↦ x + u • y) y s := by
    simpa using (hasDerivAt_id s).smul_const y |>.const_add x
  have hq := hline.norm_sq
  have hqne : ‖x + s • y‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hz)
  have hroot0 : Real.sqrt (‖x + s • y‖ ^ 2) = ‖x + s • y‖ := by
    rw [Real.sqrt_sq_eq_abs, abs_of_nonneg (norm_nonneg _)]
  have hroot := hq.sqrt hqne
  have hroot' : HasDerivAt (fun u : ℝ ↦ ‖x + u • y‖)
      (inner ℝ (x + s • y) y / ‖x + s • y‖) s := by
    have hfun : (fun u : ℝ ↦ ‖x + u • y‖) =
        (fun u ↦ Real.sqrt (‖x + u • y‖ ^ 2)) := by
      funext u
      rw [Real.sqrt_sq_eq_abs, abs_of_nonneg (norm_nonneg _)]
    have hderiv :
        (2 * inner ℝ (x + s • y) y) /
            (2 * Real.sqrt (‖x + s • y‖ ^ 2)) =
          inner ℝ (x + s • y) y / ‖x + s • y‖ := by
      rw [hroot0]
      field_simp [ne_of_gt hzpos]
    exact (hroot.congr_of_eventuallyEq (Filter.EventuallyEq.of_eq hfun)).congr_deriv hderiv
  have harg := hroot'.const_mul t
  convert harg.cosh using 1; ring

private theorem hasDerivAt_normCoshSlope_line
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (x y : E) (t s : ℝ) (hz : x + s • y ≠ 0) :
    HasDerivAt
      (fun u : ℝ ↦ Real.sinh (t * ‖x + u • y‖) *
        (t * inner ℝ (x + u • y) y / ‖x + u • y‖))
      ((Real.cosh (t * ‖x + s • y‖) *
          (t * inner ℝ (x + s • y) y / ‖x + s • y‖)) *
          (t * inner ℝ (x + s • y) y / ‖x + s • y‖) +
        Real.sinh (t * ‖x + s • y‖) *
          ((t * ‖y‖ ^ 2 * ‖x + s • y‖ -
              t * inner ℝ (x + s • y) y *
                (inner ℝ (x + s • y) y / ‖x + s • y‖)) /
            ‖x + s • y‖ ^ 2)) s := by
  have hzpos : 0 < ‖x + s • y‖ := norm_pos_iff.mpr hz
  have hline : HasDerivAt (fun u : ℝ ↦ x + u • y) y s := by
    simpa using (hasDerivAt_id s).smul_const y |>.const_add x
  have hnormSq := hline.norm_sq
  have hroot0 : Real.sqrt (‖x + s • y‖ ^ 2) = ‖x + s • y‖ := by
    rw [Real.sqrt_sq_eq_abs, abs_of_nonneg (norm_nonneg _)]
  have hnorm : HasDerivAt (fun u : ℝ ↦ ‖x + u • y‖)
      (inner ℝ (x + s • y) y / ‖x + s • y‖) s := by
    have hfun : (fun u : ℝ ↦ ‖x + u • y‖) =
        (fun u ↦ Real.sqrt (‖x + u • y‖ ^ 2)) := by
      funext u
      rw [Real.sqrt_sq_eq_abs, abs_of_nonneg (norm_nonneg _)]
    have hderiv :
        (2 * inner ℝ (x + s • y) y) /
            (2 * Real.sqrt (‖x + s • y‖ ^ 2)) =
          inner ℝ (x + s • y) y / ‖x + s • y‖ := by
      rw [hroot0]
      field_simp [ne_of_gt hzpos]
    have hsqrt := hnormSq.sqrt (pow_ne_zero 2 (norm_ne_zero_iff.mpr hz))
    exact (hsqrt.congr_of_eventuallyEq (Filter.EventuallyEq.of_eq hfun)).congr_deriv hderiv
  have harg := hnorm.const_mul t
  have hfirst := harg.sinh
  have hinner := hline.inner ℝ (hasDerivAt_const s y)
  have hinner' : HasDerivAt (fun u : ℝ ↦ inner ℝ (x + u • y) y) (‖y‖ ^ 2) s := by
    simpa only [inner_zero_right, zero_add, real_inner_self_eq_norm_sq] using hinner
  have hnum := hinner'.const_mul t
  have hratio := hnum.div hnorm (norm_ne_zero_iff.mpr hz)
  have hratio' : HasDerivAt
      (fun u : ℝ ↦ t * inner ℝ (x + u • y) y / ‖x + u • y‖)
      ((t * ‖y‖ ^ 2 * ‖x + s • y‖ -
          (t * inner ℝ (x + s • y) y) *
            (inner ℝ (x + s • y) y / ‖x + s • y‖)) / ‖x + s • y‖ ^ 2) s := by
    convert hratio using 1 <;> try rfl
  have hprod := hfirst.mul hratio'
  convert hprod using 1 <;> try rfl
  field_simp [ne_of_gt hzpos]

private theorem deriv2_normCosh_line_le_of_ne_zero
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (x y : E) (t s : ℝ) (ht : 0 ≤ t) (hz : x + s • y ≠ 0) :
    deriv (deriv (fun u : ℝ ↦ Real.cosh (t * ‖x + u • y‖))) s ≤
      t ^ 2 * Real.cosh (t * ‖x + s • y‖) * ‖y‖ ^ 2 := by
  let F : ℝ → ℝ := fun u ↦ Real.cosh (t * ‖x + u • y‖)
  let G : ℝ → ℝ := fun u ↦ Real.sinh (t * ‖x + u • y‖) *
    (t * inner ℝ (x + u • y) y / ‖x + u • y‖)
  let r := ‖x + s • y‖
  let c := inner ℝ (x + s • y) y
  have hr : 0 < r := by dsimp [r]; exact norm_pos_iff.mpr hz
  have hnormCont : ContinuousAt (fun u : ℝ ↦ ‖x + u • y‖) s := by fun_prop
  have hpos : ∀ᶠ u in 𝓝 s, 0 < ‖x + u • y‖ :=
    hnormCont.eventually (Ioi_mem_nhds hr)
  have hEq : deriv F =ᶠ[𝓝 s] G := by
    filter_upwards [hpos] with u hu
    exact (hasDerivAt_normCosh_line x y t u (norm_pos_iff.mp hu)).deriv
  have hG := hasDerivAt_normCoshSlope_line x y t s hz
  have hsecond : HasDerivAt (deriv F)
      ((Real.cosh (t * r) * (t * c / r)) * (t * c / r) +
        Real.sinh (t * r) * ((t * ‖y‖ ^ 2 * r - t * c * (c / r)) / r ^ 2)) s := by
    exact hG.congr_of_eventuallyEq hEq
  have hSecondFormula : deriv (deriv F) s =
      (t * Real.sinh (t * r) / r) * ‖y‖ ^ 2 +
        (t ^ 2 * Real.cosh (t * r) - t * Real.sinh (t * r) / r) * (c ^ 2 / r ^ 2) := by
    calc
      deriv (deriv F) s =
          (Real.cosh (t * r) * (t * c / r)) * (t * c / r) +
            Real.sinh (t * r) * ((t * ‖y‖ ^ 2 * r - t * c * (c / r)) / r ^ 2) :=
        hsecond.deriv
      _ = _ := by field_simp [ne_of_gt hr]; ring
  have hcBound : |c| ≤ r * ‖y‖ := by
    dsimp [c, r]
    exact abs_real_inner_le_norm _ _
  have hCS : (2 * c) ^ 2 ≤ 4 * r ^ 2 * ‖y‖ ^ 2 := by
    have hsq := (sq_le_sq₀ (abs_nonneg c) (mul_nonneg hr.le (norm_nonneg y))).mpr hcBound
    nlinarith [sq_abs c]
  have hradial := radialCoshHessian_quadratic_bound ht hr (d := 2 * c) (w := ‖y‖ ^ 2) hCS
  rw [hSecondFormula]
  convert hradial using 1 <;> field_simp [ne_of_gt hr] <;> ring

private theorem deriv2_normCosh_line_at_zero
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (x y : E) (t s : ℝ) (ht : 0 ≤ t) (hz : x + s • y = 0) :
    deriv (deriv (fun u : ℝ ↦ Real.cosh (t * ‖x + u • y‖))) s =
      t ^ 2 * ‖y‖ ^ 2 := by
  let k := t * ‖y‖
  let F : ℝ → ℝ := fun u ↦ Real.cosh (t * ‖x + u • y‖)
  let G : ℝ → ℝ := fun u ↦ Real.cosh (k * (u - s))
  have hx : x = -(s • y) := by
    calc
      x = (x + s • y) - s • y := by module
      _ = 0 - s • y := congrArg (fun z : E ↦ z - s • y) hz
      _ = -(s • y) := by simp
  have hline (u : ℝ) : x + u • y = (u - s) • y := by
    rw [hx, sub_smul]
    module
  have harg (u : ℝ) : t * ‖x + u • y‖ = |k * (u - s)| := by
    rw [hline, norm_smul, Real.norm_eq_abs]
    dsimp [k]
    rw [abs_mul, abs_mul, abs_of_nonneg ht, abs_of_nonneg (norm_nonneg y)]
    ring
  have hFG : F = G := by
    funext u
    dsimp [F, G]
    rw [harg, Real.cosh_abs]
  have hlin (u : ℝ) : HasDerivAt (fun v : ℝ ↦ k * (v - s)) k u := by
    simpa using ((hasDerivAt_id u).sub_const s).const_mul k
  have hderiv : deriv G = fun u : ℝ ↦ Real.sinh (k * (u - s)) * k := by
    funext u
    exact (hlin u).cosh.deriv
  have h2FG : deriv (deriv F) = deriv (deriv G) :=
    congrArg deriv (congrArg deriv hFG)
  rw [h2FG, hderiv]
  have hsecond := ((hlin s).sinh).mul_const k
  have hval := hsecond.deriv
  calc
    deriv (fun u : ℝ ↦ Real.sinh (k * (u - s)) * k) s =
        (Real.cosh (k * (s - s)) * k) * k := hval
    _ = k ^ 2 := by simp [Real.cosh_zero]; ring
    _ = t ^ 2 * ‖y‖ ^ 2 := by dsimp [k]; ring

private theorem deriv2_normCosh_line_le
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (x y : E) (t s : ℝ) (ht : 0 ≤ t) :
    deriv (deriv (fun u : ℝ ↦ Real.cosh (t * ‖x + u • y‖))) s ≤
      t ^ 2 * Real.cosh (t * ‖x + s • y‖) * ‖y‖ ^ 2 := by
  by_cases hz : x + s • y = 0
  · rw [deriv2_normCosh_line_at_zero x y t s ht hz]
    simp [hz]
  · exact deriv2_normCosh_line_le_of_ne_zero x y t s ht hz

private theorem hasDerivAt_normCosh_line_all
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (x y : E) (t s : ℝ) :
    HasDerivAt (fun u : ℝ ↦ Real.cosh (t * ‖x + u • y‖))
      (deriv (fun u : ℝ ↦ Real.cosh (t * ‖x + u • y‖)) s) s := by
  by_cases hz : x + s • y = 0
  · let k := t * ‖y‖
    let F : ℝ → ℝ := fun u ↦ Real.cosh (t * ‖x + u • y‖)
    let G : ℝ → ℝ := fun u ↦ Real.cosh (k * (u - s))
    have hx : x = -(s • y) := by
      calc
        x = (x + s • y) - s • y := by module
        _ = 0 - s • y := congrArg (fun z : E ↦ z - s • y) hz
        _ = -(s • y) := by simp
    have hline (u : ℝ) : x + u • y = (u - s) • y := by
      rw [hx, sub_smul]
      module
    have harg (u : ℝ) : Real.cosh (t * ‖x + u • y‖) =
        Real.cosh (k * (u - s)) := by
      rw [hline, norm_smul, Real.norm_eq_abs]
      dsimp [k]
      calc
        Real.cosh (t * (|u - s| * ‖y‖)) =
            Real.cosh |t * (|u - s| * ‖y‖)| := (Real.cosh_abs _).symm
        _ = Real.cosh |(t * ‖y‖) * (u - s)| := by
          congr 1
          calc
            |t * (|u - s| * ‖y‖)| = |t| * |u - s| * ‖y‖ := by
              rw [abs_mul, abs_mul, abs_abs, abs_of_nonneg (norm_nonneg y)]
              ring
            _ = |(t * ‖y‖) * (u - s)| := by
              rw [abs_mul, abs_mul, abs_of_nonneg (norm_nonneg y)]
              ring
        _ = Real.cosh ((t * ‖y‖) * (u - s)) := Real.cosh_abs _
    have hFG : F = G := by
      funext u
      dsimp [F, G]
      exact harg u
    have hlin (u : ℝ) : HasDerivAt (fun v : ℝ ↦ k * (v - s)) k u := by
      simpa using ((hasDerivAt_id u).sub_const s).const_mul k
    have hG : HasDerivAt G 0 s := by
      convert (hlin s).cosh using 1 <;> simp [G]
    have hF := hG.congr_of_eventuallyEq (Filter.EventuallyEq.of_eq hFG)
    exact hF.congr_deriv hF.deriv.symm
  · have hF := hasDerivAt_normCosh_line x y t s hz
    exact hF.congr_deriv hF.deriv.symm

private theorem hasDerivAt_deriv_normCosh_line_all
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (x y : E) (t s : ℝ) :
    HasDerivAt (deriv (fun u : ℝ ↦ Real.cosh (t * ‖x + u • y‖)))
      (deriv (deriv (fun u : ℝ ↦ Real.cosh (t * ‖x + u • y‖))) s) s := by
  let F : ℝ → ℝ := fun u ↦ Real.cosh (t * ‖x + u • y‖)
  by_cases hz : x + s • y = 0
  · let k := t * ‖y‖
    let G : ℝ → ℝ := fun u ↦ Real.cosh (k * (u - s))
    have hx : x = -(s • y) := by
      calc
        x = (x + s • y) - s • y := by module
        _ = 0 - s • y := congrArg (fun z : E ↦ z - s • y) hz
        _ = -(s • y) := by simp
    have hline (u : ℝ) : x + u • y = (u - s) • y := by
      rw [hx, sub_smul]
      module
    have harg (u : ℝ) : Real.cosh (t * ‖x + u • y‖) =
        Real.cosh (k * (u - s)) := by
      rw [hline, norm_smul, Real.norm_eq_abs]
      dsimp [k]
      calc
        Real.cosh (t * (|u - s| * ‖y‖)) =
            Real.cosh |t * (|u - s| * ‖y‖)| := (Real.cosh_abs _).symm
        _ = Real.cosh |(t * ‖y‖) * (u - s)| := by
          congr 1
          calc
            |t * (|u - s| * ‖y‖)| = |t| * |u - s| * ‖y‖ := by
              rw [abs_mul, abs_mul, abs_abs, abs_of_nonneg (norm_nonneg y)]
              ring
            _ = |(t * ‖y‖) * (u - s)| := by
              rw [abs_mul, abs_mul, abs_of_nonneg (norm_nonneg y)]
              ring
        _ = Real.cosh ((t * ‖y‖) * (u - s)) := Real.cosh_abs _
    have hFG : F = G := by
      funext u
      dsimp [F, G]
      exact harg u
    have hlin (u : ℝ) : HasDerivAt (fun v : ℝ ↦ k * (v - s)) k u := by
      simpa using ((hasDerivAt_id u).sub_const s).const_mul k
    have hderiv : deriv G = fun u : ℝ ↦ Real.sinh (k * (u - s)) * k := by
      funext u
      exact (hlin u).cosh.deriv
    have hFG' : deriv F = fun u : ℝ ↦ Real.sinh (k * (u - s)) * k := by
      rw [hFG, hderiv]
    have hsecond := ((hlin s).sinh).mul_const k
    have hsecond' : HasDerivAt (deriv F)
        ((Real.cosh (k * (s - s)) * k) * k) s := by
      exact hsecond.congr_of_eventuallyEq (Filter.EventuallyEq.of_eq hFG')
    exact hsecond'.congr_deriv hsecond'.deriv.symm
  · let G : ℝ → ℝ := fun u ↦ Real.sinh (t * ‖x + u • y‖) *
      (t * inner ℝ (x + u • y) y / ‖x + u • y‖)
    have hnormCont : ContinuousAt (fun u : ℝ ↦ ‖x + u • y‖) s := by fun_prop
    have hpos : ∀ᶠ u in 𝓝 s, 0 < ‖x + u • y‖ :=
      hnormCont.eventually (Ioi_mem_nhds (norm_pos_iff.mpr hz))
    have hEq : deriv F =ᶠ[𝓝 s] G := by
      filter_upwards [hpos] with u hu
      exact (hasDerivAt_normCosh_line x y t u (norm_pos_iff.mp hu)).deriv
    have hG := hasDerivAt_normCoshSlope_line x y t s hz
    have hsecond := hG.congr_of_eventuallyEq hEq
    exact hsecond.congr_deriv hsecond.deriv.symm

/-- The Bernstein threshold appearing in the manuscript. -/
def hilbertBernsteinRadius (sigmaSquared L x : ℝ) : ℝ :=
  Real.sqrt (2 * sigmaSquared * x) + 2 * L * x

/-- The Chernoff tilt optimized for `hilbertBernsteinRadius`. -/
def hilbertBernsteinTilt (sigmaSquared L x : ℝ) : ℝ :=
  hilbertBernsteinRadius sigmaSquared L x /
    (sigmaSquared + L * hilbertBernsteinRadius sigmaSquared L x)

private lemma cosh_le_of_nonneg_le {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    Real.cosh a ≤ Real.cosh b := by
  rw [Real.cosh_le_cosh]
  rw [abs_of_nonneg ha, abs_of_nonneg (le_trans ha hab)]
  exact hab

private lemma cosh_add_le_cosh_mul_exp {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Real.cosh (a + b) ≤ Real.cosh a * Real.exp b := by
  rw [Real.cosh_add]
  have hsa : Real.sinh a ≤ Real.cosh a := (Real.sinh_lt_cosh a).le
  have hsb : 0 ≤ Real.sinh b := Real.sinh_nonneg_iff.mpr hb
  calc
    Real.cosh a * Real.cosh b + Real.sinh a * Real.sinh b ≤
        Real.cosh a * Real.cosh b + Real.cosh a * Real.sinh b :=
      add_le_add le_rfl (mul_le_mul_of_nonneg_right hsa hsb)
    _ = Real.cosh a * Real.exp b := by rw [← mul_add, Real.cosh_add_sinh]

private lemma normCosh_line_growth
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (x y : E) (t s : ℝ) (ht : 0 ≤ t) (hs : 0 ≤ s) :
    Real.cosh (t * ‖x + s • y‖) ≤
      Real.cosh (t * ‖x‖) * Real.exp (t * ‖y‖ * s) := by
  have hnorm : ‖x + s • y‖ ≤ ‖x‖ + s * ‖y‖ := by
    calc
      ‖x + s • y‖ ≤ ‖x‖ + ‖s • y‖ := norm_add_le _ _
      _ = ‖x‖ + s * ‖y‖ := by rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hs]
  have harg : t * ‖x + s • y‖ ≤ t * ‖x‖ + t * ‖y‖ * s := by
    calc
      t * ‖x + s • y‖ ≤ t * (‖x‖ + s * ‖y‖) := mul_le_mul_of_nonneg_left hnorm ht
      _ = t * ‖x‖ + t * ‖y‖ * s := by ring
  have hx : 0 ≤ t * ‖x‖ := mul_nonneg ht (norm_nonneg _)
  have hleft : 0 ≤ t * ‖x + s • y‖ := mul_nonneg ht (norm_nonneg _)
  have hy : 0 ≤ t * ‖y‖ * s := by positivity
  calc
    Real.cosh (t * ‖x + s • y‖) ≤
        Real.cosh (t * ‖x‖ + t * ‖y‖ * s) := cosh_le_of_nonneg_le hleft harg
    _ ≤ Real.cosh (t * ‖x‖) * Real.exp (t * ‖y‖ * s) := cosh_add_le_cosh_mul_exp hx hy

/-- Exact second-order remainder bound for the radial cosh along a Hilbert line.
The first-order term is retained explicitly; after expectation it vanishes for
a centered increment, while the final term has the manuscript's sharp
`exp (t * ‖y‖) - 1 - t * ‖y‖` dependence. -/
theorem normCosh_line_taylor_bound
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (x y : E) (t : ℝ) (ht : 0 ≤ t) :
    Real.cosh (t * ‖x + y‖) ≤
      Real.cosh (t * ‖x‖) +
        deriv (fun s : ℝ ↦ Real.cosh (t * ‖x + s • y‖)) 0 +
          Real.cosh (t * ‖x‖) * (Real.exp (t * ‖y‖) - 1 - t * ‖y‖) := by
  let g : ℝ → ℝ := fun s ↦ Real.cosh (t * ‖x + s • y‖)
  let g₀ := g 0
  let d := deriv g 0
  let a := t * ‖y‖
  let r : ℝ → ℝ := fun s ↦ Real.exp (a * s) - 1 - a * s
  let r' : ℝ → ℝ := fun s ↦ Real.exp (a * s) * a - a
  let H : ℝ → ℝ := fun s ↦ g s - g₀ - d * s - g₀ * r s
  let H' : ℝ → ℝ := fun s ↦ deriv g s - d - g₀ * r' s
  have hg (s : ℝ) : HasDerivAt g (deriv g s) s := by
    simpa only [g] using hasDerivAt_normCosh_line_all x y t s
  have hg' (s : ℝ) : HasDerivAt (deriv g) (deriv (deriv g) s) s := by
    simpa only [g] using hasDerivAt_deriv_normCosh_line_all x y t s
  have hr (s : ℝ) : HasDerivAt r (r' s) s := by
    have hid : HasDerivAt (fun u : ℝ ↦ a * u) a s := by
      simpa using (hasDerivAt_id s).const_mul a
    have hexp : HasDerivAt (fun u : ℝ ↦ Real.exp (a * u))
        (Real.exp (a * s) * a) s := by
      exact (Real.hasDerivAt_exp (a * s)).comp s hid
    have hlin : HasDerivAt (fun u : ℝ ↦ a * u) a s := hid
    change HasDerivAt (fun u : ℝ ↦ (Real.exp (a * u) - 1) - a * u)
      (Real.exp (a * s) * a - a) s
    exact (hexp.sub_const 1).sub hlin
  have hr' (s : ℝ) : HasDerivAt r' (a ^ 2 * Real.exp (a * s)) s := by
    have hid : HasDerivAt (fun u : ℝ ↦ a * u) a s := by
      simpa using (hasDerivAt_id s).const_mul a
    have hexp : HasDerivAt (fun u : ℝ ↦ Real.exp (a * u))
        (Real.exp (a * s) * a) s := by
      exact (Real.hasDerivAt_exp (a * s)).comp s hid
    have hscaled := (HasDerivAt.const_mul a hexp).sub_const a
    simpa [r', pow_two, mul_assoc, mul_left_comm, mul_comm] using hscaled
  have hH (s : ℝ) : HasDerivAt H (H' s) s := by
    have hlin : HasDerivAt (fun u : ℝ ↦ d * u) d s := by
      simpa using (hasDerivAt_id s).const_mul d
    change HasDerivAt (fun u : ℝ ↦ ((g u - g₀) - d * u) - g₀ * r u)
      (deriv g s - d - g₀ * r' s) s
    exact (((hg s).sub_const g₀).sub hlin).sub (HasDerivAt.const_mul g₀ (hr s))
  have hH' (s : ℝ) : HasDerivAt H'
      (deriv (deriv g) s - g₀ * (a ^ 2 * Real.exp (a * s))) s := by
    change HasDerivAt (fun u : ℝ ↦ (deriv g u - d) - g₀ * r' u)
      (deriv (deriv g) s - g₀ * (a ^ 2 * Real.exp (a * s))) s
    exact ((hg' s).sub_const d).sub (HasDerivAt.const_mul g₀ (hr' s))
  have hI : interior (Set.Icc (0 : ℝ) 1) = Set.Ioo 0 1 := by ext; simp
  have hHcont : ContinuousOn H (Set.Icc (0 : ℝ) 1) := by
    dsimp [H, g, g₀, d, r]
    fun_prop
  have hsecond (s : ℝ) (hs : s ∈ interior (Set.Icc (0 : ℝ) 1)) :
      deriv (deriv g) s - g₀ * (a ^ 2 * Real.exp (a * s)) ≤ 0 := by
    rw [hI] at hs
    have hs0 : 0 ≤ s := hs.1.le
    have hderiv := deriv2_normCosh_line_le x y t s ht
    have hgrowth := normCosh_line_growth x y t s ht hs0
    have hcoef : t ^ 2 * ‖y‖ ^ 2 = a ^ 2 := by dsimp [a]; ring
    have hmul := mul_le_mul_of_nonneg_right hgrowth
      (mul_nonneg (sq_nonneg t) (sq_nonneg ‖y‖))
    have hrew : t ^ 2 * Real.cosh (t * ‖x + s • y‖) * ‖y‖ ^ 2 ≤
        g₀ * (a ^ 2 * Real.exp (a * s)) := by
      calc
        t ^ 2 * Real.cosh (t * ‖x + s • y‖) * ‖y‖ ^ 2 =
            (t ^ 2 * ‖y‖ ^ 2) * Real.cosh (t * ‖x + s • y‖) := by ring
        _ = a ^ 2 * Real.cosh (t * ‖x + s • y‖) := by rw [hcoef]
        _ ≤ a ^ 2 * (Real.cosh (t * ‖x‖) * Real.exp (t * ‖y‖ * s)) :=
          mul_le_mul_of_nonneg_left hgrowth (sq_nonneg a)
        _ = g₀ * (a ^ 2 * Real.exp (a * s)) := by
          simp only [g₀, g, a, zero_smul, add_zero]
          ring
    dsimp [g₀, g] at hrew
    linarith
  have hconcave : ConcaveOn ℝ (Set.Icc (0 : ℝ) 1) H := by
    apply concaveOn_of_hasDerivWithinAt2_nonpos (convex_Icc 0 1) hHcont
    · intro s hs
      exact (hH s).hasDerivWithinAt
    · intro s hs
      exact (hH' s).hasDerivWithinAt
    · exact hsecond
  have hHderiv0 : HasDerivAt H 0 0 := by
    have hzero : H' 0 = 0 := by simp [H', r', d]
    simpa [hzero] using hH 0
  have hsecant := hconcave.slope_le_of_hasDerivAt
    (by simp : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1)
    (by simp : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1) (by norm_num) hHderiv0
  have hHone : H 1 ≤ 0 := by
    have hslope : slope H 0 1 = H 1 - H 0 := by simp [slope_def_field]
    have hHzero : H 0 = 0 := by simp [H, r, g₀, d]
    rw [hslope, hHzero] at hsecant
    simpa using hsecant
  have hresult := hHone
  dsimp [H, r, g₀, d, a, g] at hresult
  simp only [zero_smul, add_zero] at hresult
  simp only [one_smul, mul_one] at hresult
  linarith

private lemma deriv_normCosh_line_at_zero_of_base_zero
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (y : E) (t : ℝ) :
    deriv (fun s : ℝ ↦ Real.cosh (t * ‖(0 : E) + s • y‖)) 0 = 0 := by
  classical
  let k := t * ‖y‖
  have hcosh (s : ℝ) :
      Real.cosh (t * ‖(0 : E) + s • y‖) = Real.cosh (k * s) := by
    rw [zero_add, norm_smul, Real.norm_eq_abs]
    dsimp [k]
    rw [← Real.cosh_abs (t * (|s| * ‖y‖)), ← Real.cosh_abs ((t * ‖y‖) * s)]
    congr 1
    calc
      |t * (|s| * ‖y‖)| = |t| * |s| * ‖y‖ := by
        rw [abs_mul, abs_mul, abs_abs, abs_of_nonneg (norm_nonneg y)]
        ring
      _ = |(t * ‖y‖) * s| := by
        rw [abs_mul, abs_mul, abs_of_nonneg (norm_nonneg y)]
        ring
  have hlin : HasDerivAt (fun s : ℝ ↦ k * s) k (0 : ℝ) := by
    simpa using (hasDerivAt_id (0 : ℝ)).const_mul k
  have hcosh' : HasDerivAt (fun s : ℝ ↦ Real.cosh (k * s))
      (Real.sinh (k * (0 : ℝ)) * k) (0 : ℝ) := hlin.cosh
  have hEq : (fun s : ℝ ↦ Real.cosh (t * ‖(0 : E) + s • y‖)) =ᶠ[𝓝 (0 : ℝ)]
      (fun s : ℝ ↦ Real.cosh (k * s)) := Filter.Eventually.of_forall hcosh
  have hderiv := (hcosh'.congr_of_eventuallyEq hEq).deriv
  simpa using hderiv

private lemma deriv_normCosh_line_at_zero_formula
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [DecidableEq E]
    (x y : E) (t : ℝ) :
    deriv (fun s : ℝ ↦ Real.cosh (t * ‖x + s • y‖)) 0 =
      if x = 0 then 0 else
        (t * Real.sinh (t * ‖x‖) / ‖x‖) * inner ℝ x y := by
  classical
  by_cases hx : x = 0
  · subst x
    simpa using deriv_normCosh_line_at_zero_of_base_zero y t
  · have hz : x + (0 : ℝ) • y ≠ 0 := by simpa using hx
    have hderiv := (hasDerivAt_normCosh_line x y t (0 : ℝ) hz).deriv
    rw [if_neg hx]
    calc
      deriv (fun s : ℝ ↦ Real.cosh (t * ‖x + s • y‖)) 0 =
          Real.sinh (t * ‖x‖) * (t * inner ℝ x y / ‖x‖) := by
            simpa using hderiv
      _ = (t * Real.sinh (t * ‖x‖) / ‖x‖) * inner ℝ x y := by
            field_simp [ne_of_gt (norm_pos_iff.mpr hx)]

private lemma exp_remainder_eq_tsum {z : ℝ} :
    Real.exp z - 1 - z =
      ∑' k : ℕ, z ^ (k + 2) / ((k + 2).factorial : ℝ) := by
  let f : ℕ → ℝ := fun n ↦ z ^ n / (n.factorial : ℝ)
  have hs : Summable f := by
    simpa [f] using NormedSpace.expSeries_div_summable z
  have hsplit := hs.sum_add_tsum_nat_add 2
  have hfirst : ∑ n ∈ Finset.range 2, f n = 1 + z := by
    norm_num [f, Finset.sum_range_succ]
  have hexpFun : Real.exp =
      fun w : ℝ ↦ ∑' n : ℕ, w ^ n / (n.factorial : ℝ) := by
    rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
  have hexp : Real.exp z = ∑ n ∈ Finset.range 2, f n + ∑' k, f (k + 2) := by
    calc
      Real.exp z = ∑' n, f n := by
        simpa [f] using congrFun hexpFun z
      _ = ∑ n ∈ Finset.range 2, f n + ∑' k, f (k + 2) := hsplit.symm
  rw [hfirst] at hexp
  dsimp [f] at hexp
  linarith

/-- An exponential-norm moment bound supplies every polynomial norm moment.
This is convenient for Gaussian rows, where the squared-radius Laplace transform
is usually shorter than differentiating its MGF repeatedly. -/
theorem integrable_norm_pow_and_integral_le_of_exp_norm
    {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E]
    (μ : Measure Ω) (X : Ω → E) (p : ℕ) {t K : ℝ}
    (ht : 0 < t) (hX : AEStronglyMeasurable X μ)
    (hExp : Integrable (fun ω ↦ Real.exp (t * ‖X ω‖)) μ)
    (hExpBound : ∫ ω, Real.exp (t * ‖X ω‖) ∂μ ≤ K) :
    Integrable (fun ω ↦ ‖X ω‖ ^ p) μ ∧
      ∫ ω, ‖X ω‖ ^ p ∂μ ≤ (p.factorial : ℝ) * (t⁻¹) ^ p * K := by
  let C : ℝ := (p.factorial : ℝ) * (t⁻¹) ^ p
  have hC : 0 ≤ C := by positivity
  have hpoint (ω : Ω) : ‖X ω‖ ^ p ≤ C * Real.exp (t * ‖X ω‖) := by
    have hx : 0 ≤ t * ‖X ω‖ := mul_nonneg ht.le (norm_nonneg _)
    have hTaylor := Real.pow_div_factorial_le_exp (t * ‖X ω‖) hx p
    have hFactorial : 0 < (p.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos p
    have hScaled : (t * ‖X ω‖) ^ p ≤ (p.factorial : ℝ) *
        Real.exp (t * ‖X ω‖) := by
      simpa only [mul_comm] using (div_le_iff₀ hFactorial).mp hTaylor
    have hInv : (t⁻¹) ^ p * t ^ p = 1 := by
      rw [← mul_pow]
      simp [ne_of_gt ht]
    calc
      ‖X ω‖ ^ p = (t⁻¹) ^ p * (t * ‖X ω‖) ^ p := by
        rw [mul_pow]
        calc
          ‖X ω‖ ^ p = ((t⁻¹) ^ p * t ^ p) * ‖X ω‖ ^ p := by rw [hInv, one_mul]
          _ = (t⁻¹) ^ p * (t ^ p * ‖X ω‖ ^ p) := by ring
      _ ≤ (t⁻¹) ^ p * ((p.factorial : ℝ) * Real.exp (t * ‖X ω‖)) :=
        mul_le_mul_of_nonneg_left hScaled (pow_nonneg (inv_nonneg.mpr ht.le) p)
      _ = C * Real.exp (t * ‖X ω‖) := by dsimp [C]; ring
  have hPowerMeas : AEStronglyMeasurable (fun ω ↦ ‖X ω‖ ^ p) μ :=
    (hX.norm.aemeasurable.pow_const p).aestronglyMeasurable
  have hPower : Integrable (fun ω ↦ ‖X ω‖ ^ p) μ := by
    apply Integrable.mono' (hExp.const_mul C) hPowerMeas
    filter_upwards with ω
    rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (norm_nonneg _) p)]
    exact hpoint ω
  constructor
  · exact hPower
  · calc
      ∫ ω, ‖X ω‖ ^ p ∂μ ≤ ∫ ω, C * Real.exp (t * ‖X ω‖) ∂μ :=
        integral_mono hPower (hExp.const_mul C) hpoint
      _ = C * ∫ ω, Real.exp (t * ‖X ω‖) ∂μ := integral_const_mul C _
      _ ≤ C * K := mul_le_mul_of_nonneg_left hExpBound hC
      _ = (p.factorial : ℝ) * (t⁻¹) ^ p * K := by simp [C, mul_assoc]

/-- Integrating the scalar exponential remainder term-by-term converts the
all-orders Hilbert-norm moment hypothesis into the geometric Bernstein factor.
The integrability assumptions are explicit so this lemma can be reused for
non-Gaussian increments as well. -/
theorem integral_exp_norm_remainder_le_of_all_moments
    {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E]
    (μ : Measure Ω) (X : Ω → E) {t sigmaSquared L : ℝ}
    (hsigma : 0 ≤ sigmaSquared) (hL : 0 ≤ L) (ht : 0 ≤ t)
    (htL : t * L < 1)
    (hPower : ∀ p, 2 ≤ p → Integrable (fun ω ↦ ‖X ω‖ ^ p) μ)
    (hMoment : ∀ p, 2 ≤ p →
      ∫ ω, ‖X ω‖ ^ p ∂μ ≤ (p.factorial : ℝ) * sigmaSquared * L ^ (p - 2) / 2) :
    ∫ ω, Real.exp (t * ‖X ω‖) - 1 - t * ‖X ω‖ ∂μ ≤
      sigmaSquared * t ^ 2 / (2 * (1 - t * L)) := by
  let moment : ℕ → ℝ := fun p ↦ ∫ ω, ‖X ω‖ ^ p ∂μ
  let term : ℕ → Ω → ℝ := fun k ω ↦
    (t ^ (k + 2) / ((k + 2).factorial : ℝ)) * ‖X ω‖ ^ (k + 2)
  let q := t * L
  let A := sigmaSquared * t ^ 2 / 2
  have hq0 : 0 ≤ q := mul_nonneg ht hL
  have hq1 : q < 1 := by simpa [q] using htL
  have hA : 0 ≤ A := by positivity
  have hmNonneg : ∀ p, 2 ≤ p → 0 ≤ moment p := by
    intro p hp
    apply integral_nonneg
    intro ω
    exact pow_nonneg (norm_nonneg (X ω)) p
  have hmBound : ∀ p, 2 ≤ p →
      moment p ≤ (p.factorial : ℝ) * sigmaSquared * L ^ (p - 2) / 2 := by
    intro p hp
    exact hMoment p hp
  have hgeom : Summable fun k : ℕ ↦ A * q ^ k :=
    (summable_geometric_of_lt_one hq0 hq1).mul_left A
  have hMomentSeries :=
    hilbertBernstein_infiniteMomentSeries_le_geometric hsigma hL ht htL
      hmNonneg hmBound
  have htermInt (k : ℕ) : Integrable (term k) μ := by
    dsimp [term]
    exact (hPower (k + 2) (by omega)).const_mul
      (t ^ (k + 2) / ((k + 2).factorial : ℝ))
  have htermNonneg (k : ℕ) (ω : Ω) : 0 ≤ term k ω := by
    dsimp [term]
    positivity
  have htermIntegral (k : ℕ) :
      ∫ ω, term k ω ∂μ =
        t ^ (k + 2) * moment (k + 2) / ((k + 2).factorial : ℝ) := by
    simp [term, moment, integral_const_mul]
    ring
  have htermNormIntegral (k : ℕ) :
      ∫ ω, ‖term k ω‖ ∂μ =
        t ^ (k + 2) * moment (k + 2) / ((k + 2).factorial : ℝ) := by
    calc
      ∫ ω, ‖term k ω‖ ∂μ = ∫ ω, term k ω ∂μ := by
        apply integral_congr_ae
        filter_upwards with ω
        rw [Real.norm_eq_abs, abs_of_nonneg (htermNonneg k ω)]
      _ = _ := htermIntegral k
  have htermBound (k : ℕ) :
      ∫ ω, ‖term k ω‖ ∂μ ≤ A * q ^ k := by
    have hk : 2 ≤ k + 2 := by omega
    have h := hilbertBernstein_momentTerm_le_geometric
      (p := k + 2) (t := t) (sigmaSquared := sigmaSquared) (L := L)
      (moment := moment (k + 2)) hk ht (hmBound (k + 2) hk)
    calc
      ∫ ω, ‖term k ω‖ ∂μ =
          t ^ (k + 2) * moment (k + 2) / ((k + 2).factorial : ℝ) :=
        htermNormIntegral k
      _ ≤ A * q ^ k := by simpa [A, q] using h
  have htermSummable : Summable fun k : ℕ ↦ ∫ ω, ‖term k ω‖ ∂μ :=
    Summable.of_nonneg_of_le (fun k ↦ integral_nonneg fun ω ↦ norm_nonneg (term k ω))
      htermBound hgeom
  have hIntegralTsum :=
    MeasureTheory.integral_tsum_of_summable_integral_norm htermInt htermSummable
  have hPointwise (ω : Ω) :
      Real.exp (t * ‖X ω‖) - 1 - t * ‖X ω‖ = ∑' k, term k ω := by
    calc
      Real.exp (t * ‖X ω‖) - 1 - t * ‖X ω‖ =
          ∑' k, (t * ‖X ω‖) ^ (k + 2) / ((k + 2).factorial : ℝ) :=
        exp_remainder_eq_tsum (z := t * ‖X ω‖)
      _ = ∑' k, term k ω := tsum_congr fun k ↦ by
        dsimp [term]
        rw [mul_pow]
        ring
  have hIntegralEq :
      (∫ ω, Real.exp (t * ‖X ω‖) - 1 - t * ‖X ω‖ ∂μ) =
        ∑' k, ∫ ω, term k ω ∂μ := by
    calc
      _ = ∫ ω, ∑' k, term k ω ∂μ :=
        integral_congr_ae (Filter.Eventually.of_forall hPointwise)
      _ = _ := hIntegralTsum.symm
  have hSeriesEq :
      (∑' k, ∫ ω, term k ω ∂μ) =
        ∑' k, t ^ (k + 2) * moment (k + 2) / ((k + 2).factorial : ℝ) :=
    tsum_congr fun k ↦ htermIntegral k
  calc
    ∫ ω, Real.exp (t * ‖X ω‖) - 1 - t * ‖X ω‖ ∂μ =
        ∑' k, ∫ ω, term k ω ∂μ := hIntegralEq
    _ = ∑' k, t ^ (k + 2) * moment (k + 2) / ((k + 2).factorial : ℝ) := hSeriesEq
    _ ≤ sigmaSquared * t ^ 2 / (2 * (1 - t * L)) := hMomentSeries

/-- The linear Taylor term of the radial Hilbert-space cosh has zero expectation
under a Bochner-centered increment. -/
theorem integral_deriv_normCosh_line_eq_zero_of_centered
    {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E]
    (μ : Measure Ω) (X : Ω → E) (x : E) (t : ℝ)
    (hX : Integrable X μ) (hXmean : ∫ ω, X ω ∂μ = 0) :
    ∫ ω, deriv (fun s : ℝ ↦ Real.cosh (t * ‖x + s • X ω‖)) 0 ∂μ = 0 := by
  classical
  by_cases hx : x = 0
  · have hEq : (fun ω ↦ deriv
        (fun s : ℝ ↦ Real.cosh (t * ‖x + s • X ω‖)) 0) = fun _ ↦ (0 : ℝ) := by
      funext ω
      rw [deriv_normCosh_line_at_zero_formula]
      simp [hx]
    rw [hEq]
    simp
  · let c := t * Real.sinh (t * ‖x‖) / ‖x‖
    have hEq : (fun ω ↦ deriv
        (fun s : ℝ ↦ Real.cosh (t * ‖x + s • X ω‖)) 0) =
        fun ω ↦ c * inner ℝ x (X ω) := by
      funext ω
      rw [deriv_normCosh_line_at_zero_formula, if_neg hx]
    rw [hEq, integral_const_mul, integral_inner hX x, hXmean]
    simp [c]

/-- One Taylor step in the Hilbert-space Bernstein proof.  Once the exponential
remainder has the all-orders-moment bound, centering cancels the linear term and
the cosh moment-generating function grows by at most the scalar Bernstein
factor.  This isolates the analytic integration step from the later iteration
over independent summands. -/
theorem integral_cosh_norm_add_le_of_remainder_moment_bound
    {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (X : Ω → E) (x : E)
    {t C : ℝ} (ht : 0 ≤ t)
    (hX : Integrable X μ) (hXmean : ∫ ω, X ω ∂μ = 0)
    (hCosh : Integrable (fun ω ↦ Real.cosh (t * ‖x + X ω‖)) μ)
    (hRemainder : Integrable
      (fun ω ↦ Real.exp (t * ‖X ω‖) - 1 - t * ‖X ω‖) μ)
    (hRemainderMoment :
      ∫ ω, Real.exp (t * ‖X ω‖) - 1 - t * ‖X ω‖ ∂μ ≤
        C) :
    ∫ ω, Real.cosh (t * ‖x + X ω‖) ∂μ ≤
      Real.cosh (t * ‖x‖) * Real.exp C := by
  classical
  let d : Ω → ℝ := fun ω ↦
    deriv (fun s : ℝ ↦ Real.cosh (t * ‖x + s • X ω‖)) 0
  let R : Ω → ℝ := fun ω ↦ Real.exp (t * ‖X ω‖) - 1 - t * ‖X ω‖
  let c := Real.cosh (t * ‖x‖)
  have hdmean : ∫ ω, d ω ∂μ = 0 :=
    integral_deriv_normCosh_line_eq_zero_of_centered μ X x t hX hXmean
  have hdint : Integrable d μ := by
    by_cases hx : x = 0
    · have hEq : d = fun _ ↦ (0 : ℝ) := by
        funext ω
        dsimp [d]
        rw [deriv_normCosh_line_at_zero_formula]
        simp [hx]
      rw [hEq]
      exact integrable_const _
    · let a := t * Real.sinh (t * ‖x‖) / ‖x‖
      have hEq : d = fun ω ↦ a * inner ℝ x (X ω) := by
        funext ω
        dsimp [d, a]
        rw [deriv_normCosh_line_at_zero_formula, if_neg hx]
      rw [hEq]
      exact (hX.const_inner x).const_mul a
  have hCDint : Integrable (fun ω ↦ c + d ω) μ :=
    (integrable_const c).add hdint
  have hCRint : Integrable (fun ω ↦ c * R ω) μ :=
    hRemainder.const_mul c
  have hGint : Integrable (fun ω ↦ c + d ω + c * R ω) μ :=
    hCDint.add hCRint
  have hpoint : ∀ ω, Real.cosh (t * ‖x + X ω‖) ≤ c + d ω + c * R ω := by
    intro ω
    simpa [c, d, R] using normCosh_line_taylor_bound x (X ω) t ht
  have hint := integral_mono_ae hCosh hGint (Filter.Eventually.of_forall hpoint)
  have hGintEq :
      (∫ ω, c + d ω + c * R ω ∂μ) = c + c * (∫ ω, R ω ∂μ) := by
    rw [integral_add hCDint hCRint]
    rw [integral_add (integrable_const c) hdint]
    rw [integral_const, hdmean, integral_const_mul]
    simp
  have hRemainderMoment' : (∫ ω, R ω ∂μ) ≤ C := by
    change (∫ ω, Real.exp (t * ‖X ω‖) - 1 - t * ‖X ω‖ ∂μ) ≤ C
    exact hRemainderMoment
  have hFactor : 1 + (∫ ω, R ω ∂μ) ≤ Real.exp C := by
    calc
      1 + (∫ ω, R ω ∂μ) ≤ Real.exp (∫ ω, R ω ∂μ) := by
        linarith [Real.add_one_le_exp (∫ ω, R ω ∂μ)]
      _ ≤ Real.exp C := Real.exp_le_exp.mpr hRemainderMoment'
  have hc : 0 ≤ c := (Real.cosh_pos _).le
  calc
    ∫ ω, Real.cosh (t * ‖x + X ω‖) ∂μ ≤ ∫ ω, c + d ω + c * R ω ∂μ := hint
    _ = c + c * (∫ ω, R ω ∂μ) := hGintEq
    _ = c * (1 + ∫ ω, R ω ∂μ) := by ring
    _ ≤ c * Real.exp C := mul_le_mul_of_nonneg_left hFactor hc
    _ = Real.cosh (t * ‖x‖) * Real.exp C := by rfl

private lemma real_cosh_le_exp_abs (x : ℝ) : Real.cosh x ≤ Real.exp |x| := by
  rw [Real.cosh_eq]
  apply (div_le_iff₀ (by norm_num : (0 : ℝ) < 2)).2
  have hx := Real.exp_le_exp.mpr (le_abs_self x)
  have hnx := Real.exp_le_exp.mpr (by simpa [abs_neg] using (le_abs_self (-x)))
  nlinarith

/-- A fixed exponential moment supplies integrability, while an independent
all-orders factorial moment ledger supplies the sharper Bernstein variance
and scale parameters. This separates the tail needed for domination from the
second-moment constant that controls the concentration radius. -/
theorem integrable_and_integral_cosh_norm_add_le_of_exp_norm_and_moment_bound_of_lt
    {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] [OpensMeasurableSpace E]
    [SecondCountableTopology E] [MeasurableAdd₂ E]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (X : Ω → E) (x : E)
    {t sigmaSquared L : ℝ}
    (ht : 0 ≤ t) (ht₈ : t ≤ (1 / 8 : ℝ)) (htL : t * L < 1)
    (hsigma : 0 ≤ sigmaSquared) (hL : 0 ≤ L)
    (hXmeas : Measurable X) (hX : Integrable X μ)
    (hXmean : ∫ ω, X ω ∂μ = 0)
    (hExp : Integrable (fun ω ↦ Real.exp ((1 / 8 : ℝ) * ‖X ω‖)) μ)
    (hMoment : ∀ p, 2 ≤ p →
      Integrable (fun ω ↦ ‖X ω‖ ^ p) μ ∧
        ∫ ω, ‖X ω‖ ^ p ∂μ ≤
          (p.factorial : ℝ) * sigmaSquared * L ^ (p - 2) / 2) :
    Integrable (fun ω ↦ Real.cosh (t * ‖x + X ω‖)) μ ∧
      ∫ ω, Real.cosh (t * ‖x + X ω‖) ∂μ ≤
        Real.cosh (t * ‖x‖) *
          Real.exp (sigmaSquared * t ^ 2 / (2 * (1 - t * L))) := by
  have hlowMeas : Measurable (fun ω ↦ Real.exp (t * ‖X ω‖)) :=
    Real.continuous_exp.measurable.comp
      (measurable_const.mul (continuous_norm.measurable.comp hXmeas))
  have hlowExp : Integrable (fun ω ↦ Real.exp (t * ‖X ω‖)) μ := by
    apply hExp.mono' hlowMeas.aestronglyMeasurable
    filter_upwards with ω
    change ‖Real.exp (t * ‖X ω‖)‖ ≤
      Real.exp ((1 / 8 : ℝ) * ‖X ω‖)
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right ht₈ (norm_nonneg (X ω)))
  have hMomentIntegrable : ∀ p, 2 ≤ p → Integrable (fun ω ↦ ‖X ω‖ ^ p) μ :=
    fun p hp ↦ (hMoment p hp).1
  have hMomentBound : ∀ p, 2 ≤ p →
      ∫ ω, ‖X ω‖ ^ p ∂μ ≤
        (p.factorial : ℝ) * sigmaSquared * L ^ (p - 2) / 2 :=
    fun p hp ↦ (hMoment p hp).2
  have hRemainder : Integrable
      (fun ω ↦ Real.exp (t * ‖X ω‖) - 1 - t * ‖X ω‖) μ := by
    exact (hlowExp.sub (integrable_const _)).sub (hX.norm.const_mul t)
  have hRemainderBound :
      ∫ ω, Real.exp (t * ‖X ω‖) - 1 - t * ‖X ω‖ ∂μ ≤
        sigmaSquared * t ^ 2 / (2 * (1 - t * L)) :=
    integral_exp_norm_remainder_le_of_all_moments μ X hsigma hL ht htL
      hMomentIntegrable hMomentBound
  have hshiftMeas : Measurable (fun ω ↦ x + X ω) := measurable_const.add hXmeas
  have hcoshMeas : Measurable
      (fun ω ↦ Real.cosh (t * ‖x + X ω‖)) :=
    Real.continuous_cosh.measurable.comp
      (measurable_const.mul (continuous_norm.measurable.comp hshiftMeas))
  have hcoshMajor : Integrable
      (fun ω ↦ Real.cosh (t * ‖x‖) * Real.exp (t * ‖X ω‖)) μ :=
    hlowExp.const_mul _
  have hcoshPoint (ω : Ω) :
      Real.cosh (t * ‖x + X ω‖) ≤
        Real.cosh (t * ‖x‖) * Real.exp (t * ‖X ω‖) := by
    simpa using normCosh_line_growth x (X ω) t 1 ht (by norm_num)
  have hCosh : Integrable (fun ω ↦ Real.cosh (t * ‖x + X ω‖)) μ := by
    apply hcoshMajor.mono' hcoshMeas.aestronglyMeasurable
    filter_upwards with ω
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.cosh_pos _).le]
    exact hcoshPoint ω
  exact ⟨hCosh,
    integral_cosh_norm_add_le_of_remainder_moment_bound μ X x ht hX hXmean
      hCosh hRemainder hRemainderBound⟩

/-- A centered Hilbert increment with a rank-free exponential norm moment has
a Bernstein-form cosh-MGF bound at every admissible tilt. The exponential
moment is converted to all polynomial moments, then the radial Taylor
remainder gives the quadratic-in-tilt factor needed for product concentration. -/
theorem integrable_and_integral_cosh_norm_add_le_of_exp_norm_bound_of_lt
    {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] [OpensMeasurableSpace E]
    [SecondCountableTopology E] [MeasurableAdd₂ E]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (X : Ω → E) (x : E) {t K : ℝ}
    (ht : 0 ≤ t) (htL : t * 8 < 1) (hK : 0 ≤ K)
    (hXmeas : Measurable X) (hX : Integrable X μ)
    (hXmean : ∫ ω, X ω ∂μ = 0)
    (hExp : Integrable (fun ω ↦ Real.exp ((1 / 8 : ℝ) * ‖X ω‖)) μ)
    (hExpBound : ∫ ω, Real.exp ((1 / 8 : ℝ) * ‖X ω‖) ∂μ ≤ K) :
    Integrable (fun ω ↦ Real.cosh (t * ‖x + X ω‖)) μ ∧
      ∫ ω, Real.cosh (t * ‖x + X ω‖) ∂μ ≤
        Real.cosh (t * ‖x‖) *
          Real.exp ((128 * K) * t ^ 2 / (2 * (1 - t * 8))) := by
  have ht₈ : t ≤ (1 / 8 : ℝ) := by nlinarith
  have hlowMeas : Measurable (fun ω ↦ Real.exp (t * ‖X ω‖)) :=
    Real.continuous_exp.measurable.comp
      (measurable_const.mul (continuous_norm.measurable.comp hXmeas))
  have hlowExp : Integrable (fun ω ↦ Real.exp (t * ‖X ω‖)) μ := by
    apply hExp.mono' hlowMeas.aestronglyMeasurable
    filter_upwards with ω
    change ‖Real.exp (t * ‖X ω‖)‖ ≤
      Real.exp ((1 / 8 : ℝ) * ‖X ω‖)
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right ht₈ (norm_nonneg (X ω)))
  have hpowerData (p : ℕ) :
      Integrable (fun ω ↦ ‖X ω‖ ^ p) μ ∧
        ∫ ω, ‖X ω‖ ^ p ∂μ ≤ (p.factorial : ℝ) * 8 ^ p * K := by
    have h := integrable_norm_pow_and_integral_le_of_exp_norm μ X p
      (by norm_num) hXmeas.aestronglyMeasurable hExp hExpBound
    simpa using h
  have hpower : ∀ p, 2 ≤ p → (8 : ℝ) ^ p = 64 * 8 ^ (p - 2) := by
    intro p hp
    rw [show p = (p - 2) + 2 by omega, pow_add]
    norm_num
    ring
  have hMoment : ∀ p, 2 ≤ p → Integrable (fun ω ↦ ‖X ω‖ ^ p) μ :=
    fun p _ ↦ (hpowerData p).1
  have hBernsteinMoment : ∀ p, 2 ≤ p →
      ∫ ω, ‖X ω‖ ^ p ∂μ ≤
        (p.factorial : ℝ) * (128 * K) * 8 ^ (p - 2) / 2 := by
    intro p hp
    calc
      ∫ ω, ‖X ω‖ ^ p ∂μ ≤ (p.factorial : ℝ) * 8 ^ p * K := (hpowerData p).2
      _ = (p.factorial : ℝ) * (128 * K) * 8 ^ (p - 2) / 2 := by
        rw [hpower p hp]
        ring
  have hRemainder : Integrable
      (fun ω ↦ Real.exp (t * ‖X ω‖) - 1 - t * ‖X ω‖) μ := by
    exact (hlowExp.sub (integrable_const _)).sub
      (hX.norm.const_mul t)
  have hRemainderBound :
      ∫ ω, Real.exp (t * ‖X ω‖) - 1 - t * ‖X ω‖ ∂μ ≤
        (128 * K) * t ^ 2 / (2 * (1 - t * 8)) := by
    have h := integral_exp_norm_remainder_le_of_all_moments
      (μ := μ) (X := X) (t := t) (sigmaSquared := 128 * K) (L := 8)
      (mul_nonneg (by norm_num) hK) (by norm_num) ht htL
      hMoment hBernsteinMoment
    exact h
  have hshiftMeas : Measurable (fun ω ↦ x + X ω) := measurable_const.add hXmeas
  have hcoshMeas : Measurable
      (fun ω ↦ Real.cosh (t * ‖x + X ω‖)) :=
    Real.continuous_cosh.measurable.comp
      (measurable_const.mul (continuous_norm.measurable.comp hshiftMeas))
  have hcoshMajor : Integrable
      (fun ω ↦ Real.cosh (t * ‖x‖) * Real.exp (t * ‖X ω‖)) μ :=
    hlowExp.const_mul _
  have hcoshPoint (ω : Ω) :
      Real.cosh (t * ‖x + X ω‖) ≤
        Real.cosh (t * ‖x‖) * Real.exp (t * ‖X ω‖) := by
    simpa using normCosh_line_growth x (X ω) t 1 ht (by norm_num)
  have hCosh : Integrable (fun ω ↦ Real.cosh (t * ‖x + X ω‖)) μ := by
    apply hcoshMajor.mono' hcoshMeas.aestronglyMeasurable
    filter_upwards with ω
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.cosh_pos _).le]
    exact hcoshPoint ω
  have hstep := integral_cosh_norm_add_le_of_remainder_moment_bound
    (μ := μ) (X := X) (x := x) (t := t) ht hX hXmean hCosh hRemainder
    hRemainderBound
  exact ⟨hCosh, hstep⟩

/-- The fixed tilt used by the renewal row is a specialization of the general
Bernstein-form MGF estimate. -/
theorem integrable_and_integral_cosh_norm_add_le_of_exp_norm_bound
    {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] [OpensMeasurableSpace E]
    [SecondCountableTopology E] [MeasurableAdd₂ E]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (X : Ω → E) (x : E) (K : ℝ)
    (hK : 0 ≤ K) (hXmeas : Measurable X) (hX : Integrable X μ)
    (hXmean : ∫ ω, X ω ∂μ = 0)
    (hExp : Integrable (fun ω ↦ Real.exp ((1 / 8 : ℝ) * ‖X ω‖)) μ)
    (hExpBound : ∫ ω, Real.exp ((1 / 8 : ℝ) * ‖X ω‖) ∂μ ≤ K) :
    Integrable (fun ω ↦ Real.cosh ((1 / 16 : ℝ) * ‖x + X ω‖)) μ ∧
      ∫ ω, Real.cosh ((1 / 16 : ℝ) * ‖x + X ω‖) ∂μ ≤
        Real.cosh ((1 / 16 : ℝ) * ‖x‖) * Real.exp (K / 2) := by
  have h := integrable_and_integral_cosh_norm_add_le_of_exp_norm_bound_of_lt
    μ X x (t := (1 / 16 : ℝ)) (K := K) (by norm_num) (by norm_num) hK hXmeas
    hX hXmean hExp hExpBound
  have hconstant :
      (128 * K) * (1 / 16 : ℝ) ^ 2 /
        (2 * (1 - (1 / 16 : ℝ) * 8)) = K / 2 := by
    norm_num
    ring
  rw [hconstant] at h
  exact h

/-- Chernoff's inequality for a norm-valued random variable, using a bound on
its cosh moment-generating function.  This step is valid for any normed space;
the Hilbert structure is needed in the preceding MGF estimate. -/
theorem measureReal_norm_ge_le_of_integral_cosh
    {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (X : Ω → E) {t u M : ℝ}
    (ht : 0 ≤ t) (hu : 0 ≤ u) (hM : 0 ≤ M)
    (hIntegrable : Integrable (fun ω ↦ Real.cosh (t * ‖X ω‖)) μ)
    (hMgf : ∫ ω, Real.cosh (t * ‖X ω‖) ∂μ ≤ M) :
    μ.real {ω | u ≤ ‖X ω‖} ≤ 2 * M * Real.exp (-(t * u)) := by
  let D := Real.cosh (t * u)
  let G : Ω → ℝ := fun ω ↦ Real.cosh (t * ‖X ω‖) * D⁻¹
  have hD : 0 < D := Real.cosh_pos _
  have hGIntegrable : Integrable G μ := by
    exact hIntegrable.mul_const D⁻¹
  have hGNonneg : 0 ≤ᵐ[μ] G := Filter.Eventually.of_forall fun ω ↦ by
    exact mul_nonneg (Real.cosh_pos _).le (inv_nonneg.mpr hD.le)
  have hGOne : ∀ ω ∈ {ω | u ≤ ‖X ω‖}, 1 ≤ G ω := by
    intro ω hω
    have harg : t * u ≤ t * ‖X ω‖ := mul_le_mul_of_nonneg_left hω ht
    have hcosh : D ≤ Real.cosh (t * ‖X ω‖) := by
      dsimp [D]
      exact cosh_le_of_nonneg_le (mul_nonneg ht hu) harg
    calc
      1 = D * D⁻¹ := (mul_inv_cancel₀ hD.ne').symm
      _ ≤ Real.cosh (t * ‖X ω‖) * D⁻¹ :=
        mul_le_mul_of_nonneg_right hcosh (inv_nonneg.mpr hD.le)
      _ = G ω := rfl
  have hMarkov :
      μ {ω | u ≤ ‖X ω‖} ≤ ENNReal.ofReal (∫ ω, G ω ∂μ) :=
    hGIntegrable.measure_le_integral hGNonneg hGOne
  have hIntegralG :
      (∫ ω, G ω ∂μ) = (∫ ω, Real.cosh (t * ‖X ω‖) ∂μ) * D⁻¹ := by
    simp only [G, integral_mul_const]
  have hIntegralBound :
      (∫ ω, G ω ∂μ) ≤ M * D⁻¹ := by
    rw [hIntegralG]
    exact mul_le_mul_of_nonneg_right hMgf (inv_nonneg.mpr hD.le)
  have hExpD : Real.exp (t * u) ≤ 2 * D := by
    dsimp [D]
    rw [Real.cosh_eq]
    have hneg : 0 ≤ Real.exp (-(t * u)) := (Real.exp_pos _).le
    nlinarith [Real.exp_pos (t * u)]
  have hHalfD : Real.exp (t * u) / 2 ≤ D := by
    nlinarith [hExpD]
  have hInvD : D⁻¹ ≤ 2 * Real.exp (-(t * u)) := by
    have hinv : D⁻¹ ≤ (Real.exp (t * u) / 2)⁻¹ :=
      (inv_le_inv₀ hD (by positivity)).2 hHalfD
    have hinvEq : (Real.exp (t * u) / 2)⁻¹ = 2 * Real.exp (-(t * u)) := by
      rw [Real.exp_neg]
      field_simp [Real.exp_ne_zero]
    rw [hinvEq] at hinv
    exact hinv
  have hFinalIntegral :
      (∫ ω, G ω ∂μ) ≤ 2 * M * Real.exp (-(t * u)) := by
    calc
      (∫ ω, G ω ∂μ) ≤ M * D⁻¹ := hIntegralBound
      _ ≤ M * (2 * Real.exp (-(t * u))) :=
        mul_le_mul_of_nonneg_left hInvD hM
      _ = 2 * M * Real.exp (-(t * u)) := by ring
  have hnonneg : 0 ≤ 2 * M * Real.exp (-(t * u)) := by positivity
  calc
    μ.real {ω | u ≤ ‖X ω‖} = (μ {ω | u ≤ ‖X ω‖}).toReal := rfl
    _ ≤ (ENNReal.ofReal (∫ ω, G ω ∂μ)).toReal :=
      (ENNReal.toReal_le_toReal (measure_ne_top μ _) ENNReal.ofReal_ne_top).2 hMarkov
    _ ≤ 2 * M * Real.exp (-(t * u)) := by
      rw [ENNReal.toReal_ofReal (integral_nonneg_of_ae hGNonneg)]
      exact hFinalIntegral

/-- The optimized Chernoff tilt turns the manuscript's cosh-MGF estimate into
its Bernstein tail at the stated square-root-plus-linear threshold. -/
theorem measureReal_norm_ge_le_of_cosh_mgf_bernstein
    {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (X : Ω → E) {sigmaSquared L x : ℝ}
    (hsigma : 0 < sigmaSquared) (hL : 0 ≤ L) (hx : 0 < x)
    (hIntegrable :
      Integrable
        (fun ω ↦ Real.cosh
          (hilbertBernsteinTilt sigmaSquared L x * ‖X ω‖)) μ)
    (hMgf :
      ∫ ω, Real.cosh
          (hilbertBernsteinTilt sigmaSquared L x * ‖X ω‖) ∂μ ≤
        Real.exp
          (sigmaSquared * hilbertBernsteinTilt sigmaSquared L x ^ 2 /
            (2 * (1 - hilbertBernsteinTilt sigmaSquared L x * L)))) :
    μ.real {ω | hilbertBernsteinRadius sigmaSquared L x ≤ ‖X ω‖} ≤
      2 * Real.exp (-x) := by
  let u := hilbertBernsteinRadius sigmaSquared L x
  let t := hilbertBernsteinTilt sigmaSquared L x
  have htEq : t = u / (sigmaSquared + L * u) := by
    rfl
  have hu : 0 < u := by
    dsimp [u, hilbertBernsteinRadius]
    have hsx : 0 < 2 * sigmaSquared * x := by positivity
    positivity
  have hden : 0 < sigmaSquared + L * u := by positivity
  have ht : 0 < t := by
    dsimp [t, hilbertBernsteinTilt]
    exact div_pos hu hden
  have htL : t * L < 1 := by
    rw [htEq, div_mul_eq_mul_div]
    apply (div_lt_one hden).2
    dsimp [u, hilbertBernsteinRadius]
    nlinarith [mul_nonneg hL hu.le]
  have hOneMinus : 1 - t * L = sigmaSquared / (sigmaSquared + L * u) := by
    rw [htEq]
    field_simp [ne_of_gt hden]
    ring
  have hExponent :
      sigmaSquared * t ^ 2 / (2 * (1 - t * L)) - t * u =
        -(u ^ 2 / (2 * (sigmaSquared + L * u))) := by
    rw [hOneMinus]
    rw [htEq]
    field_simp [ne_of_gt hden, ne_of_gt hsigma]
    ring
  have hRadiusSquare : 2 * sigmaSquared * x + 2 * L * x * u ≤ u ^ 2 := by
    dsimp [u, hilbertBernsteinRadius]
    have hsqrt : 0 ≤ Real.sqrt (2 * sigmaSquared * x) := Real.sqrt_nonneg _
    have hsqrtSq : (Real.sqrt (2 * sigmaSquared * x)) ^ 2 = 2 * sigmaSquared * x :=
      Real.sq_sqrt (by positivity)
    nlinarith [mul_nonneg hL (mul_nonneg hx.le hsqrt)]
  have hExpTail :
      sigmaSquared * t ^ 2 / (2 * (1 - t * L)) - t * u ≤ -x := by
    rw [hExponent]
    have hden' : 0 < 2 * (sigmaSquared + L * u) := by positivity
    have hfrac : x ≤ u ^ 2 / (2 * (sigmaSquared + L * u)) := by
      apply (le_div_iff₀ hden').2
      nlinarith [hRadiusSquare]
    linarith
  have hTiltBound :
      2 * Real.exp
          (sigmaSquared * t ^ 2 / (2 * (1 - t * L))) * Real.exp (-(t * u)) ≤
        2 * Real.exp (-x) := by
    have hexp := Real.exp_le_exp.mpr hExpTail
    calc
      2 * Real.exp (sigmaSquared * t ^ 2 / (2 * (1 - t * L))) * Real.exp (-(t * u)) =
          2 * Real.exp
            (sigmaSquared * t ^ 2 / (2 * (1 - t * L)) - t * u) := by
              calc
                _ = 2 * (Real.exp (sigmaSquared * t ^ 2 / (2 * (1 - t * L))) *
                    Real.exp (-(t * u))) := by ring
                _ = 2 * Real.exp
                    (sigmaSquared * t ^ 2 / (2 * (1 - t * L)) + -(t * u)) := by
                      rw [Real.exp_add]
                _ = _ := by congr 2
      _ ≤ 2 * Real.exp (-x) := mul_le_mul_of_nonneg_left hexp (by norm_num)
  have hTail := measureReal_norm_ge_le_of_integral_cosh μ X ht.le hu.le
    (Real.exp_nonneg _) hIntegrable hMgf
  simpa only [u, t, hilbertBernsteinRadius, hilbertBernsteinTilt] using
    hTail.trans hTiltBound

#print axioms deriv2_normCosh_line_le
#print axioms normCosh_line_taylor_bound
#print axioms measureReal_norm_ge_le_of_cosh_mgf_bernstein

end

end MMNNTrain
