import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Analysis.Convex.Mul
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Hilbert-space Bernstein concentration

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
#print axioms measureReal_norm_ge_le_of_cosh_mgf_bernstein

end

end MMNNTrain
