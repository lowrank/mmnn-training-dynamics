import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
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

noncomputable section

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

end

end MMNNTrain
