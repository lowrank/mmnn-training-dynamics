import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Tactic

/-!
Exact unconditional one-dimensional Gaussian phase moments used by the MMNN
feature calculations.  These are identities under an explicitly specified
`gaussianReal` law only; they make no claim about conditional or adaptive
independence.
-/

namespace MMNNTrain

open MeasureTheory ProbabilityTheory

noncomputable section

private theorem integrable_cos_mul_gaussianReal_zero (v : NNReal) (t : ℝ) :
    Integrable (fun x : ℝ => Real.cos (t * x)) (gaussianReal 0 v) := by
  apply Integrable.of_bound (by fun_prop) 1
  filter_upwards with x
  simpa only [Real.norm_eq_abs] using Real.abs_cos_le_one (t * x)

private theorem integrable_sin_mul_gaussianReal_zero (v : NNReal) (t : ℝ) :
    Integrable (fun x : ℝ => Real.sin (t * x)) (gaussianReal 0 v) := by
  apply Integrable.of_bound (by fun_prop) 1
  filter_upwards with x
  simpa only [Real.norm_eq_abs] using Real.abs_sin_le_one (t * x)

/-- The cosine characteristic moment of a centered real Gaussian. -/
theorem integral_cos_mul_gaussianReal_zero (v : NNReal) (t : ℝ) :
    ∫ x, Real.cos (t * x) ∂gaussianReal 0 v =
      Real.exp (-((v : ℝ) * t ^ 2 / 2)) := by
  have h_integrable : Integrable (fun x : ℝ => Complex.exp (t * x * Complex.I))
      (gaussianReal 0 v) := by
    apply Integrable.of_bound (by fun_prop) 1
    filter_upwards with x
    exact le_of_eq (by simpa using Complex.norm_exp_ofReal_mul_I (t * x))
  have hchar := charFun_gaussianReal (μ := 0) (v := v) t
  rw [charFun_apply_real] at hchar
  have hre := congrArg Complex.re hchar
  calc
    ∫ x, Real.cos (t * x) ∂gaussianReal 0 v =
        ∫ x, (Complex.exp (t * x * Complex.I)).re ∂gaussianReal 0 v := by
          apply integral_congr_ae
          filter_upwards with x
          convert (Complex.exp_ofReal_mul_I_re (t * x)).symm using 1
          all_goals push_cast
          all_goals rfl
    _ = (∫ x, Complex.exp (t * x * Complex.I) ∂gaussianReal 0 v).re :=
      integral_re h_integrable
    _ = (Complex.exp (t * (0 : ℝ) * Complex.I - v * t ^ 2 / 2)).re := hre
    _ = Real.exp (-((v : ℝ) * t ^ 2 / 2)) := by
      convert Complex.exp_ofReal_re (-((v : ℝ) * t ^ 2 / 2)) using 1
      all_goals push_cast
      all_goals ring_nf

/-- The sine characteristic moment of a centered real Gaussian vanishes. -/
theorem integral_sin_mul_gaussianReal_zero (v : NNReal) (t : ℝ) :
    ∫ x, Real.sin (t * x) ∂gaussianReal 0 v = 0 := by
  have h_integrable : Integrable (fun x : ℝ => Complex.exp (t * x * Complex.I))
      (gaussianReal 0 v) := by
    apply Integrable.of_bound (by fun_prop) 1
    filter_upwards with x
    exact le_of_eq (by simpa using Complex.norm_exp_ofReal_mul_I (t * x))
  have hchar := charFun_gaussianReal (μ := 0) (v := v) t
  rw [charFun_apply_real] at hchar
  have him := congrArg Complex.im hchar
  calc
    ∫ x, Real.sin (t * x) ∂gaussianReal 0 v =
        ∫ x, (Complex.exp (t * x * Complex.I)).im ∂gaussianReal 0 v := by
          apply integral_congr_ae
          filter_upwards with x
          convert (Complex.exp_ofReal_mul_I_im (t * x)).symm using 1
          all_goals push_cast
          all_goals rfl
    _ = (∫ x, Complex.exp (t * x * Complex.I) ∂gaussianReal 0 v).im :=
      integral_im h_integrable
    _ = (Complex.exp (t * (0 : ℝ) * Complex.I - v * t ^ 2 / 2)).im := him
    _ = 0 := by
      convert Complex.exp_ofReal_im (-((v : ℝ) * t ^ 2 / 2)) using 1
      all_goals push_cast
      all_goals ring_nf

/-- The frequency-weighted sine moment of a centered real Gaussian. -/
theorem integral_x_mul_sin_mul_gaussianReal_zero (v : NNReal) (t : ℝ) :
    ∫ x, x * Real.sin (t * x) ∂gaussianReal 0 v =
      (v : ℝ) * t * Real.exp (-((v : ℝ) * t ^ 2 / 2)) := by
  let z : ℂ := t * Complex.I
  have hz : z.re ∈ interior (integrableExpSet id (gaussianReal 0 v)) := by
    simp [z]
  have hderiv := hasDerivAt_complexMGF (X := id) (μ := gaussianReal 0 v)
    (z := z) hz
  have h_integrable :
      Integrable (fun x : ℝ => (x : ℂ) * Complex.exp (z * x))
        (gaussianReal 0 v) := by
    simpa [id_eq, one_pow] using
      (integrable_pow_mul_cexp_of_re_mem_interior_integrableExpSet
        (X := id) (μ := gaussianReal 0 v) hz 1)
  have hfun : complexMGF id (gaussianReal 0 v) =
      fun w : ℂ => Complex.exp ((v : ℂ) * w ^ 2 / 2) := by
    funext w
    simpa using (complexMGF_id_gaussianReal (μ := 0) (v := v) w)
  have hpoly : HasDerivAt (fun w : ℂ => (v : ℂ) * w ^ 2 / 2)
      ((v : ℂ) * z) z := by
    have hpow : HasDerivAt (fun w : ℂ => (v : ℂ) * w ^ 2)
        ((v : ℂ) * (2 * z)) z := by
      simpa using (hasDerivAt_pow 2 z).const_mul (v : ℂ)
    have hquot := hpow.div_const 2
    have hderiv : ((v : ℂ) * (2 * z)) / 2 = (v : ℂ) * z := by ring
    rw [hderiv] at hquot
    exact hquot
  have hexp : HasDerivAt (fun w : ℂ => Complex.exp ((v : ℂ) * w ^ 2 / 2))
      ((v : ℂ) * z * Complex.exp ((v : ℂ) * z ^ 2 / 2)) z := by
    simpa only [mul_comm] using hpoly.cexp
  have hderiv_formula : HasDerivAt (complexMGF id (gaussianReal 0 v))
      ((v : ℂ) * z * Complex.exp ((v : ℂ) * z ^ 2 / 2)) z := by
    rw [hfun]
    exact hexp
  have hcomplex :
      (∫ x, (x : ℂ) * Complex.exp (z * x) ∂gaussianReal 0 v) =
        (v : ℂ) * z * Complex.exp ((v : ℂ) * z ^ 2 / 2) := by
    calc
      _ = deriv (complexMGF id (gaussianReal 0 v)) z := hderiv.deriv.symm
      _ = _ := hderiv_formula.deriv
  have him :
      (∫ x, (x : ℂ) * Complex.exp (z * x) ∂gaussianReal 0 v).im =
        ∫ x, x * Real.sin (t * x) ∂gaussianReal 0 v := by
    calc
      (∫ x, (x : ℂ) * Complex.exp (z * x) ∂gaussianReal 0 v).im =
          ∫ x, Complex.im ((x : ℂ) * Complex.exp (z * x)) ∂gaussianReal 0 v :=
        (integral_im h_integrable).symm
      _ = ∫ x, x * Real.sin (t * x) ∂gaussianReal 0 v := by
        apply integral_congr_ae
        filter_upwards with x
        rw [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
        have hx : z * (x : ℝ) = (t * x : ℝ) * Complex.I := by
          simp [z]
          ring
        rw [hx, Complex.exp_ofReal_mul_I_im]
  have harg : (v : ℂ) * z ^ 2 / 2 = (-(v : ℝ) * t ^ 2 / 2 : ℝ) := by
    simp [z]
    rw [mul_pow]
    rw [Complex.I_sq]
    ring
  have him_formula :
      ((v : ℂ) * z * Complex.exp ((v : ℂ) * z ^ 2 / 2)).im =
        (v : ℝ) * t * Real.exp (-((v : ℝ) * t ^ 2 / 2)) := by
    rw [harg]
    rw [Complex.mul_im]
    simp only [Complex.exp_ofReal_im, Complex.exp_ofReal_re, mul_zero, zero_add]
    have hlinear : ((v : ℂ) * z).im = (v : ℝ) * t := by
      simp [z, Complex.mul_im]
    rw [hlinear]
    ring
  calc
    ∫ x, x * Real.sin (t * x) ∂gaussianReal 0 v =
        (∫ x, (x : ℂ) * Complex.exp (z * x) ∂gaussianReal 0 v).im := him.symm
    _ = (v : ℝ) * t * Real.exp (-((v : ℝ) * t ^ 2 / 2)) := by
      rw [hcomplex]
      exact him_formula

/-- A centered Gaussian damps the cosine mode of frequency `t` by its
characteristic factor. -/
theorem integral_cos_add_mul_gaussianReal_zero (v : NNReal) (a t : ℝ) :
    ∫ x, Real.cos (a + t * x) ∂gaussianReal 0 v =
      Real.exp (-((v : ℝ) * t ^ 2 / 2)) * Real.cos a := by
  have hcos := integrable_cos_mul_gaussianReal_zero v t
  have hsin := integrable_sin_mul_gaussianReal_zero v t
  calc
    ∫ x, Real.cos (a + t * x) ∂gaussianReal 0 v =
        ∫ x, Real.cos a * Real.cos (t * x) - Real.sin a * Real.sin (t * x)
          ∂gaussianReal 0 v := by
            apply integral_congr_ae
            filter_upwards with x
            rw [Real.cos_add]
    _ = Real.cos a * (∫ x, Real.cos (t * x) ∂gaussianReal 0 v) -
        Real.sin a * (∫ x, Real.sin (t * x) ∂gaussianReal 0 v) := by
          rw [integral_sub (hcos.const_mul _) (hsin.const_mul _), integral_const_mul,
            integral_const_mul]
    _ = Real.exp (-((v : ℝ) * t ^ 2 / 2)) * Real.cos a := by
      rw [integral_cos_mul_gaussianReal_zero, integral_sin_mul_gaussianReal_zero]
      ring

/-- Exact shared-phase correlation of two sine features under a centered
one-dimensional Gaussian. -/
theorem integral_sin_add_mul_sin_add_gaussianReal_zero (v : NNReal) (a b : ℝ) :
    ∫ x, Real.sin (a + x) * Real.sin (b + x) ∂gaussianReal 0 v =
      (Real.cos (a - b) - Real.exp (-2 * (v : ℝ)) * Real.cos (a + b)) / 2 := by
  have hshift : Integrable (fun x : ℝ => Real.cos (a + b + 2 * x))
      (gaussianReal 0 v) := by
    apply Integrable.of_bound (by fun_prop) 1
    filter_upwards with x
    simpa only [Real.norm_eq_abs] using Real.abs_cos_le_one (a + b + 2 * x)
  have hpoint (x : ℝ) :
      Real.sin (a + x) * Real.sin (b + x) =
        (Real.cos (a - b) - Real.cos (a + b + 2 * x)) / 2 := by
    calc
      Real.sin (a + x) * Real.sin (b + x) =
          (2 * Real.sin (a + x) * Real.sin (b + x)) / 2 := by ring
      _ = (Real.cos ((a + x) - (b + x)) - Real.cos ((a + x) + (b + x))) / 2 := by
        rw [Real.two_mul_sin_mul_sin]
      _ = (Real.cos (a - b) - Real.cos (a + b + 2 * x)) / 2 := by
        have hsub : (a + x) - (b + x) = a - b := by ring
        have hadd : (a + x) + (b + x) = a + b + 2 * x := by ring
        rw [hsub, hadd]
  calc
    ∫ x, Real.sin (a + x) * Real.sin (b + x) ∂gaussianReal 0 v =
        ∫ x, (Real.cos (a - b) - Real.cos (a + b + 2 * x)) / 2
          ∂gaussianReal 0 v := by
            apply integral_congr_ae
            filter_upwards with x
            exact hpoint x
    _ = ((∫ x, Real.cos (a - b) ∂gaussianReal 0 v) -
        ∫ x, Real.cos (a + b + 2 * x) ∂gaussianReal 0 v) / 2 := by
          rw [integral_div, integral_sub (integrable_const _) hshift]
    _ = (Real.cos (a - b) -
        Real.exp (-((v : ℝ) * (2 : ℝ) ^ 2 / 2)) * Real.cos (a + b)) / 2 := by
          rw [integral_const, integral_cos_add_mul_gaussianReal_zero]
          simp
    _ = (Real.cos (a - b) - Real.exp (-2 * (v : ℝ)) * Real.cos (a + b)) / 2 := by
      have hexponent : -((v : ℝ) * (2 : ℝ) ^ 2 / 2) = -2 * (v : ℝ) := by ring
      rw [hexponent]

end

end MMNNTrain
