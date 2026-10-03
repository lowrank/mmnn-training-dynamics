import MMNNTrain.Initialization.Compression.Taylor.InitializationGeometricTaylorH10Tail
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.RealDeriv

/-!
Complex Cauchy estimates for the direct source-Taylor route.

This file contains no random-MMNN assertion.  It transports Mathlib's
`Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le` through the
real-axis restriction of an entire complex function, giving exactly the
geometric envelope consumed by `InitializationGeometricTaylorH10Tail`.
-/

namespace MMNNTrain

open MeasureTheory Set Metric

noncomputable section

/-- Along the real axis, iterated real derivatives of an entire complex
function agree with its complex iterated derivatives. -/
theorem iteratedDeriv_complex_restriction_eq
    {F : ℂ → ℂ} (hF : Differentiable ℂ F) (ell : ℕ) (x : ℝ) :
    iteratedDeriv ell (fun t : ℝ => F t) x = iteratedDeriv ell F x := by
  induction ell generalizing x with
  | zero => simp
  | succ ell ih =>
    rw [iteratedDeriv_succ]
    have heq : iteratedDeriv ell (fun t : ℝ => F t) =
        fun t : ℝ => iteratedDeriv ell F t := funext (ih)
    rw [heq]
    have hdiff : Differentiable ℂ (iteratedDeriv ell F) := fun z =>
      by simpa only [iteratedDeriv_eq_iterate] using
        ((hF.analyticAt z).iterated_deriv ell).differentiableAt
    simpa only [iteratedDeriv_succ] using
      ((hdiff (x : ℂ)).hasDerivAt.comp_ofReal).deriv

/-- Taking real parts commutes with iterated derivatives on the real-axis
restriction of an entire complex function. -/
theorem iteratedDeriv_realPart_complex_restriction_eq
    {F : ℂ → ℂ} (hF : Differentiable ℂ F) (ell : ℕ) (x : ℝ) :
    iteratedDeriv ell (fun t : ℝ => (F t).re) x = (iteratedDeriv ell F x).re := by
  induction ell generalizing x with
  | zero => simp
  | succ ell ih =>
    rw [iteratedDeriv_succ]
    have heq : iteratedDeriv ell (fun t : ℝ => (F t).re) =
        fun t : ℝ => (iteratedDeriv ell F t).re := funext (ih)
    rw [heq]
    have hdiff : Differentiable ℂ (iteratedDeriv ell F) := fun z =>
      by simpa only [iteratedDeriv_eq_iterate] using
        ((hF.analyticAt z).iterated_deriv ell).differentiableAt
    simpa only [iteratedDeriv_succ] using
      ((hdiff (x : ℂ)).hasDerivAt.real_of_complex).deriv

/-- A uniform Cauchy circle bound around each point of the real source
interval gives the geometric derivative envelope used by the direct-Taylor
tail.  This is a deterministic complex-analysis theorem: its hypotheses do
not assert anything about the random MMNN parameters. -/
theorem hasRescaledCauchyTaylorCoefficientEnvelope_of_complex
    {f : ℝ → ℝ} {F : ℂ → ℂ} (hF : Differentiable ℂ F)
    (hrestrict : ∀ t : ℝ, sourceTaylorRescaled f t = (F t).re)
    {A R : ℝ} (hR : 0 < R)
    (hbound : ∀ y : ℝ, y ∈ Icc (0 : ℝ) 1 →
      ∀ z ∈ sphere (y : ℂ) R, ‖F z‖ ≤ A) :
    HasRescaledCauchyTaylorCoefficientEnvelope f A R⁻¹ := by
  intro ell y hy
  have hreal : sourceTaylorRescaled f = fun t : ℝ => (F t).re := funext hrestrict
  have hcont : ContDiff ℝ ell (fun t : ℝ => (F t).re) :=
    hF.contDiff.real_of_complex
  rw [hreal, iteratedDerivWithin_eq_iteratedDeriv
    (uniqueDiffOn_Icc (by norm_num)) hcont.contDiffAt hy,
    iteratedDeriv_realPart_complex_restriction_eq hF]
  calc
    ‖(iteratedDeriv ell F (y : ℂ)).re‖ ≤ ‖iteratedDeriv ell F (y : ℂ)‖ := by
      simpa only [Real.norm_eq_abs] using Complex.abs_re_le_norm (iteratedDeriv ell F (y : ℂ))
    _ ≤ ell.factorial * A / R ^ ell :=
      Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le ell hR
        hF.diffContOnCl (hbound y hy)
    _ = A * ell.factorial * R⁻¹ ^ ell := by
      rw [div_eq_mul_inv, ← inv_pow]
      ring

end

end MMNNTrain
