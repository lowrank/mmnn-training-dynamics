import MMNNTrain.Initialization.Compression.Taylor.InitializationTaylorSeriesMajorant
import MMNNTrain.Initialization.Compression.ComplexAnalytic.InitializationComplexCauchyEnvelope
import MMNNTrain.Initialization.Compression.ComplexAnalytic.InitializationComplexHiddenExtension
import Mathlib.Analysis.Complex.TaylorSeries

/-!
The entire complex continuation of an initialized hidden coordinate recovers
its real source-rescaled Taylor series.  The proof uses Mathlib's global
Taylor theorem for entire complex functions, then transfers the coefficients
through the real-axis derivative identification.
-/

namespace MMNNTrain

open Set

noncomputable section

/-- An entire complex extension supplies the Taylor-series premise used by
`InitializationTaylorSeriesMajorant` on the normalized source interval. -/
theorem hasRescaledTaylorExpansionOn_of_complex_entire
    {f : ℝ → ℝ} {F : ℂ → ℂ} (hF : Differentiable ℂ F)
    (hrestrict : ∀ t : ℝ, sourceTaylorRescaled f t = (F t).re) :
    HasRescaledTaylorExpansionOn f (Icc (0 : ℝ) 1) := by
  intro t ht
  have hreal : sourceTaylorRescaled f = fun t : ℝ => (F t).re := funext hrestrict
  have hderiv : ∀ m : ℕ,
      iteratedDerivWithin m (sourceTaylorRescaled f) (Icc (0 : ℝ) 1) 0 =
        (iteratedDeriv m F 0).re := by
    intro m
    rw [hreal, iteratedDerivWithin_eq_iteratedDeriv
      (uniqueDiffOn_Icc (by norm_num))
      (hF.contDiff.real_of_complex.contDiffAt) (by norm_num)]
    simpa using (iteratedDeriv_realPart_complex_restriction_eq hF m (0 : ℝ))
  rw [hrestrict]
  have hseries : HasSum (fun m : ℕ =>
      (m.factorial : ℂ)⁻¹ * iteratedDeriv m F 0 * (t : ℂ) ^ m) (F t) :=
    by
      simpa only [smul_eq_mul, sub_zero, mul_comm, mul_left_comm, mul_assoc] using
        (Complex.hasSum_taylorSeries_of_entire hF 0 t)
  rw [← (Complex.hasSum_re hseries).tsum_eq]
  apply tsum_congr
  intro m
  rw [sourceTaylorSeriesTerm, sourceTaylorCoefficient, hderiv]
  have hfac : (m.factorial : ℂ)⁻¹ = ((m.factorial : ℝ)⁻¹ : ℂ) := by
    simp
  rw [hfac]
  norm_cast
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, zero_mul,
    sub_zero]

/-- The complex entire continuation of an initialized hidden coordinate gives
the exact source-rescaled Taylor expansion on `[0,1]`. -/
theorem hasRescaledTaylorExpansionOn_hiddenCoordinate {n r : ℕ}
    (fixed : FixedParameters n r) (trainable : TrainableParameters n r) (i : Fin r) :
    HasRescaledTaylorExpansionOn (hiddenCoordinate fixed trainable i) (Icc (0 : ℝ) 1) :=
  hasRescaledTaylorExpansionOn_of_complex_entire
    (differentiable_sourceTaylorRescaledComplexHiddenCoordinate fixed trainable i)
    (sourceTaylorRescaledComplexHiddenCoordinate_restricts fixed trainable i)

end

end MMNNTrain
