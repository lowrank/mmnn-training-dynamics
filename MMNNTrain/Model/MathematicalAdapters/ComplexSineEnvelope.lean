import MMNNTrain.Initialization.Compression.ComplexAnalytic.InitializationComplexHiddenExtension

/-!
Elementary deterministic complex-sine envelopes used by the Cauchy route.

The sharp bound `‖sin z‖ ≤ exp |im z|` is obtained directly from Mathlib's
exponential definition of complex sine.  No stochastic assertion is made here.
-/

namespace MMNNTrain

open scoped BigOperators

noncomputable section

/-- Complex sine grows only exponentially in the imaginary direction. -/
theorem norm_complex_sin_le_exp_abs_im (z : ℂ) :
    ‖Complex.sin z‖ ≤ Real.exp |z.im| := by
  change ‖(Complex.exp (-z * Complex.I) - Complex.exp (z * Complex.I)) * Complex.I / 2‖ ≤
    Real.exp |z.im|
  have hneg : ‖Complex.exp (-z * Complex.I)‖ ≤ Real.exp |z.im| := by
    rw [Complex.norm_exp]
    apply Real.exp_le_exp.mpr
    simpa [Complex.mul_re] using le_abs_self z.im
  have hpos : ‖Complex.exp (z * Complex.I)‖ ≤ Real.exp |z.im| := by
    rw [Complex.norm_exp]
    apply Real.exp_le_exp.mpr
    simpa [Complex.mul_re] using neg_le_abs z.im
  calc
    ‖(Complex.exp (-z * Complex.I) - Complex.exp (z * Complex.I)) * Complex.I / 2‖ =
        ‖Complex.exp (-z * Complex.I) - Complex.exp (z * Complex.I)‖ / 2 := by
          rw [Complex.norm_div, norm_mul, Complex.norm_I]
          norm_num
    _ ≤ (‖Complex.exp (-z * Complex.I)‖ + ‖Complex.exp (z * Complex.I)‖) / 2 := by
      gcongr
      exact norm_sub_le _ _
    _ ≤ Real.exp |z.im| := by
      nlinarith

/-- A coarser radial form of the complex-sine envelope. -/
theorem norm_complex_sin_le_exp_norm (z : ℂ) :
    ‖Complex.sin z‖ ≤ Real.exp ‖z‖ :=
  (norm_complex_sin_le_exp_abs_im z).trans <|
    Real.exp_le_exp.mpr (Complex.abs_im_le_norm z)

/-- Triangle inequality plus the sharp complex-sine envelope for a finite linear combination. -/
theorem norm_sum_mul_complex_sin_le (s : Finset ι) (a z : ι → ℂ) :
    ‖∑ i ∈ s, a i * Complex.sin (z i)‖ ≤
      ∑ i ∈ s, ‖a i‖ * Real.exp |(z i).im| := by
  calc
    ‖∑ i ∈ s, a i * Complex.sin (z i)‖ ≤ ∑ i ∈ s, ‖a i * Complex.sin (z i)‖ :=
      norm_sum_le s _
    _ = ∑ i ∈ s, ‖a i‖ * ‖Complex.sin (z i)‖ := by simp_rw [norm_mul]
    _ ≤ ∑ i ∈ s, ‖a i‖ * Real.exp |(z i).im| := by
      apply Finset.sum_le_sum
      intro i hi
      exact mul_le_mul_of_nonneg_left (norm_complex_sin_le_exp_abs_im (z i)) (norm_nonneg _)

end

end MMNNTrain
