import MMNNTrain.Initialization.Compression.ComplexAnalytic.InitializationComplexOuterEnvelope
import Mathlib.Analysis.Calculus.MeanValue

/-!
Deterministic complex-disk moduli for the fixed inner sine features.

The complex mean-value inequality turns the pointwise cosine envelope into a
Lipschitz estimate on a closed disk.  This is the analytic input required by
the finite-mesh hidden-coordinate transfer; it contains no initialization or
probability statement.
-/

namespace MMNNTrain

noncomputable section

/-- On a complex disk centred at zero, a fixed inner sine feature has the
explicit Lipschitz constant `Ω * exp (Ω * R)` when the corresponding frequency
is bounded by `Ω`. -/
theorem norm_complexInnerFeature_sub_le_of_norm_le_of_abs_innerFrequency_le
    {n r : ℕ} (fixed : FixedParameters n r) (j : Fin n) (ζ ξ : ℂ)
    {R Ω : ℝ} (hΩ : 0 ≤ Ω) (hζ : ‖ζ‖ ≤ R) (hξ : ‖ξ‖ ≤ R)
    (hfrequency : |fixed.innerFrequency j| ≤ Ω) :
    ‖complexInnerFeature fixed j ζ - complexInnerFeature fixed j ξ‖ ≤
      (Ω * Real.exp (Ω * R)) * ‖ζ - ξ‖ := by
  let f : ℂ → ℂ := fun w =>
    Complex.sin ((fixed.innerFrequency j : ℂ) * w + fixed.innerPhase j)
  have hdiff : ∀ w ∈ Metric.closedBall (0 : ℂ) R, DifferentiableAt ℂ f w := by
    intro w _
    dsimp [f]
    fun_prop
  have hderiv : ∀ w ∈ Metric.closedBall (0 : ℂ) R,
      HasDerivAt f ((fixed.innerFrequency j : ℂ) *
        Complex.cos ((fixed.innerFrequency j : ℂ) * w + fixed.innerPhase j)) w := by
    intro w _
    dsimp [f]
    have hlinear : HasDerivAt (fun x : ℂ =>
        (fixed.innerFrequency j : ℂ) * x + fixed.innerPhase j)
        (fixed.innerFrequency j : ℂ) w := by
      exact (hasDerivAt_const_mul (fixed.innerFrequency j : ℂ)).add_const
        (fixed.innerPhase j : ℂ)
    simpa [Function.comp_def, mul_comm] using
      (Complex.hasDerivAt_sin
        ((fixed.innerFrequency j : ℂ) * w + fixed.innerPhase j)).comp w hlinear
  have hderiv_bound : ∀ w ∈ Metric.closedBall (0 : ℂ) R,
      ‖fderiv ℂ f w‖ ≤ Ω * Real.exp (Ω * R) := by
    intro w hw
    have hw_norm : ‖w‖ ≤ R := by
      simpa [Metric.mem_closedBall, dist_zero_right] using hw
    have him : |fixed.innerFrequency j * w.im| ≤ Ω * R := by
      calc
        |fixed.innerFrequency j * w.im| = |fixed.innerFrequency j| * |w.im| := abs_mul _ _
        _ ≤ Ω * R := mul_le_mul hfrequency
          (le_trans (Complex.abs_im_le_norm w) hw_norm) (abs_nonneg _) hΩ
    have hcos : ‖Complex.cos ((fixed.innerFrequency j : ℂ) * w + fixed.innerPhase j)‖ ≤
        Real.exp (Ω * R) := by
      calc
        ‖Complex.cos ((fixed.innerFrequency j : ℂ) * w + fixed.innerPhase j)‖ ≤
            Real.exp |((fixed.innerFrequency j : ℂ) * w + fixed.innerPhase j).im| :=
          norm_complex_cos_le_exp_abs_im _
        _ = Real.exp |fixed.innerFrequency j * w.im| := by simp [Complex.mul_im]
        _ ≤ Real.exp (Ω * R) := Real.exp_le_exp.mpr him
    rw [← norm_deriv_eq_norm_fderiv, (hderiv w hw).deriv]
    calc
      ‖(fixed.innerFrequency j : ℂ) *
          Complex.cos ((fixed.innerFrequency j : ℂ) * w + fixed.innerPhase j)‖ =
          |fixed.innerFrequency j| *
            ‖Complex.cos ((fixed.innerFrequency j : ℂ) * w + fixed.innerPhase j)‖ := by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      _ ≤ Ω * Real.exp (Ω * R) :=
        mul_le_mul hfrequency hcos (norm_nonneg _) hΩ
  have hξ_ball : ξ ∈ Metric.closedBall (0 : ℂ) R := by
    simpa [Metric.mem_closedBall, dist_zero_right] using hξ
  have hζ_ball : ζ ∈ Metric.closedBall (0 : ℂ) R := by
    simpa [Metric.mem_closedBall, dist_zero_right] using hζ
  have hmean : ‖f ζ - f ξ‖ ≤ (Ω * Real.exp (Ω * R)) * ‖ζ - ξ‖ :=
    (convex_closedBall (0 : ℂ) R).norm_image_sub_le_of_norm_fderiv_le
      hdiff hderiv_bound hξ_ball hζ_ball
  simpa [f, complexInnerFeature] using hmean

end

end MMNNTrain
