import MMNNTrain.Initialization.EntryKick.PopulationGaussian.InitializationPostKickPopulationGaussianCovarianceOperatorSymmetry
import MMNNTrain.Model.Operators.IntegralRowSourceL2Kernel

/-!
# Positivity of the post-kick population Gaussian covariance

The Gaussian chord kernel is represented by the covariance of one literal
initialized sine row.  Fubini therefore writes its quadratic form as the
average of a square, proving positive semidefiniteness without confusing
pointwise kernel nonnegativity with operator positivity.
-/

namespace MMNNTrain

open MeasureTheory ProbabilityTheory

noncomputable section

private abbrev sourceL2 := Lp ℝ 2 normalizedIntervalMeasure

/-- The quadratic form of the literal Gaussian population covariance is the
average square of its one-row sine coefficient. -/
theorem inner_postKickPopulationGaussianCovarianceOperator_eq_integral_sq
    {r : ℕ} (hr : r ≠ 0) (Theta : C(ℝ, Fin r → ℝ)) (f : sourceL2) :
    inner ℝ (postKickPopulationGaussianCovarianceOperator hr Theta f) f =
      ∫ p, (∫ x, Real.sin (p.1 + ∑ i, p.2 i * Theta x i) * f x
        ∂normalizedIntervalMeasure) ^ 2
        ∂((initializationProbabilitySpace 1 r :
          Measure (InitializationCoordinate 1 r → ℝ)).map
            (initializationOuterFeatureRowPair 1 r (0 : Fin 1))) := by
  let ν : Measure (ℝ × (Fin r → ℝ)) :=
    (initializationProbabilitySpace 1 r :
      Measure (InitializationCoordinate 1 r → ℝ)).map
        (initializationOuterFeatureRowPair 1 r (0 : Fin 1))
  let u : (ℝ × (Fin r → ℝ)) → ℝ → ℝ := fun p x ↦
    Real.sin (p.1 + ∑ i, p.2 i * Theta x i)
  let _ : IsProbabilityMeasure ν := by
    dsimp only [ν]
    exact Measure.isProbabilityMeasure_map
      ((measurable_pi_apply _).prodMk
        (measurable_pi_lambda _ fun _ ↦ measurable_pi_apply _)).aemeasurable
  have hu : Measurable (fun q : (ℝ × (Fin r → ℝ)) × ℝ ↦ u q.1 q.2) := by
    dsimp only [u]
    apply Real.continuous_sin.measurable.comp
    apply (measurable_fst.comp measurable_fst).add
    apply Finset.measurable_sum
    intro i _
    exact ((measurable_pi_apply i).comp (measurable_snd.comp measurable_fst)).mul
      (((continuous_apply i).comp Theta.continuous).measurable.comp measurable_snd)
  have hcov (x y : ℝ) :
      (∫ p, u p x * u p y ∂ν) =
        postKickPopulationGaussianCovarianceKernel r Theta x y := by
    simpa only [ν, u] using
      (integral_outerFeatureRowPair_sine_hiddenCurve_eq_postKickPopulationKernel
        (n := 1) hr (0 : Fin 1) Theta x y)
  have hrow := integral_rowSourceL2Coefficient_mul_l2Coefficient_eq_kernel
    ν u (postKickPopulationGaussianCovarianceKernel r Theta) hu
    (fun p x ↦ Real.abs_sin_le_one _) hcov f f
  rw [inner_postKickPopulationGaussianCovarianceOperator_eq_integral_kernel hr Theta f f]
  calc
    (∫ x, ∫ y, postKickPopulationGaussianCovarianceKernel r Theta x y * f x * f y
        ∂normalizedIntervalMeasure ∂normalizedIntervalMeasure) =
        ∫ p, (∫ x, u p x * f x ∂normalizedIntervalMeasure) *
          (∫ y, u p y * f y ∂normalizedIntervalMeasure) ∂ν := hrow.symm
    _ = ∫ p, (∫ x, Real.sin (p.1 + ∑ i, p.2 i * Theta x i) * f x
        ∂normalizedIntervalMeasure) ^ 2 ∂ν := by
      apply integral_congr_ae
      filter_upwards with p
      dsimp only [u]
      ring
    _ = _ := by rfl

/-- The literal population Gaussian covariance operator is positive
semidefinite on normalized source `L²`. -/
theorem inner_postKickPopulationGaussianCovarianceOperator_nonneg
    {r : ℕ} (hr : r ≠ 0) (Theta : C(ℝ, Fin r → ℝ)) (f : sourceL2) :
    0 ≤ inner ℝ (postKickPopulationGaussianCovarianceOperator hr Theta f) f := by
  rw [inner_postKickPopulationGaussianCovarianceOperator_eq_integral_sq hr Theta f]
  apply integral_nonneg
  intro p
  exact sq_nonneg _

end

end MMNNTrain
