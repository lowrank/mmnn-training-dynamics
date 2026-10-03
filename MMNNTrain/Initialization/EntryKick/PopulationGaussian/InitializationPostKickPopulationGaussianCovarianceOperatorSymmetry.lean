import MMNNTrain.Initialization.EntryKick.PopulationGaussian.InitializationPostKickPopulationGaussianCovarianceOperator

/-!
# Symmetry of the post-kick population Gaussian covariance

The literal Gaussian kernel is symmetric in its two source variables.  This
module combines that identity with an explicit `L²`-dominated Fubini argument
to prove symmetry of the operator's real Hilbert-space bilinear form.
-/

namespace MMNNTrain

open MeasureTheory

noncomputable section

private abbrev sourceL2 := Lp ℝ 2 normalizedIntervalMeasure

private theorem measurable_postKickPopulationGaussianCovarianceKernel_symmetry
    {r : ℕ} (Theta : C(ℝ, Fin r → ℝ)) :
    Measurable (fun p : ℝ × ℝ ↦
      postKickPopulationGaussianCovarianceKernel r Theta p.1 p.2) := by
  unfold postKickPopulationGaussianCovarianceKernel postKickHiddenCurveChordSq
  have hsum : Continuous (fun p : ℝ × ℝ ↦
      ∑ i, (Theta p.1 i - Theta p.2 i) ^ 2) := by
    apply continuous_finsetSum
    intro i _
    exact (((continuous_apply i).comp (Theta.continuous.comp continuous_fst)).sub
      ((continuous_apply i).comp (Theta.continuous.comp continuous_snd))).pow 2
  exact ((Real.continuous_exp.comp (hsum.div_const (6 * (r : ℝ))).neg).div_const 2).measurable

private theorem integrable_postKickPopulationGaussianCovarianceKernel_mul_l2_mul_l2
    {r : ℕ} (hr : r ≠ 0) (Theta : C(ℝ, Fin r → ℝ)) (f g : sourceL2) :
    Integrable (fun p : ℝ × ℝ ↦
      postKickPopulationGaussianCovarianceKernel r Theta p.1 p.2 * f p.1 * g p.2)
      (normalizedIntervalMeasure.prod normalizedIntervalMeasure) := by
  let _ : IsFiniteMeasure normalizedIntervalMeasure := ⟨by
    rw [normalizedIntervalMeasure_univ]
    norm_num⟩
  have hfint : Integrable f normalizedIntervalMeasure :=
    (Lp.memLp f).integrable (by norm_num)
  have hgint : Integrable g normalizedIntervalMeasure :=
    (Lp.memLp g).integrable (by norm_num)
  have hdom : Integrable (fun p : ℝ × ℝ ↦ |f p.1| * |g p.2|)
      (normalizedIntervalMeasure.prod normalizedIntervalMeasure) :=
    hfint.norm.mul_prod hgint.norm
  apply Integrable.mono' hdom
  · exact (((measurable_postKickPopulationGaussianCovarianceKernel_symmetry Theta).mul
      ((Lp.stronglyMeasurable f).measurable.comp measurable_fst)).mul
      ((Lp.stronglyMeasurable g).measurable.comp measurable_snd)).aestronglyMeasurable
  · filter_upwards with p
    change |postKickPopulationGaussianCovarianceKernel r Theta p.1 p.2 * f p.1 * g p.2| ≤
      |f p.1| * |g p.2|
    rw [abs_mul, abs_mul]
    calc
      |postKickPopulationGaussianCovarianceKernel r Theta p.1 p.2| * |f p.1| * |g p.2| ≤
          (1 / 2 : ℝ) * |f p.1| * |g p.2| := by
        gcongr
        rw [abs_of_nonneg
          (postKickPopulationGaussianCovarianceKernel_nonneg r Theta p.1 p.2)]
        exact postKickPopulationGaussianCovarianceKernel_le_half hr Theta p.1 p.2
      _ ≤ |f p.1| * |g p.2| := by
        nlinarith [abs_nonneg (f p.1), abs_nonneg (g p.2)]

/-- The bilinear form of the literal post-kick Gaussian covariance is its
symmetric-kernel double integral. -/
theorem inner_postKickPopulationGaussianCovarianceOperator_eq_integral_kernel
    {r : ℕ} (hr : r ≠ 0) (Theta : C(ℝ, Fin r → ℝ)) (f g : sourceL2) :
    inner ℝ (postKickPopulationGaussianCovarianceOperator hr Theta f) g =
      ∫ x, ∫ y, postKickPopulationGaussianCovarianceKernel r Theta x y * f x * g y
        ∂normalizedIntervalMeasure ∂normalizedIntervalMeasure := by
  let _ : IsFiniteMeasure normalizedIntervalMeasure := ⟨by
    rw [normalizedIntervalMeasure_univ]
    norm_num⟩
  let F : ℝ × ℝ → ℝ := fun p ↦
    postKickPopulationGaussianCovarianceKernel r Theta p.1 p.2 * f p.1 * g p.2
  have hF : Integrable F
      (normalizedIntervalMeasure.prod normalizedIntervalMeasure) := by
    simpa only [F] using
      integrable_postKickPopulationGaussianCovarianceKernel_mul_l2_mul_l2 hr Theta f g
  rw [L2.inner_def]
  calc
    (∫ x, inner ℝ (postKickPopulationGaussianCovarianceOperator hr Theta f x) (g x)
        ∂normalizedIntervalMeasure) =
        ∫ x, postKickPopulationGaussianCovarianceL2Action hr Theta f x * g x
          ∂normalizedIntervalMeasure := by
      apply integral_congr_ae
      filter_upwards [postKickPopulationGaussianCovarianceOperator_coeFn_ae hr Theta f]
        with x hx
      rw [hx, Real.inner_apply]
    _ = ∫ x, ∫ y,
        postKickPopulationGaussianCovarianceKernel r Theta x y * f y * g x
          ∂normalizedIntervalMeasure ∂normalizedIntervalMeasure := by
      apply integral_congr_ae
      filter_upwards with x
      unfold postKickPopulationGaussianCovarianceL2Action
      rw [integral_mul_const]
    _ = ∫ x, ∫ y, F (y, x)
        ∂normalizedIntervalMeasure ∂normalizedIntervalMeasure := by
      apply integral_congr_ae
      filter_upwards with x
      apply integral_congr_ae
      filter_upwards with y
      dsimp only [F]
      rw [postKickPopulationGaussianCovarianceKernel_comm r Theta x y]
    _ = ∫ x, ∫ y, F (x, y)
        ∂normalizedIntervalMeasure ∂normalizedIntervalMeasure := by
      exact (integral_integral_swap hF).symm
    _ = ∫ x, ∫ y,
        postKickPopulationGaussianCovarianceKernel r Theta x y * f x * g y
          ∂normalizedIntervalMeasure ∂normalizedIntervalMeasure := by
      rfl

/-- The literal post-kick population Gaussian covariance has a symmetric
real Hilbert-space bilinear form, hence is self-adjoint at the form level. -/
theorem inner_postKickPopulationGaussianCovarianceOperator_comm
    {r : ℕ} (hr : r ≠ 0) (Theta : C(ℝ, Fin r → ℝ)) (f g : sourceL2) :
    inner ℝ (postKickPopulationGaussianCovarianceOperator hr Theta f) g =
      inner ℝ f (postKickPopulationGaussianCovarianceOperator hr Theta g) := by
  rw [inner_postKickPopulationGaussianCovarianceOperator_eq_integral_kernel hr Theta f g,
    real_inner_comm,
    inner_postKickPopulationGaussianCovarianceOperator_eq_integral_kernel hr Theta g f]
  let F : ℝ × ℝ → ℝ := fun p ↦
    postKickPopulationGaussianCovarianceKernel r Theta p.1 p.2 * f p.1 * g p.2
  have hF : Integrable F
      (normalizedIntervalMeasure.prod normalizedIntervalMeasure) := by
    simpa only [F] using
      integrable_postKickPopulationGaussianCovarianceKernel_mul_l2_mul_l2 hr Theta f g
  calc
    (∫ x, ∫ y, postKickPopulationGaussianCovarianceKernel r Theta x y * f x * g y
        ∂normalizedIntervalMeasure ∂normalizedIntervalMeasure) =
        ∫ x, ∫ y, F (x, y)
          ∂normalizedIntervalMeasure ∂normalizedIntervalMeasure := by rfl
    _ = ∫ x, ∫ y, F (y, x)
        ∂normalizedIntervalMeasure ∂normalizedIntervalMeasure :=
      integral_integral_swap hF
    _ = ∫ x, ∫ y,
        postKickPopulationGaussianCovarianceKernel r Theta x y * g x * f y
          ∂normalizedIntervalMeasure ∂normalizedIntervalMeasure := by
      apply integral_congr_ae
      filter_upwards with x
      apply integral_congr_ae
      filter_upwards with y
      dsimp only [F]
      rw [postKickPopulationGaussianCovarianceKernel_comm r Theta y x]
      ring

end

end MMNNTrain
