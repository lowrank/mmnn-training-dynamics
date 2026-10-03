import MMNNTrain.Initialization.EntryKick.PopulationGaussian.InitializationPostKickPopulationGaussianCovarianceParametrix

/-!
# The post-kick population Gaussian covariance as an `L²` operator

For a positive hidden rank and a continuous hidden curve, the exact Gaussian
population kernel defines a continuous linear operator on normalized source
`L²`.  Its norm is at most `1/2`, reflecting the full-period phase average.
-/

namespace MMNNTrain

open MeasureTheory Set

noncomputable section

private instance : IsFiniteMeasure normalizedIntervalMeasure := ⟨by
  rw [normalizedIntervalMeasure_univ]
  norm_num⟩

private abbrev sourceL2 := Lp ℝ 2 normalizedIntervalMeasure

private theorem continuous_postKickPopulationGaussianCovarianceKernel
    {r : ℕ} (Theta : C(ℝ, Fin r → ℝ)) :
    Continuous (fun p : ℝ × ℝ ↦
      postKickPopulationGaussianCovarianceKernel r Theta p.1 p.2) := by
  unfold postKickPopulationGaussianCovarianceKernel postKickHiddenCurveChordSq
  have hsum : Continuous (fun p : ℝ × ℝ ↦
      ∑ i, (Theta p.1 i - Theta p.2 i) ^ 2) := by
    apply continuous_finsetSum
    intro i _
    exact (((continuous_apply i).comp (Theta.continuous.comp continuous_fst)).sub
      ((continuous_apply i).comp (Theta.continuous.comp continuous_snd))).pow 2
  exact (Real.continuous_exp.comp (hsum.div_const (6 * (r : ℝ))).neg).div_const 2

private def postKickPopulationGaussianCovarianceKernelSection
    (r : ℕ) (Theta : C(ℝ, Fin r → ℝ)) (x y : ℝ) : ℝ :=
  postKickPopulationGaussianCovarianceKernel r Theta x y

private theorem postKickPopulationGaussianCovarianceKernelSection_memLpTwo
    {r : ℕ} (hr : r ≠ 0) (Theta : C(ℝ, Fin r → ℝ)) (x : ℝ) :
    MemLp (postKickPopulationGaussianCovarianceKernelSection r Theta x) 2
      normalizedIntervalMeasure := by
  rw [memLp_two_iff_integrable_sq]
  · apply Integrable.of_bound
      (((continuous_postKickPopulationGaussianCovarianceKernel Theta).measurable.comp
        (measurable_const.prodMk measurable_id)).pow_const 2
        |>.aestronglyMeasurable) (1 / 4)
    filter_upwards with y
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    change postKickPopulationGaussianCovarianceKernel r Theta x y ^ 2 ≤ 1 / 4
    nlinarith
      [postKickPopulationGaussianCovarianceKernel_nonneg r Theta x y,
       postKickPopulationGaussianCovarianceKernel_le_half hr Theta x y]
  · exact ((continuous_postKickPopulationGaussianCovarianceKernel Theta).measurable.comp
      (measurable_const.prodMk measurable_id)).aestronglyMeasurable

private def postKickPopulationGaussianCovarianceKernelSectionL2
    {r : ℕ} (hr : r ≠ 0) (Theta : C(ℝ, Fin r → ℝ)) (x : ℝ) : sourceL2 :=
  (postKickPopulationGaussianCovarianceKernelSection_memLpTwo hr Theta x).toLp
    (postKickPopulationGaussianCovarianceKernelSection r Theta x)

private theorem postKickPopulationGaussianCovarianceKernelSectionL2_coeFn_ae
    {r : ℕ} (hr : r ≠ 0) (Theta : C(ℝ, Fin r → ℝ)) (x : ℝ) :
    postKickPopulationGaussianCovarianceKernelSectionL2 hr Theta x =ᵐ[
      normalizedIntervalMeasure]
        postKickPopulationGaussianCovarianceKernelSection r Theta x :=
  (postKickPopulationGaussianCovarianceKernelSection_memLpTwo hr Theta x).coeFn_toLp

private theorem norm_postKickPopulationGaussianCovarianceKernelSectionL2_le_half
    {r : ℕ} (hr : r ≠ 0) (Theta : C(ℝ, Fin r → ℝ)) (x : ℝ) :
    ‖postKickPopulationGaussianCovarianceKernelSectionL2 hr Theta x‖ ≤ 1 / 2 := by
  have hsq : ‖postKickPopulationGaussianCovarianceKernelSectionL2 hr Theta x‖ ^ 2 ≤
      (1 / 2 : ℝ) ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    calc
      (∫ y, inner ℝ (postKickPopulationGaussianCovarianceKernelSectionL2 hr Theta x y)
          (postKickPopulationGaussianCovarianceKernelSectionL2 hr Theta x y)
          ∂normalizedIntervalMeasure) =
          ∫ y, postKickPopulationGaussianCovarianceKernelSection r Theta x y ^ 2
            ∂normalizedIntervalMeasure := by
        apply integral_congr_ae
        filter_upwards
          [postKickPopulationGaussianCovarianceKernelSectionL2_coeFn_ae hr Theta x]
            with y hy
        rw [hy, Real.inner_apply]
        ring
      _ ≤ ∫ _y, (1 / 4 : ℝ) ∂normalizedIntervalMeasure := by
        apply integral_mono_ae
        · exact (postKickPopulationGaussianCovarianceKernelSection_memLpTwo
            hr Theta x).integrable_sq
        · exact integrable_const _
        · filter_upwards with y
          change postKickPopulationGaussianCovarianceKernel r Theta x y ^ 2 ≤ 1 / 4
          nlinarith
            [postKickPopulationGaussianCovarianceKernel_nonneg r Theta x y,
             postKickPopulationGaussianCovarianceKernel_le_half hr Theta x y]
      _ = (1 / 2 : ℝ) ^ 2 := by
        rw [integral_const]
        change (normalizedIntervalMeasure Set.univ).toReal * (1 / 4 : ℝ) =
          (1 / 2 : ℝ) ^ 2
        rw [normalizedIntervalMeasure_univ]
        norm_num
  exact (sq_le_sq₀ (norm_nonneg _) (by norm_num)).mp hsq

/-- Pointwise integral action of the post-kick population covariance. -/
def postKickPopulationGaussianCovarianceL2Action
    {r : ℕ} (_hr : r ≠ 0) (Theta : C(ℝ, Fin r → ℝ))
    (f : sourceL2) (x : ℝ) : ℝ :=
  ∫ y, postKickPopulationGaussianCovarianceKernel r Theta x y * f y
    ∂normalizedIntervalMeasure

private theorem postKickPopulationGaussianCovarianceL2Action_eq_inner
    {r : ℕ} (hr : r ≠ 0) (Theta : C(ℝ, Fin r → ℝ))
    (f : sourceL2) (x : ℝ) :
    postKickPopulationGaussianCovarianceL2Action hr Theta f x =
      inner ℝ (postKickPopulationGaussianCovarianceKernelSectionL2 hr Theta x) f := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards
    [postKickPopulationGaussianCovarianceKernelSectionL2_coeFn_ae hr Theta x]
      with y hy
  rw [hy, Real.inner_apply]
  rfl

private theorem postKickPopulationGaussianCovarianceL2Action_aestronglyMeasurable
    {r : ℕ} (hr : r ≠ 0) (Theta : C(ℝ, Fin r → ℝ)) (f : sourceL2) :
    AEStronglyMeasurable (postKickPopulationGaussianCovarianceL2Action hr Theta f)
      normalizedIntervalMeasure := by
  let F : ℝ × ℝ → ℝ := fun p ↦
    postKickPopulationGaussianCovarianceKernel r Theta p.1 p.2 * f p.2
  have hF : AEStronglyMeasurable F
      (normalizedIntervalMeasure.prod normalizedIntervalMeasure) := by
    exact ((continuous_postKickPopulationGaussianCovarianceKernel Theta).measurable
      |>.aestronglyMeasurable).mul ((Lp.memLp f).1.comp_snd)
  change AEStronglyMeasurable (fun x ↦ ∫ y,
    postKickPopulationGaussianCovarianceKernel r Theta x y * f y
      ∂normalizedIntervalMeasure) normalizedIntervalMeasure
  exact hF.integral_prod_right'

private theorem abs_postKickPopulationGaussianCovarianceL2Action_le
    {r : ℕ} (hr : r ≠ 0) (Theta : C(ℝ, Fin r → ℝ))
    (f : sourceL2) (x : ℝ) :
    |postKickPopulationGaussianCovarianceL2Action hr Theta f x| ≤
      (1 / 2 : ℝ) * ‖f‖ := by
  rw [postKickPopulationGaussianCovarianceL2Action_eq_inner]
  calc
    |inner ℝ (postKickPopulationGaussianCovarianceKernelSectionL2 hr Theta x) f| ≤
        ‖postKickPopulationGaussianCovarianceKernelSectionL2 hr Theta x‖ * ‖f‖ :=
      abs_real_inner_le_norm _ _
    _ ≤ (1 / 2 : ℝ) * ‖f‖ := by
      gcongr
      exact norm_postKickPopulationGaussianCovarianceKernelSectionL2_le_half hr Theta x

private theorem postKickPopulationGaussianCovarianceL2Action_memLpTwo
    {r : ℕ} (hr : r ≠ 0) (Theta : C(ℝ, Fin r → ℝ)) (f : sourceL2) :
    MemLp (postKickPopulationGaussianCovarianceL2Action hr Theta f) 2
      normalizedIntervalMeasure := by
  apply MemLp.of_bound
    (postKickPopulationGaussianCovarianceL2Action_aestronglyMeasurable hr Theta f)
    ((1 / 2 : ℝ) * ‖f‖)
  filter_upwards with x
  rw [Real.norm_eq_abs]
  exact abs_postKickPopulationGaussianCovarianceL2Action_le hr Theta f x

private def postKickPopulationGaussianCovarianceL2ActionL2
    {r : ℕ} (hr : r ≠ 0) (Theta : C(ℝ, Fin r → ℝ)) (f : sourceL2) : sourceL2 :=
  (postKickPopulationGaussianCovarianceL2Action_memLpTwo hr Theta f).toLp
    (postKickPopulationGaussianCovarianceL2Action hr Theta f)

private theorem postKickPopulationGaussianCovarianceL2ActionL2_coeFn_ae
    {r : ℕ} (hr : r ≠ 0) (Theta : C(ℝ, Fin r → ℝ)) (f : sourceL2) :
    postKickPopulationGaussianCovarianceL2ActionL2 hr Theta f =ᵐ[
      normalizedIntervalMeasure]
        postKickPopulationGaussianCovarianceL2Action hr Theta f :=
  (postKickPopulationGaussianCovarianceL2Action_memLpTwo hr Theta f).coeFn_toLp

private theorem norm_postKickPopulationGaussianCovarianceL2ActionL2_le
    {r : ℕ} (hr : r ≠ 0) (Theta : C(ℝ, Fin r → ℝ)) (f : sourceL2) :
    ‖postKickPopulationGaussianCovarianceL2ActionL2 hr Theta f‖ ≤
      (1 / 2 : ℝ) * ‖f‖ := by
  have hsq : ‖postKickPopulationGaussianCovarianceL2ActionL2 hr Theta f‖ ^ 2 ≤
      ((1 / 2 : ℝ) * ‖f‖) ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    calc
      (∫ x, inner ℝ (postKickPopulationGaussianCovarianceL2ActionL2 hr Theta f x)
          (postKickPopulationGaussianCovarianceL2ActionL2 hr Theta f x)
          ∂normalizedIntervalMeasure) =
          ∫ x, postKickPopulationGaussianCovarianceL2Action hr Theta f x ^ 2
            ∂normalizedIntervalMeasure := by
        apply integral_congr_ae
        filter_upwards
          [postKickPopulationGaussianCovarianceL2ActionL2_coeFn_ae hr Theta f]
            with x hx
        rw [hx, Real.inner_apply]
        ring
      _ ≤ ∫ _x, ((1 / 2 : ℝ) * ‖f‖) ^ 2 ∂normalizedIntervalMeasure := by
        apply integral_mono_ae
        · exact (postKickPopulationGaussianCovarianceL2Action_memLpTwo
            hr Theta f).integrable_sq
        · exact integrable_const _
        · filter_upwards with x
          rw [← sq_abs]
          exact (sq_le_sq₀ (abs_nonneg _) (mul_nonneg (by norm_num) (norm_nonneg _))).mpr
            (abs_postKickPopulationGaussianCovarianceL2Action_le hr Theta f x)
      _ = ((1 / 2 : ℝ) * ‖f‖) ^ 2 := by
        rw [integral_const]
        change (normalizedIntervalMeasure Set.univ).toReal *
          ((1 / 2 : ℝ) * ‖f‖) ^ 2 = ((1 / 2 : ℝ) * ‖f‖) ^ 2
        rw [normalizedIntervalMeasure_univ]
        norm_num
  exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (by norm_num) (norm_nonneg _))).mp hsq

/-- The exact population Gaussian covariance of a continuous hidden curve as
a bounded operator on normalized source `L²`. -/
def postKickPopulationGaussianCovarianceOperator
    {r : ℕ} (hr : r ≠ 0) (Theta : C(ℝ, Fin r → ℝ)) : sourceL2 →L[ℝ] sourceL2 :=
  LinearMap.mkContinuous
    { toFun := postKickPopulationGaussianCovarianceL2ActionL2 hr Theta
      map_add' := by
        intro f g
        apply Lp.ext
        filter_upwards
          [postKickPopulationGaussianCovarianceL2ActionL2_coeFn_ae hr Theta (f + g),
           postKickPopulationGaussianCovarianceL2ActionL2_coeFn_ae hr Theta f,
           postKickPopulationGaussianCovarianceL2ActionL2_coeFn_ae hr Theta g,
           Lp.coeFn_add f g,
           Lp.coeFn_add (postKickPopulationGaussianCovarianceL2ActionL2 hr Theta f)
             (postKickPopulationGaussianCovarianceL2ActionL2 hr Theta g)] with
             x hfg hf hg hadd houtadd
        rw [hfg, houtadd, Pi.add_apply, hf, hg]
        unfold postKickPopulationGaussianCovarianceL2Action
        calc
          (∫ y, postKickPopulationGaussianCovarianceKernel r Theta x y * (f + g) y
              ∂normalizedIntervalMeasure) =
              ∫ y, postKickPopulationGaussianCovarianceKernel r Theta x y * f y +
                postKickPopulationGaussianCovarianceKernel r Theta x y * g y
                ∂normalizedIntervalMeasure := by
            apply integral_congr_ae
            filter_upwards [Lp.coeFn_add f g] with y hy
            rw [hy, Pi.add_apply]
            ring
          _ = _ := integral_add
            ((postKickPopulationGaussianCovarianceKernelSection_memLpTwo hr Theta x).integrable_mul
              (Lp.memLp f))
            ((postKickPopulationGaussianCovarianceKernelSection_memLpTwo hr Theta x).integrable_mul
              (Lp.memLp g))
      map_smul' := by
        intro c f
        apply Lp.ext
        filter_upwards
          [postKickPopulationGaussianCovarianceL2ActionL2_coeFn_ae hr Theta (c • f),
           postKickPopulationGaussianCovarianceL2ActionL2_coeFn_ae hr Theta f,
           Lp.coeFn_smul c f,
           Lp.coeFn_smul c (postKickPopulationGaussianCovarianceL2ActionL2 hr Theta f)] with
             x hcf hf hsmul houtsmul
        rw [hcf]
        have hout :
            ((RingHom.id ℝ) c • postKickPopulationGaussianCovarianceL2ActionL2 hr Theta f) x =
              c * postKickPopulationGaussianCovarianceL2ActionL2 hr Theta f x := by
          simpa only [RingHom.id_apply, Pi.smul_apply, smul_eq_mul] using houtsmul
        rw [hout, hf]
        unfold postKickPopulationGaussianCovarianceL2Action
        rw [← integral_const_mul]
        apply integral_congr_ae
        filter_upwards [Lp.coeFn_smul c f] with y hy
        rw [hy, Pi.smul_apply, smul_eq_mul]
        ring }
    (1 / 2) (by
      intro f
      exact norm_postKickPopulationGaussianCovarianceL2ActionL2_le hr Theta f)

@[simp] theorem postKickPopulationGaussianCovarianceOperator_apply
    {r : ℕ} (hr : r ≠ 0) (Theta : C(ℝ, Fin r → ℝ)) (f : sourceL2) :
    postKickPopulationGaussianCovarianceOperator hr Theta f =
      postKickPopulationGaussianCovarianceL2ActionL2 hr Theta f :=
  rfl

/-- The operator is represented almost everywhere by the literal Gaussian
kernel integral. -/
theorem postKickPopulationGaussianCovarianceOperator_coeFn_ae
    {r : ℕ} (hr : r ≠ 0) (Theta : C(ℝ, Fin r → ℝ)) (f : sourceL2) :
    postKickPopulationGaussianCovarianceOperator hr Theta f =ᵐ[
      normalizedIntervalMeasure]
        postKickPopulationGaussianCovarianceL2Action hr Theta f :=
  postKickPopulationGaussianCovarianceL2ActionL2_coeFn_ae hr Theta f

/-- The population covariance operator has norm at most `1/2`. -/
theorem norm_postKickPopulationGaussianCovarianceOperator_le_half
    {r : ℕ} (hr : r ≠ 0) (Theta : C(ℝ, Fin r → ℝ)) :
    ‖postKickPopulationGaussianCovarianceOperator hr Theta‖ ≤ 1 / 2 :=
  LinearMap.mkContinuous_norm_le _ (by norm_num)
    (norm_postKickPopulationGaussianCovarianceL2ActionL2_le hr Theta)

end

end MMNNTrain
