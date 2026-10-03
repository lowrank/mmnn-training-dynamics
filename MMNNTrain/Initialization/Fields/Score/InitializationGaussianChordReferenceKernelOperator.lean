import MMNNTrain.Initialization.Fields.Score.InitializationGaussianChordReferenceKernelFiveTestAction
import MMNNTrain.Initialization.Fields.Uniform.InitializationUniformSineFeatureFiniteTripleKernelFiveMatrix
import MMNNTrain.Model.Initialization.InitializationCompactDensityL2Multiplication

/-!
# The finite Gaussian-chord reference kernel as an `L²` operator

This module realizes the bounded deterministic finite reference kernel as a
contraction on normalized source `L²`.  It records its action on the five
trigonometric tests, providing the operator interface needed by the finite
triple-kernel comparison.
-/

namespace MMNNTrain

open MeasureTheory Set

noncomputable section

private instance : IsFiniteMeasure normalizedIntervalMeasure := ⟨by
  rw [normalizedIntervalMeasure_univ]
  norm_num⟩

private abbrev sourceL2 := Lp ℝ 2 normalizedIntervalMeasure

private def gaussianChordReferenceKernelSection
    (n r : ℕ) (x y : ℝ) : ℝ :=
  initializationOuterFeatureMatrixFiberGaussianChordReferenceKernel n r x y

private theorem gaussianChordReferenceKernelSection_memLpTwo
    (n r : ℕ) (x : ℝ) :
    MemLp (gaussianChordReferenceKernelSection n r x) 2
      normalizedIntervalMeasure := by
  rw [memLp_two_iff_integrable_sq]
  · apply Integrable.of_bound
      (((measurable_initializationOuterFeatureMatrixFiberGaussianChordReferenceKernel n r
        |>.comp (measurable_const.prodMk measurable_id))).pow_const 2
        |>.aestronglyMeasurable) (1 / 4)
    filter_upwards with y
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    change initializationOuterFeatureMatrixFiberGaussianChordReferenceKernel n r x y ^ 2 ≤
      1 / 4
    nlinarith
      [initializationOuterFeatureMatrixFiberGaussianChordReferenceKernel_nonneg n r x y,
       initializationOuterFeatureMatrixFiberGaussianChordReferenceKernel_le_half n r x y]
  · exact (measurable_initializationOuterFeatureMatrixFiberGaussianChordReferenceKernel n r
      |>.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable

private def gaussianChordReferenceKernelSectionL2
    (n r : ℕ) (x : ℝ) : sourceL2 :=
  (gaussianChordReferenceKernelSection_memLpTwo n r x).toLp
    (gaussianChordReferenceKernelSection n r x)

private theorem gaussianChordReferenceKernelSectionL2_coeFn_ae
    (n r : ℕ) (x : ℝ) :
    gaussianChordReferenceKernelSectionL2 n r x =ᵐ[normalizedIntervalMeasure]
      gaussianChordReferenceKernelSection n r x :=
  (gaussianChordReferenceKernelSection_memLpTwo n r x).coeFn_toLp

private theorem norm_gaussianChordReferenceKernelSectionL2_le_half
    (n r : ℕ) (x : ℝ) :
    ‖gaussianChordReferenceKernelSectionL2 n r x‖ ≤ 1 / 2 := by
  have hsq : ‖gaussianChordReferenceKernelSectionL2 n r x‖ ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    calc
      (∫ y, inner ℝ (gaussianChordReferenceKernelSectionL2 n r x y)
          (gaussianChordReferenceKernelSectionL2 n r x y)
          ∂normalizedIntervalMeasure) =
          ∫ y, gaussianChordReferenceKernelSection n r x y ^ 2
            ∂normalizedIntervalMeasure := by
        apply integral_congr_ae
        filter_upwards [gaussianChordReferenceKernelSectionL2_coeFn_ae n r x] with y hy
        rw [hy, Real.inner_apply]
        ring
      _ ≤ ∫ _y, (1 / 4 : ℝ) ∂normalizedIntervalMeasure := by
        apply integral_mono_ae
        · exact (gaussianChordReferenceKernelSection_memLpTwo n r x).integrable_sq
        · exact integrable_const _
        · filter_upwards with y
          change initializationOuterFeatureMatrixFiberGaussianChordReferenceKernel n r x y ^ 2 ≤
            1 / 4
          nlinarith
            [initializationOuterFeatureMatrixFiberGaussianChordReferenceKernel_nonneg n r x y,
             initializationOuterFeatureMatrixFiberGaussianChordReferenceKernel_le_half n r x y]
      _ = (1 / 2 : ℝ) ^ 2 := by norm_num
  exact (sq_le_sq₀ (norm_nonneg _) (by norm_num)).mp hsq

/-- Pointwise integral action of the deterministic finite reference kernel. -/
def initializationGaussianChordReferenceKernelAction
    (n r : ℕ) (f : sourceL2) (x : ℝ) : ℝ :=
  ∫ y, initializationOuterFeatureMatrixFiberGaussianChordReferenceKernel n r x y * f y
    ∂normalizedIntervalMeasure

private theorem initializationGaussianChordReferenceKernelAction_eq_inner
    (n r : ℕ) (f : sourceL2) (x : ℝ) :
    initializationGaussianChordReferenceKernelAction n r f x =
      inner ℝ (gaussianChordReferenceKernelSectionL2 n r x) f := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [gaussianChordReferenceKernelSectionL2_coeFn_ae n r x] with y hy
  rw [hy, Real.inner_apply]
  rfl

private theorem initializationGaussianChordReferenceKernelAction_aestronglyMeasurable
    (n r : ℕ) (f : sourceL2) :
    AEStronglyMeasurable (initializationGaussianChordReferenceKernelAction n r f)
      normalizedIntervalMeasure := by
  let F : ℝ × ℝ → ℝ := fun p ↦
    initializationOuterFeatureMatrixFiberGaussianChordReferenceKernel n r p.1 p.2 * f p.2
  have hF : AEStronglyMeasurable F
      (normalizedIntervalMeasure.prod normalizedIntervalMeasure) :=
    (measurable_initializationOuterFeatureMatrixFiberGaussianChordReferenceKernel n r
      |>.aestronglyMeasurable).mul (Lp.memLp f).1.comp_snd
  change AEStronglyMeasurable (fun x ↦ ∫ y,
    initializationOuterFeatureMatrixFiberGaussianChordReferenceKernel n r x y * f y
    ∂normalizedIntervalMeasure) normalizedIntervalMeasure
  exact hF.integral_prod_right'

private theorem abs_initializationGaussianChordReferenceKernelAction_le
    (n r : ℕ) (f : sourceL2) (x : ℝ) :
    |initializationGaussianChordReferenceKernelAction n r f x| ≤ (1 / 2 : ℝ) * ‖f‖ := by
  rw [initializationGaussianChordReferenceKernelAction_eq_inner]
  calc
    |inner ℝ (gaussianChordReferenceKernelSectionL2 n r x) f| ≤
        ‖gaussianChordReferenceKernelSectionL2 n r x‖ * ‖f‖ :=
      abs_real_inner_le_norm _ _
    _ ≤ (1 / 2 : ℝ) * ‖f‖ := by
      gcongr
      exact norm_gaussianChordReferenceKernelSectionL2_le_half n r x

private theorem initializationGaussianChordReferenceKernelAction_memLpTwo
    (n r : ℕ) (f : sourceL2) :
    MemLp (initializationGaussianChordReferenceKernelAction n r f) 2
      normalizedIntervalMeasure := by
  apply MemLp.of_bound
    (initializationGaussianChordReferenceKernelAction_aestronglyMeasurable n r f)
    ((1 / 2 : ℝ) * ‖f‖)
  filter_upwards with x
  rw [Real.norm_eq_abs]
  exact abs_initializationGaussianChordReferenceKernelAction_le n r f x

private def initializationGaussianChordReferenceKernelActionL2
    (n r : ℕ) (f : sourceL2) : sourceL2 :=
  (initializationGaussianChordReferenceKernelAction_memLpTwo n r f).toLp
    (initializationGaussianChordReferenceKernelAction n r f)

private theorem initializationGaussianChordReferenceKernelActionL2_coeFn_ae
    (n r : ℕ) (f : sourceL2) :
    initializationGaussianChordReferenceKernelActionL2 n r f =ᵐ[normalizedIntervalMeasure]
      initializationGaussianChordReferenceKernelAction n r f :=
  (initializationGaussianChordReferenceKernelAction_memLpTwo n r f).coeFn_toLp

private theorem norm_initializationGaussianChordReferenceKernelActionL2_le
    (n r : ℕ) (f : sourceL2) :
    ‖initializationGaussianChordReferenceKernelActionL2 n r f‖ ≤ ‖f‖ := by
  have hsq : ‖initializationGaussianChordReferenceKernelActionL2 n r f‖ ^ 2 ≤ ‖f‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    calc
      (∫ x, inner ℝ (initializationGaussianChordReferenceKernelActionL2 n r f x)
          (initializationGaussianChordReferenceKernelActionL2 n r f x)
          ∂normalizedIntervalMeasure) =
          ∫ x, initializationGaussianChordReferenceKernelAction n r f x ^ 2
            ∂normalizedIntervalMeasure := by
        apply integral_congr_ae
        filter_upwards [initializationGaussianChordReferenceKernelActionL2_coeFn_ae n r f]
          with x hx
        rw [hx, Real.inner_apply]
        ring
      _ ≤ ∫ _x, ‖f‖ ^ 2 ∂normalizedIntervalMeasure := by
        apply integral_mono_ae
        · exact (initializationGaussianChordReferenceKernelAction_memLpTwo n r f).integrable_sq
        · exact integrable_const _
        · filter_upwards with x
          have h := abs_initializationGaussianChordReferenceKernelAction_le n r f x
          have h' : |initializationGaussianChordReferenceKernelAction n r f x| ≤ ‖f‖ := by
            nlinarith [norm_nonneg f]
          rw [← sq_abs]
          exact (sq_le_sq₀ (abs_nonneg _) (norm_nonneg _)).mpr h'
      _ = ‖f‖ ^ 2 := by simp
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

/-- The finite Gaussian-chord reference kernel, as a contraction on source `L²`. -/
def initializationGaussianChordReferenceKernelOperator
    (n r : ℕ) : sourceL2 →L[ℝ] sourceL2 :=
  LinearMap.mkContinuous
    { toFun := initializationGaussianChordReferenceKernelActionL2 n r
      map_add' := by
        intro f g
        apply Lp.ext
        filter_upwards
          [initializationGaussianChordReferenceKernelActionL2_coeFn_ae n r (f + g),
           initializationGaussianChordReferenceKernelActionL2_coeFn_ae n r f,
           initializationGaussianChordReferenceKernelActionL2_coeFn_ae n r g,
           Lp.coeFn_add f g,
           Lp.coeFn_add (initializationGaussianChordReferenceKernelActionL2 n r f)
             (initializationGaussianChordReferenceKernelActionL2 n r g)] with
             x hfg hf hg hadd houtadd
        rw [hfg, houtadd, Pi.add_apply, hf, hg]
        unfold initializationGaussianChordReferenceKernelAction
        calc
          (∫ y, initializationOuterFeatureMatrixFiberGaussianChordReferenceKernel n r x y *
              (f + g) y ∂normalizedIntervalMeasure) =
              ∫ y, initializationOuterFeatureMatrixFiberGaussianChordReferenceKernel n r x y *
                  f y +
                initializationOuterFeatureMatrixFiberGaussianChordReferenceKernel n r x y *
                  g y ∂normalizedIntervalMeasure := by
            apply integral_congr_ae
            filter_upwards [Lp.coeFn_add f g] with y hy
            rw [hy, Pi.add_apply]
            ring
          _ = _ := integral_add
            ((gaussianChordReferenceKernelSection_memLpTwo n r x).integrable_mul (Lp.memLp f))
            ((gaussianChordReferenceKernelSection_memLpTwo n r x).integrable_mul (Lp.memLp g))
      map_smul' := by
        intro c f
        apply Lp.ext
        filter_upwards
          [initializationGaussianChordReferenceKernelActionL2_coeFn_ae n r (c • f),
           initializationGaussianChordReferenceKernelActionL2_coeFn_ae n r f,
           Lp.coeFn_smul c f,
           Lp.coeFn_smul c (initializationGaussianChordReferenceKernelActionL2 n r f)] with
             x hcf hf hsmul houtsmul
        rw [hcf]
        have hout :
            ((RingHom.id ℝ) c • initializationGaussianChordReferenceKernelActionL2 n r f) x =
              c * initializationGaussianChordReferenceKernelActionL2 n r f x := by
          simpa only [RingHom.id_apply, Pi.smul_apply, smul_eq_mul] using houtsmul
        rw [hout, hf]
        unfold initializationGaussianChordReferenceKernelAction
        rw [← integral_const_mul]
        apply integral_congr_ae
        filter_upwards [Lp.coeFn_smul c f] with y hy
        rw [hy, Pi.smul_apply, smul_eq_mul]
        ring }
    1 (by
      intro f
      change ‖initializationGaussianChordReferenceKernelActionL2 n r f‖ ≤ 1 * ‖f‖
      simpa only [one_mul] using
        norm_initializationGaussianChordReferenceKernelActionL2_le n r f)

@[simp] theorem initializationGaussianChordReferenceKernelOperator_apply
    (n r : ℕ) (f : sourceL2) :
    initializationGaussianChordReferenceKernelOperator n r f =
      initializationGaussianChordReferenceKernelActionL2 n r f :=
  rfl

/-- The operator is represented almost everywhere by its literal kernel
integral action. -/
theorem initializationGaussianChordReferenceKernelOperator_coeFn_ae
    (n r : ℕ) (f : sourceL2) :
    initializationGaussianChordReferenceKernelOperator n r f =ᵐ[normalizedIntervalMeasure]
      initializationGaussianChordReferenceKernelAction n r f :=
  initializationGaussianChordReferenceKernelActionL2_coeFn_ae n r f

/-- The finite reference operator is a contraction. -/
theorem initializationGaussianChordReferenceKernelOperator_norm_le
    (n r : ℕ) :
    ‖initializationGaussianChordReferenceKernelOperator n r‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one
    (fun f ↦ by
      change ‖initializationGaussianChordReferenceKernelActionL2 n r f‖ ≤ 1 * ‖f‖
      simpa only [one_mul] using
        norm_initializationGaussianChordReferenceKernelActionL2_le n r f)

/-- The operator sends each fixed trigonometric test to the previously
defined finite reference-kernel action vector. -/
theorem initializationGaussianChordReferenceKernelOperator_fiveTest
    (n r : ℕ) (i : Fin 5) :
    initializationGaussianChordReferenceKernelOperator n r (trigonometricFiveTestL2 i) =
      initializationGaussianChordReferenceKernelFiveTestActionL2 n r i := by
  apply Lp.ext
  filter_upwards
    [initializationGaussianChordReferenceKernelActionL2_coeFn_ae n r
      (trigonometricFiveTestL2 i),
     initializationGaussianChordReferenceKernelFiveTestActionL2_coeFn_ae n r i,
     trigonometricFiveTestL2_coeFn_ae i] with x hop hfive htest
  change initializationGaussianChordReferenceKernelActionL2 n r
    (trigonometricFiveTestL2 i) x = _
  rw [hop, hfive]
  unfold initializationGaussianChordReferenceKernelAction
    initializationGaussianChordReferenceKernelFiveTestAction
  apply integral_congr_ae
  filter_upwards [trigonometricFiveTestL2_coeFn_ae i] with y hy
  rw [hy]

end

end MMNNTrain
