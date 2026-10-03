import MMNNTrain.Initialization.Fields.Score.InitializationGaussianChordReferenceKernelOperator

/-!
# Bilinear integral form of the finite Gaussian-chord reference operator

This records the arbitrary-`L²` kernel pairing needed to compare the frozen
sine population covariance with the deterministic reference operator.
-/

namespace MMNNTrain

open MeasureTheory

noncomputable section

private abbrev sourceL2 := Lp ℝ 2 normalizedIntervalMeasure

private theorem initializationGaussianChordReferenceKernel_comm_bilinear
    (n r : ℕ) (x y : ℝ) :
    initializationOuterFeatureMatrixFiberGaussianChordReferenceKernel n r x y =
      initializationOuterFeatureMatrixFiberGaussianChordReferenceKernel n r y x := by
  unfold initializationOuterFeatureMatrixFiberGaussianChordReferenceKernel
  apply integral_congr_ae
  filter_upwards with z
  unfold outerFeatureMatrixFiberGaussianChordKernel
    outerFeatureMatrixFiberHiddenCoordinateChord
  apply congrArg (fun u : ℝ ↦ u / 2)
  apply congrArg Real.exp
  apply congrArg Neg.neg
  apply congrArg (fun s : ℝ ↦ (outerWeightVariance r : ℝ) * s)
  apply Finset.sum_congr rfl
  intro a _
  ring

/-- The bilinear form of the finite Gaussian-chord reference operator is its
literal symmetric-kernel double integral. -/
theorem inner_initializationGaussianChordReferenceKernelOperator_eq_integral_kernel
    (n r : ℕ) (f g : sourceL2) :
    inner ℝ (initializationGaussianChordReferenceKernelOperator n r f) g =
      ∫ x, ∫ y, initializationOuterFeatureMatrixFiberGaussianChordReferenceKernel n r x y *
        f x * g y ∂normalizedIntervalMeasure ∂normalizedIntervalMeasure := by
  let _ : IsFiniteMeasure normalizedIntervalMeasure := ⟨by
    rw [normalizedIntervalMeasure_univ]
    norm_num⟩
  let F : ℝ × ℝ → ℝ := fun p ↦
    initializationOuterFeatureMatrixFiberGaussianChordReferenceKernel n r p.1 p.2 *
      f p.1 * g p.2
  have hfint : Integrable f normalizedIntervalMeasure :=
    (Lp.memLp f).integrable (by norm_num)
  have hgint : Integrable g normalizedIntervalMeasure :=
    (Lp.memLp g).integrable (by norm_num)
  have hdom : Integrable (fun p : ℝ × ℝ ↦ |f p.1| * |g p.2|)
      (normalizedIntervalMeasure.prod normalizedIntervalMeasure) :=
    hfint.norm.mul_prod hgint.norm
  have hF : Integrable F
      (normalizedIntervalMeasure.prod normalizedIntervalMeasure) := by
    apply Integrable.mono' hdom
      (((measurable_initializationOuterFeatureMatrixFiberGaussianChordReferenceKernel n r).mul
        ((Lp.stronglyMeasurable f).measurable.comp measurable_fst)).mul
        ((Lp.stronglyMeasurable g).measurable.comp measurable_snd)).aestronglyMeasurable
    filter_upwards with p
    change
      |initializationOuterFeatureMatrixFiberGaussianChordReferenceKernel n r p.1 p.2 *
          f p.1 * g p.2| ≤ |f p.1| * |g p.2|
    rw [abs_mul, abs_mul]
    calc
      |initializationOuterFeatureMatrixFiberGaussianChordReferenceKernel n r p.1 p.2| *
          |f p.1| * |g p.2| ≤ (1 / 2 : ℝ) * |f p.1| * |g p.2| := by
        gcongr
        rw [abs_of_nonneg
          (initializationOuterFeatureMatrixFiberGaussianChordReferenceKernel_nonneg
            n r p.1 p.2)]
        exact initializationOuterFeatureMatrixFiberGaussianChordReferenceKernel_le_half
          n r p.1 p.2
      _ ≤ |f p.1| * |g p.2| := by
        nlinarith [abs_nonneg (f p.1), abs_nonneg (g p.2)]
  rw [L2.inner_def]
  calc
    (∫ x, inner ℝ (initializationGaussianChordReferenceKernelOperator n r f x) (g x)
        ∂normalizedIntervalMeasure) =
        ∫ x, initializationGaussianChordReferenceKernelAction n r f x * g x
          ∂normalizedIntervalMeasure := by
      apply integral_congr_ae
      filter_upwards [initializationGaussianChordReferenceKernelOperator_coeFn_ae n r f]
        with x hx
      rw [hx, Real.inner_apply]
    _ = ∫ x, ∫ y,
        initializationOuterFeatureMatrixFiberGaussianChordReferenceKernel n r x y *
          f y * g x ∂normalizedIntervalMeasure ∂normalizedIntervalMeasure := by
      apply integral_congr_ae
      filter_upwards with x
      unfold initializationGaussianChordReferenceKernelAction
      rw [integral_mul_const]
    _ = ∫ x, ∫ y, F (y, x)
        ∂normalizedIntervalMeasure ∂normalizedIntervalMeasure := by
      apply integral_congr_ae
      filter_upwards with x
      apply integral_congr_ae
      filter_upwards with y
      dsimp only [F]
      rw [initializationGaussianChordReferenceKernel_comm_bilinear n r x y]
    _ = ∫ x, ∫ y, F (x, y)
        ∂normalizedIntervalMeasure ∂normalizedIntervalMeasure := by
      exact (integral_integral_swap hF).symm
    _ = ∫ x, ∫ y,
        initializationOuterFeatureMatrixFiberGaussianChordReferenceKernel n r x y *
          f x * g y ∂normalizedIntervalMeasure ∂normalizedIntervalMeasure := by
      rfl

end

end MMNNTrain
