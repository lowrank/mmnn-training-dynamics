import MMNNTrain.Initialization.Covariance.InitializationOuterFeatureMatrixFiberGaussianChordKernel
import MMNNTrain.Initialization.Covariance.InitializationOuterFeatureMatrixFiberFivePopulationReference

/-!
The deterministic Gaussian hidden-chord representation of the five-mode
population reference.

This identifies the exact source kernel around which a future
common-environment concentration argument must concentrate.  It does not
provide that concentration argument.
-/

namespace MMNNTrain

open MeasureTheory ProbabilityTheory

noncomputable section

/-- The deterministic Gaussian hidden-chord kernel obtained by averaging the
actual common environment. -/
def initializationOuterFeatureMatrixFiberGaussianChordReferenceKernel
    (n r : ℕ) (x y : ℝ) : ℝ :=
  ∫ z, outerFeatureMatrixFiberGaussianChordKernel
    (outerFeatureMatrixEnvironmentTuple n r z) x y
    ∂(initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))

/-- The deterministic Gaussian hidden-chord reference kernel is measurable in
its two source variables. -/
theorem measurable_initializationOuterFeatureMatrixFiberGaussianChordReferenceKernel
    (n r : ℕ) :
    Measurable (fun p : ℝ × ℝ ↦
      initializationOuterFeatureMatrixFiberGaussianChordReferenceKernel n r p.1 p.2) := by
  let μ : Measure (InitializationCoordinate n r → ℝ) := initializationProbabilitySpace n r
  let _ : IsFiniteMeasure μ := by
    dsimp [μ]
    infer_instance
  have hmeas : Measurable (fun p : (ℝ × ℝ) × (InitializationCoordinate n r → ℝ) ↦
      outerFeatureMatrixFiberGaussianChordKernel
        (outerFeatureMatrixEnvironmentTuple n r p.2) p.1.1 p.1.2) := by
    unfold outerFeatureMatrixFiberGaussianChordKernel
      outerFeatureMatrixFiberHiddenCoordinateChord
      outerFeatureMatrixFiberHiddenCoordinate
      outerFeatureMatrixEnvironmentTuple
    fun_prop
  unfold initializationOuterFeatureMatrixFiberGaussianChordReferenceKernel
  simpa only [μ] using hmeas.stronglyMeasurable.integral_prod_right'.measurable

/-- The averaged Gaussian hidden-chord reference kernel is nonnegative. -/
theorem initializationOuterFeatureMatrixFiberGaussianChordReferenceKernel_nonneg
    (n r : ℕ) (x y : ℝ) :
    0 ≤ initializationOuterFeatureMatrixFiberGaussianChordReferenceKernel n r x y := by
  unfold initializationOuterFeatureMatrixFiberGaussianChordReferenceKernel
  exact integral_nonneg fun z ↦
    outerFeatureMatrixFiberGaussianChordKernel_nonneg
      (outerFeatureMatrixEnvironmentTuple n r z) x y

/-- The averaged Gaussian hidden-chord reference kernel is at most one half. -/
theorem initializationOuterFeatureMatrixFiberGaussianChordReferenceKernel_le_half
    (n r : ℕ) (x y : ℝ) :
    initializationOuterFeatureMatrixFiberGaussianChordReferenceKernel n r x y ≤ 1 / 2 := by
  let μ : Measure (InitializationCoordinate n r → ℝ) := initializationProbabilitySpace n r
  let _ : IsFiniteMeasure μ := by
    dsimp [μ]
    infer_instance
  have hmeas : Measurable (fun z : InitializationCoordinate n r → ℝ ↦
      outerFeatureMatrixFiberGaussianChordKernel
        (outerFeatureMatrixEnvironmentTuple n r z) x y) := by
    unfold outerFeatureMatrixFiberGaussianChordKernel
      outerFeatureMatrixFiberHiddenCoordinateChord
      outerFeatureMatrixFiberHiddenCoordinate
      outerFeatureMatrixEnvironmentTuple
    fun_prop
  have hintegrable : Integrable (fun z : InitializationCoordinate n r → ℝ ↦
      outerFeatureMatrixFiberGaussianChordKernel
        (outerFeatureMatrixEnvironmentTuple n r z) x y) μ := by
    refine Integrable.of_bound hmeas.aestronglyMeasurable (1 / 2 : ℝ) ?_
    filter_upwards with z
    rw [Real.norm_eq_abs]
    rw [abs_of_nonneg (outerFeatureMatrixFiberGaussianChordKernel_nonneg
      (outerFeatureMatrixEnvironmentTuple n r z) x y)]
    exact outerFeatureMatrixFiberGaussianChordKernel_le_half
      (outerFeatureMatrixEnvironmentTuple n r z) x y
  unfold initializationOuterFeatureMatrixFiberGaussianChordReferenceKernel
  change (∫ z, outerFeatureMatrixFiberGaussianChordKernel
    (outerFeatureMatrixEnvironmentTuple n r z) x y ∂μ) ≤ 1 / 2
  calc
    ∫ z, outerFeatureMatrixFiberGaussianChordKernel
        (outerFeatureMatrixEnvironmentTuple n r z) x y ∂μ ≤
        ∫ _z, (1 / 2 : ℝ) ∂μ := by
      apply integral_mono_ae hintegrable (integrable_const _)
      filter_upwards with z
      exact outerFeatureMatrixFiberGaussianChordKernel_le_half
        (outerFeatureMatrixEnvironmentTuple n r z) x y
    _ = 1 / 2 := by simp [μ]

/-- The bounded deterministic reference kernel has an integrable weighted
five-mode source integrand. -/
theorem integrable_initializationOuterFeatureMatrixFiberGaussianChordReferenceKernel_weighted
    (n r : ℕ) (i j : Fin 5) :
    Integrable (fun p : ℝ × ℝ ↦
      initializationOuterFeatureMatrixFiberGaussianChordReferenceKernel n r p.1 p.2 *
        trigonometricFiveTest i p.1 * trigonometricFiveTest j p.2)
      (normalizedIntervalMeasure.prod normalizedIntervalMeasure) := by
  apply integrable_trigonometricFiveWeightedKernel_of_bound i j
    (C := (1 / 2 : ℝ))
    (initializationOuterFeatureMatrixFiberGaussianChordReferenceKernel n r)
  · exact measurable_initializationOuterFeatureMatrixFiberGaussianChordReferenceKernel n r
  · norm_num
  · intro x y
    rw [abs_of_nonneg
      (initializationOuterFeatureMatrixFiberGaussianChordReferenceKernel_nonneg n r x y)]
    exact initializationOuterFeatureMatrixFiberGaussianChordReferenceKernel_le_half n r x y

/-- The deterministic five-mode population reference is width times the
source integral of the averaged Gaussian hidden-chord kernel. -/
theorem
    fiberFivePopulationReference_apply_eq_gaussianChordReferenceKernel
    {n r : ℕ} (hn : n ≠ 0) (i j : Fin 5) :
    initializationOuterFeatureMatrixFiberFivePopulationReference n r i j =
      (n : ℝ) * ∫ p : ℝ × ℝ,
        initializationOuterFeatureMatrixFiberGaussianChordReferenceKernel n r p.1 p.2 *
          trigonometricFiveTest i p.1 * trigonometricFiveTest j p.2
        ∂(normalizedIntervalMeasure.prod normalizedIntervalMeasure) := by
  let μ : Measure (InitializationCoordinate n r → ℝ) := initializationProbabilitySpace n r
  let ν : Measure ℝ := normalizedIntervalMeasure
  let E := outerFeatureMatrixEnvironmentTuple n r
  let F : (InitializationCoordinate n r → ℝ) → ℝ × ℝ → ℝ := fun z p ↦
    outerFeatureMatrixFiberGaussianChordKernel (E z) p.1 p.2 *
      trigonometricFiveTest i p.1 * trigonometricFiveTest j p.2
  let _ : IsFiniteMeasure μ := by
    dsimp [μ]
    infer_instance
  let _ : IsFiniteMeasure ν := ⟨by
    dsimp [ν]
    rw [normalizedIntervalMeasure_univ]
    norm_num⟩
  have hmeas : Measurable F.uncurry := by
    change Measurable (fun q : (InitializationCoordinate n r → ℝ) × (ℝ × ℝ) ↦
      outerFeatureMatrixFiberGaussianChordKernel (E q.1) q.2.1 q.2.2 *
        trigonometricFiveTest i q.2.1 * trigonometricFiveTest j q.2.2)
    have hkernel : Measurable (fun q : (InitializationCoordinate n r → ℝ) × (ℝ × ℝ) ↦
        outerFeatureMatrixFiberGaussianChordKernel (E q.1) q.2.1 q.2.2) := by
      dsimp only [E]
      unfold outerFeatureMatrixFiberGaussianChordKernel
        outerFeatureMatrixFiberHiddenCoordinateChord
        outerFeatureMatrixFiberHiddenCoordinate
        outerFeatureMatrixEnvironmentTuple
      fun_prop
    exact (hkernel.mul
      ((continuous_trigonometricFiveTest i).measurable.comp
        (measurable_fst.comp measurable_snd))).mul
      ((continuous_trigonometricFiveTest j).measurable.comp
        (measurable_snd.comp measurable_snd))
  have hintegrable : Integrable F.uncurry (μ.prod (ν.prod ν)) := by
    refine Integrable.of_bound hmeas.aestronglyMeasurable 2 ?_
    filter_upwards with q
    change |outerFeatureMatrixFiberGaussianChordKernel (E q.1) q.2.1 q.2.2 *
      trigonometricFiveTest i q.2.1 * trigonometricFiveTest j q.2.2| ≤ 2
    rw [abs_mul, abs_mul]
    rw [abs_of_nonneg (outerFeatureMatrixFiberGaussianChordKernel_nonneg
      (E q.1) q.2.1 q.2.2)]
    calc
      outerFeatureMatrixFiberGaussianChordKernel (E q.1) q.2.1 q.2.2 *
          |trigonometricFiveTest i q.2.1| * |trigonometricFiveTest j q.2.2| ≤
          (1 / 2 : ℝ) * 2 * 2 := by
        gcongr
        · exact outerFeatureMatrixFiberGaussianChordKernel_le_half (E q.1) q.2.1 q.2.2
        · exact abs_trigonometricFiveTest_le_two i q.2.1
        · exact abs_trigonometricFiveTest_le_two j q.2.2
      _ = 2 := by norm_num
  unfold initializationOuterFeatureMatrixFiberFivePopulationReference
  change (∫ z, outerFeatureMatrixFiberTrigonometricFiveNormalizedRowMean (E z) i j ∂μ) = _
  calc
    ∫ z, outerFeatureMatrixFiberTrigonometricFiveNormalizedRowMean (E z) i j ∂μ =
        ∫ z, (n : ℝ) * ∫ p, F z p ∂ν.prod ν ∂μ := by
      apply integral_congr_ae
      filter_upwards with z
      simpa only [F, ν] using
        outerFeatureMatrixFiberFiveMean_eq_gaussianChordKernel_integral_prod hn (E z) i j
    _ = (n : ℝ) * ∫ z, ∫ p, F z p ∂ν.prod ν ∂μ := by
      rw [integral_const_mul]
    _ = (n : ℝ) * ∫ p, ∫ z, F z p ∂μ ∂ν.prod ν := by
      rw [integral_integral_swap hintegrable]
    _ = (n : ℝ) * ∫ p,
        initializationOuterFeatureMatrixFiberGaussianChordReferenceKernel n r p.1 p.2 *
          trigonometricFiveTest i p.1 * trigonometricFiveTest j p.2 ∂ν.prod ν := by
      congr 1
      apply integral_congr_ae
      filter_upwards with p
      change (∫ z, outerFeatureMatrixFiberGaussianChordKernel (E z) p.1 p.2 *
        trigonometricFiveTest i p.1 * trigonometricFiveTest j p.2 ∂μ) =
          (∫ z, outerFeatureMatrixFiberGaussianChordKernel (E z) p.1 p.2 ∂μ) *
            trigonometricFiveTest i p.1 * trigonometricFiveTest j p.2
      calc
        ∫ z, outerFeatureMatrixFiberGaussianChordKernel (E z) p.1 p.2 *
            trigonometricFiveTest i p.1 * trigonometricFiveTest j p.2 ∂μ =
            ∫ z, outerFeatureMatrixFiberGaussianChordKernel (E z) p.1 p.2 *
              (trigonometricFiveTest i p.1 * trigonometricFiveTest j p.2) ∂μ := by
          congr 1
          funext z
          ring
        _ = (∫ z, outerFeatureMatrixFiberGaussianChordKernel (E z) p.1 p.2 ∂μ) *
            (trigonometricFiveTest i p.1 * trigonometricFiveTest j p.2) := by
          rw [integral_mul_const]
        _ = (∫ z, outerFeatureMatrixFiberGaussianChordKernel (E z) p.1 p.2 ∂μ) *
            trigonometricFiveTest i p.1 * trigonometricFiveTest j p.2 := by ring
    _ = (n : ℝ) * ∫ p,
        initializationOuterFeatureMatrixFiberGaussianChordReferenceKernel n r p.1 p.2 *
          trigonometricFiveTest i p.1 * trigonometricFiveTest j p.2
        ∂normalizedIntervalMeasure.prod normalizedIntervalMeasure := by
      rfl

end

end MMNNTrain
