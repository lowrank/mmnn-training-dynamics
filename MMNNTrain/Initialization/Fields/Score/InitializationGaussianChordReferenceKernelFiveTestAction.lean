import MMNNTrain.Initialization.Fields.Uniform.InitializationUniformSineFeatureWeightedFiniteFiveMatrixIndependentMargin
import Mathlib.MeasureTheory.Function.L2Space

/-!
# Finite reference-kernel images of the five trigonometric tests

This module realizes the deterministic finite Gaussian-chord kernel applied
to each of the five fixed source tests as an `L²` vector.  Its distance from
the corresponding limiting-kernel image is controlled directly by the
existing kernel `L¹` error.
-/

namespace MMNNTrain

open MeasureTheory Set

noncomputable section

private instance : IsFiniteMeasure normalizedIntervalMeasure := ⟨by
  rw [normalizedIntervalMeasure_univ]
  norm_num⟩

/-- Pointwise action of the finite deterministic Gaussian-chord reference
kernel on one trigonometric test. -/
def initializationGaussianChordReferenceKernelFiveTestAction
    (n r : ℕ) (i : Fin 5) (x : ℝ) : ℝ :=
  ∫ y, initializationOuterFeatureMatrixFiberGaussianChordReferenceKernel n r x y *
    trigonometricFiveTest i y ∂normalizedIntervalMeasure

/-- Pointwise action of the limiting Gaussian-chord reference kernel on one
trigonometric test. -/
def diagonalGaussianChordReferenceLimitKernelFiveTestAction
    (i : Fin 5) (x : ℝ) : ℝ :=
  ∫ y, diagonalGaussianChordReferenceLimitKernel x y *
    trigonometricFiveTest i y ∂normalizedIntervalMeasure

private theorem measurable_diagonalGaussianChordReferenceLimitKernel_pair_action :
    Measurable (fun p : ℝ × ℝ ↦
      diagonalGaussianChordReferenceLimitKernel p.1 p.2) := by
  rw [show (fun p : ℝ × ℝ ↦ diagonalGaussianChordReferenceLimitKernel p.1 p.2) =
      fun p ↦ uniformSineFeatureGaussianWeight p.1 *
        uniformSineFeatureGaussianWeight p.2 *
        Real.exp (uniformSineFeatureInner p.1 p.2 / 9) / 2 by
    funext p
    exact diagonalGaussianChordReferenceLimitKernel_eq_radial_inner p.1 p.2]
  exact (((continuous_uniformSineFeatureGaussianWeight.comp continuous_fst).mul
    (continuous_uniformSineFeatureGaussianWeight.comp continuous_snd)).mul
      (Real.continuous_exp.comp (continuous_uniformSineFeatureInner.div_const 9))).div_const 2
    |>.measurable

private theorem diagonalGaussianChordReferenceLimitKernel_nonneg_action
    (x y : ℝ) : 0 ≤ diagonalGaussianChordReferenceLimitKernel x y := by
  unfold diagonalGaussianChordReferenceLimitKernel
  positivity

private theorem diagonalGaussianChordReferenceLimitKernel_le_half_action
    (x y : ℝ) : diagonalGaussianChordReferenceLimitKernel x y ≤ 1 / 2 := by
  unfold diagonalGaussianChordReferenceLimitKernel
  apply (div_le_div_iff_of_pos_right (by norm_num : (0 : ℝ) < 2)).mpr
  exact Real.exp_le_one_iff.mpr (by
    have := uniformSineChordSqMean_nonneg x y
    linarith)

theorem measurable_initializationGaussianChordReferenceKernelFiveTestAction
    (n r : ℕ) (i : Fin 5) :
    Measurable (initializationGaussianChordReferenceKernelFiveTestAction n r i) := by
  let F : ℝ × ℝ → ℝ := fun p ↦
    initializationOuterFeatureMatrixFiberGaussianChordReferenceKernel n r p.1 p.2 *
      trigonometricFiveTest i p.2
  have hF : Measurable F :=
    (measurable_initializationOuterFeatureMatrixFiberGaussianChordReferenceKernel n r).mul
      ((continuous_trigonometricFiveTest i).measurable.comp measurable_snd)
  unfold initializationGaussianChordReferenceKernelFiveTestAction
  simpa only [F] using hF.stronglyMeasurable.integral_prod_right'.measurable

theorem measurable_diagonalGaussianChordReferenceLimitKernelFiveTestAction
    (i : Fin 5) :
    Measurable (diagonalGaussianChordReferenceLimitKernelFiveTestAction i) := by
  let F : ℝ × ℝ → ℝ := fun p ↦
    diagonalGaussianChordReferenceLimitKernel p.1 p.2 * trigonometricFiveTest i p.2
  have hF : Measurable F :=
    measurable_diagonalGaussianChordReferenceLimitKernel_pair_action.mul
      ((continuous_trigonometricFiveTest i).measurable.comp measurable_snd)
  unfold diagonalGaussianChordReferenceLimitKernelFiveTestAction
  simpa only [F] using hF.stronglyMeasurable.integral_prod_right'.measurable

theorem abs_initializationGaussianChordReferenceKernelFiveTestAction_le_one
    (n r : ℕ) (i : Fin 5) (x : ℝ) :
    |initializationGaussianChordReferenceKernelFiveTestAction n r i x| ≤ 1 := by
  have hint : Integrable (fun y ↦
      |initializationOuterFeatureMatrixFiberGaussianChordReferenceKernel n r x y *
        trigonometricFiveTest i y|) normalizedIntervalMeasure := by
    apply Integrable.of_bound
      (((measurable_initializationOuterFeatureMatrixFiberGaussianChordReferenceKernel n r
        |>.comp (measurable_const.prodMk measurable_id)).mul
          (continuous_trigonometricFiveTest i).measurable).norm.aestronglyMeasurable) 1
    filter_upwards with y
    simp only [Real.norm_eq_abs, abs_abs, Function.comp_apply, Pi.mul_apply, id_eq]
    calc
      |initializationOuterFeatureMatrixFiberGaussianChordReferenceKernel n r x y *
          trigonometricFiveTest i y| ≤ (1 / 2 : ℝ) * 2 := by
        rw [abs_mul, abs_of_nonneg
          (initializationOuterFeatureMatrixFiberGaussianChordReferenceKernel_nonneg n r x y)]
        gcongr
        · exact initializationOuterFeatureMatrixFiberGaussianChordReferenceKernel_le_half n r x y
        · exact abs_trigonometricFiveTest_le_two i y
      _ = 1 := by norm_num
  unfold initializationGaussianChordReferenceKernelFiveTestAction
  calc
    |∫ y, initializationOuterFeatureMatrixFiberGaussianChordReferenceKernel n r x y *
        trigonometricFiveTest i y ∂normalizedIntervalMeasure| ≤
        ∫ y, |initializationOuterFeatureMatrixFiberGaussianChordReferenceKernel n r x y *
          trigonometricFiveTest i y| ∂normalizedIntervalMeasure :=
      abs_integral_le_integral_abs
    _ ≤ ∫ _y, (1 : ℝ) ∂normalizedIntervalMeasure := by
      apply integral_mono_ae
      · exact hint
      · exact integrable_const _
      · exact Filter.Eventually.of_forall fun y ↦ by
          change |initializationOuterFeatureMatrixFiberGaussianChordReferenceKernel n r x y *
            trigonometricFiveTest i y| ≤ 1
          calc
            |initializationOuterFeatureMatrixFiberGaussianChordReferenceKernel n r x y *
                trigonometricFiveTest i y| ≤ (1 / 2 : ℝ) * 2 := by
              rw [abs_mul, abs_of_nonneg
                (initializationOuterFeatureMatrixFiberGaussianChordReferenceKernel_nonneg
                  n r x y)]
              gcongr
              · exact initializationOuterFeatureMatrixFiberGaussianChordReferenceKernel_le_half
                  n r x y
              · exact abs_trigonometricFiveTest_le_two i y
            _ = 1 := by norm_num
    _ = 1 := by simp

private theorem abs_diagonalGaussianChordReferenceLimitKernelFiveTestAction_le_one
    (i : Fin 5) (x : ℝ) :
    |diagonalGaussianChordReferenceLimitKernelFiveTestAction i x| ≤ 1 := by
  have hint : Integrable (fun y ↦
      |diagonalGaussianChordReferenceLimitKernel x y * trigonometricFiveTest i y|)
      normalizedIntervalMeasure := by
    apply Integrable.of_bound
      (((measurable_diagonalGaussianChordReferenceLimitKernel_pair_action.comp
        (measurable_const.prodMk measurable_id)).mul
          (continuous_trigonometricFiveTest i).measurable).norm.aestronglyMeasurable) 1
    filter_upwards with y
    simp only [Real.norm_eq_abs, abs_abs, Function.comp_apply, Pi.mul_apply, id_eq]
    rw [abs_mul,
      abs_of_nonneg (diagonalGaussianChordReferenceLimitKernel_nonneg_action x y)]
    calc
      diagonalGaussianChordReferenceLimitKernel x y *
          |trigonometricFiveTest i y| ≤ (1 / 2 : ℝ) * 2 := by
        gcongr
        · exact diagonalGaussianChordReferenceLimitKernel_le_half_action x y
        · exact abs_trigonometricFiveTest_le_two i y
      _ = 1 := by norm_num
  unfold diagonalGaussianChordReferenceLimitKernelFiveTestAction
  calc
    |∫ y, diagonalGaussianChordReferenceLimitKernel x y * trigonometricFiveTest i y
        ∂normalizedIntervalMeasure| ≤
        ∫ y, |diagonalGaussianChordReferenceLimitKernel x y * trigonometricFiveTest i y|
          ∂normalizedIntervalMeasure := abs_integral_le_integral_abs
    _ ≤ ∫ _y, (1 : ℝ) ∂normalizedIntervalMeasure := by
      apply integral_mono_ae
      · exact hint
      · exact integrable_const _
      · exact Filter.Eventually.of_forall fun y ↦ by
          change |diagonalGaussianChordReferenceLimitKernel x y *
            trigonometricFiveTest i y| ≤ 1
          rw [abs_mul,
            abs_of_nonneg (diagonalGaussianChordReferenceLimitKernel_nonneg_action x y)]
          calc
            diagonalGaussianChordReferenceLimitKernel x y *
                |trigonometricFiveTest i y| ≤ (1 / 2 : ℝ) * 2 := by
              gcongr
              · exact diagonalGaussianChordReferenceLimitKernel_le_half_action x y
              · exact abs_trigonometricFiveTest_le_two i y
            _ = 1 := by norm_num
    _ = 1 := by simp

theorem initializationGaussianChordReferenceKernelFiveTestAction_memLpTwo
    (n r : ℕ) (i : Fin 5) :
    MemLp (initializationGaussianChordReferenceKernelFiveTestAction n r i) 2
      normalizedIntervalMeasure := by
  rw [memLp_two_iff_integrable_sq
    (measurable_initializationGaussianChordReferenceKernelFiveTestAction n r i
      |>.aestronglyMeasurable)]
  exact Integrable.of_bound
    ((measurable_initializationGaussianChordReferenceKernelFiveTestAction n r i).pow_const 2
      |>.aestronglyMeasurable) 1
    (Filter.Eventually.of_forall fun x ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      rw [← sq_abs]
      simpa only [one_pow] using
        ((sq_le_sq₀ (abs_nonneg _) zero_le_one).mpr
          (abs_initializationGaussianChordReferenceKernelFiveTestAction_le_one n r i x)))

theorem diagonalGaussianChordReferenceLimitKernelFiveTestAction_memLpTwo
    (i : Fin 5) :
    MemLp (diagonalGaussianChordReferenceLimitKernelFiveTestAction i) 2
      normalizedIntervalMeasure := by
  rw [memLp_two_iff_integrable_sq
    (measurable_diagonalGaussianChordReferenceLimitKernelFiveTestAction i
      |>.aestronglyMeasurable)]
  exact Integrable.of_bound
    ((measurable_diagonalGaussianChordReferenceLimitKernelFiveTestAction i).pow_const 2
      |>.aestronglyMeasurable) 1
    (Filter.Eventually.of_forall fun x ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      rw [← sq_abs]
      simpa only [one_pow] using
        ((sq_le_sq₀ (abs_nonneg _) zero_le_one).mpr
          (abs_diagonalGaussianChordReferenceLimitKernelFiveTestAction_le_one i x)))

/-- `L²` realization of the finite deterministic reference-kernel image. -/
def initializationGaussianChordReferenceKernelFiveTestActionL2
    (n r : ℕ) (i : Fin 5) : Lp ℝ 2 normalizedIntervalMeasure :=
  (initializationGaussianChordReferenceKernelFiveTestAction_memLpTwo n r i).toLp
    (initializationGaussianChordReferenceKernelFiveTestAction n r i)

/-- `L²` realization of the limiting reference-kernel image. -/
def diagonalGaussianChordReferenceLimitKernelFiveTestActionL2
    (i : Fin 5) : Lp ℝ 2 normalizedIntervalMeasure :=
  (diagonalGaussianChordReferenceLimitKernelFiveTestAction_memLpTwo i).toLp
    (diagonalGaussianChordReferenceLimitKernelFiveTestAction i)

theorem initializationGaussianChordReferenceKernelFiveTestActionL2_coeFn_ae
    (n r : ℕ) (i : Fin 5) :
    initializationGaussianChordReferenceKernelFiveTestActionL2 n r i =ᵐ[
      normalizedIntervalMeasure]
        initializationGaussianChordReferenceKernelFiveTestAction n r i :=
  (initializationGaussianChordReferenceKernelFiveTestAction_memLpTwo n r i).coeFn_toLp

theorem diagonalGaussianChordReferenceLimitKernelFiveTestActionL2_coeFn_ae
    (i : Fin 5) :
    diagonalGaussianChordReferenceLimitKernelFiveTestActionL2 i =ᵐ[
      normalizedIntervalMeasure]
        diagonalGaussianChordReferenceLimitKernelFiveTestAction i :=
  (diagonalGaussianChordReferenceLimitKernelFiveTestAction_memLpTwo i).coeFn_toLp

/-- Strong `L²` comparison: the squared image error is at most twice the
existing two-variable kernel `L¹` error. -/
theorem sq_norm_initializationGaussianChordReferenceKernelFiveTestActionL2_sub_limit_le
    (n r : ℕ) (i : Fin 5) :
    ‖initializationGaussianChordReferenceKernelFiveTestActionL2 n r i -
        diagonalGaussianChordReferenceLimitKernelFiveTestActionL2 i‖ ^ 2 ≤
      2 * gaussianChordReferenceKernelL1Error n r := by
  let ν : Measure ℝ := normalizedIntervalMeasure
  let Kf : ℝ × ℝ → ℝ := fun p ↦
    initializationOuterFeatureMatrixFiberGaussianChordReferenceKernel n r p.1 p.2
  let K : ℝ × ℝ → ℝ := fun p ↦
    diagonalGaussianChordReferenceLimitKernel p.1 p.2
  let D : ℝ × ℝ → ℝ := fun p ↦ |Kf p - K p|
  let A : ℝ → ℝ := fun x ↦ ∫ y, D (x, y) ∂ν
  have hKf : Measurable Kf :=
    measurable_initializationOuterFeatureMatrixFiberGaussianChordReferenceKernel n r
  have hK : Measurable K :=
    measurable_diagonalGaussianChordReferenceLimitKernel_pair_action
  have hDmeas : Measurable D := by
    change Measurable (fun p ↦ |(Kf - K) p|)
    simpa only [Real.norm_eq_abs] using (hKf.sub hK).norm
  have hD : Integrable D (ν.prod ν) := by
    apply Integrable.of_bound hDmeas.aestronglyMeasurable 1
    filter_upwards with p
    rw [Real.norm_eq_abs, abs_abs]
    dsimp only [D, Kf, K]
    apply (abs_le).2
    constructor <;> linarith
      [initializationOuterFeatureMatrixFiberGaussianChordReferenceKernel_nonneg n r p.1 p.2,
       initializationOuterFeatureMatrixFiberGaussianChordReferenceKernel_le_half n r p.1 p.2,
       diagonalGaussianChordReferenceLimitKernel_nonneg_action p.1 p.2,
       diagonalGaussianChordReferenceLimitKernel_le_half_action p.1 p.2]
  have hAint : Integrable A ν := by
    dsimp only [A]
    exact hD.integral_prod_left
  have hAnonneg (x : ℝ) : 0 ≤ A x := integral_nonneg fun _ ↦ abs_nonneg _
  have hDfiber (x : ℝ) : Integrable (fun y ↦ D (x, y)) ν := by
    apply Integrable.of_bound
      (hDmeas.comp (measurable_const.prodMk measurable_id) |>.aestronglyMeasurable) 1
    filter_upwards with y
    simp only [Real.norm_eq_abs, Function.comp_apply, id_eq]
    dsimp only [D, Kf, K]
    rw [abs_abs]
    apply (abs_le).2
    constructor <;> linarith
      [initializationOuterFeatureMatrixFiberGaussianChordReferenceKernel_nonneg n r x y,
       initializationOuterFeatureMatrixFiberGaussianChordReferenceKernel_le_half n r x y,
       diagonalGaussianChordReferenceLimitKernel_nonneg_action x y,
       diagonalGaussianChordReferenceLimitKernel_le_half_action x y]
  have hAle (x : ℝ) : A x ≤ 1 / 2 := by
    dsimp only [A]
    calc
      ∫ y, D (x, y) ∂ν ≤ ∫ _y, (1 / 2 : ℝ) ∂ν := by
        apply integral_mono_ae
        · exact hDfiber x
        · exact integrable_const _
        · exact Filter.Eventually.of_forall fun y ↦ by
            dsimp only [D, Kf, K]
            apply (abs_le).2
            constructor <;> linarith
              [initializationOuterFeatureMatrixFiberGaussianChordReferenceKernel_nonneg n r x y,
               initializationOuterFeatureMatrixFiberGaussianChordReferenceKernel_le_half n r x y,
               diagonalGaussianChordReferenceLimitKernel_nonneg_action x y,
               diagonalGaussianChordReferenceLimitKernel_le_half_action x y]
      _ = 1 / 2 := by simp [ν]
  have hfiniteInt (x : ℝ) : Integrable (fun y ↦ Kf (x, y) * trigonometricFiveTest i y) ν := by
    apply Integrable.of_bound
      ((hKf.comp (measurable_const.prodMk measurable_id)).mul
        (continuous_trigonometricFiveTest i).measurable |>.aestronglyMeasurable) 1
    filter_upwards with y
    change |Kf (x, y) * trigonometricFiveTest i y| ≤ 1
    rw [abs_mul]
    dsimp only [Kf]
    rw [abs_of_nonneg
      (initializationOuterFeatureMatrixFiberGaussianChordReferenceKernel_nonneg n r x y)]
    calc
      initializationOuterFeatureMatrixFiberGaussianChordReferenceKernel n r x y *
          |trigonometricFiveTest i y| ≤ (1 / 2 : ℝ) * 2 := by
        gcongr
        · exact initializationOuterFeatureMatrixFiberGaussianChordReferenceKernel_le_half n r x y
        · exact abs_trigonometricFiveTest_le_two i y
      _ = 1 := by norm_num
  have hlimitInt (x : ℝ) : Integrable (fun y ↦ K (x, y) * trigonometricFiveTest i y) ν := by
    apply Integrable.of_bound
      ((hK.comp (measurable_const.prodMk measurable_id)).mul
        (continuous_trigonometricFiveTest i).measurable |>.aestronglyMeasurable) 1
    filter_upwards with y
    change |K (x, y) * trigonometricFiveTest i y| ≤ 1
    rw [abs_mul]
    dsimp only [K]
    rw [abs_of_nonneg (diagonalGaussianChordReferenceLimitKernel_nonneg_action x y)]
    calc
      diagonalGaussianChordReferenceLimitKernel x y * |trigonometricFiveTest i y| ≤
          (1 / 2 : ℝ) * 2 := by
        gcongr
        · exact diagonalGaussianChordReferenceLimitKernel_le_half_action x y
        · exact abs_trigonometricFiveTest_le_two i y
      _ = 1 := by norm_num
  have hpoint (x : ℝ) :
      |initializationGaussianChordReferenceKernelFiveTestAction n r i x -
          diagonalGaussianChordReferenceLimitKernelFiveTestAction i x| ≤ 2 * A x := by
    unfold initializationGaussianChordReferenceKernelFiveTestAction
      diagonalGaussianChordReferenceLimitKernelFiveTestAction
    change |(∫ y, Kf (x, y) * trigonometricFiveTest i y ∂ν) -
      ∫ y, K (x, y) * trigonometricFiveTest i y ∂ν| ≤ 2 * A x
    rw [← integral_sub (hfiniteInt x) (hlimitInt x)]
    calc
      |∫ y, Kf (x, y) * trigonometricFiveTest i y -
          K (x, y) * trigonometricFiveTest i y ∂ν| ≤
          ∫ y, |Kf (x, y) * trigonometricFiveTest i y -
            K (x, y) * trigonometricFiveTest i y| ∂ν :=
        abs_integral_le_integral_abs
      _ ≤ ∫ y, 2 * D (x, y) ∂ν := by
        apply integral_mono_ae
        · exact (hfiniteInt x).sub (hlimitInt x) |>.abs
        · exact (hDfiber x).const_mul 2
        · exact Filter.Eventually.of_forall fun y ↦ by
            change |Kf (x, y) * trigonometricFiveTest i y -
              K (x, y) * trigonometricFiveTest i y| ≤ 2 * D (x, y)
            rw [← sub_mul, abs_mul]
            change |Kf (x, y) - K (x, y)| * |trigonometricFiveTest i y| ≤
              2 * |Kf (x, y) - K (x, y)|
            rw [mul_comm 2]
            exact mul_le_mul_of_nonneg_left
              (abs_trigonometricFiveTest_le_two i y) (abs_nonneg _)
      _ = 2 * A x := by
        rw [integral_const_mul]
  have hpointSq (x : ℝ) :
      |initializationGaussianChordReferenceKernelFiveTestAction n r i x -
          diagonalGaussianChordReferenceLimitKernelFiveTestAction i x| ^ 2 ≤ 2 * A x := by
    calc
      |initializationGaussianChordReferenceKernelFiveTestAction n r i x -
          diagonalGaussianChordReferenceLimitKernelFiveTestAction i x| ^ 2 ≤
          (2 * A x) ^ 2 :=
        (sq_le_sq₀ (abs_nonneg _) (mul_nonneg (by norm_num) (hAnonneg x))).mpr (hpoint x)
      _ ≤ 2 * A x := by nlinarith [hAnonneg x, hAle x]
  have hrawSq : Integrable (fun x ↦
      |initializationGaussianChordReferenceKernelFiveTestAction n r i x -
        diagonalGaussianChordReferenceLimitKernelFiveTestAction i x| ^ 2) ν := by
    have hmeasRaw :=
      (((measurable_initializationGaussianChordReferenceKernelFiveTestAction n r i).sub
        (measurable_diagonalGaussianChordReferenceLimitKernelFiveTestAction i)).norm.pow_const 2)
    apply Integrable.of_bound hmeasRaw.aestronglyMeasurable 4
    filter_upwards with x
    simp only [Real.norm_eq_abs, Pi.sub_apply]
    rw [abs_of_nonneg (sq_nonneg _)]
    have hf := abs_initializationGaussianChordReferenceKernelFiveTestAction_le_one n r i x
    have hl := abs_diagonalGaussianChordReferenceLimitKernelFiveTestAction_le_one i x
    have hdiff :
        |initializationGaussianChordReferenceKernelFiveTestAction n r i x -
          diagonalGaussianChordReferenceLimitKernelFiveTestAction i x| ≤ 2 := by
      calc
        |initializationGaussianChordReferenceKernelFiveTestAction n r i x -
            diagonalGaussianChordReferenceLimitKernelFiveTestAction i x| ≤
            |initializationGaussianChordReferenceKernelFiveTestAction n r i x| +
              |diagonalGaussianChordReferenceLimitKernelFiveTestAction i x| :=
          abs_sub _ _
        _ ≤ 2 := by linarith
    nlinarith [abs_nonneg
      (initializationGaussianChordReferenceKernelFiveTestAction n r i x -
        diagonalGaussianChordReferenceLimitKernelFiveTestAction i x)]
  have hintegral :
      ∫ x, |initializationGaussianChordReferenceKernelFiveTestAction n r i x -
          diagonalGaussianChordReferenceLimitKernelFiveTestAction i x| ^ 2 ∂ν ≤
        2 * gaussianChordReferenceKernelL1Error n r := by
    calc
      ∫ x, |initializationGaussianChordReferenceKernelFiveTestAction n r i x -
          diagonalGaussianChordReferenceLimitKernelFiveTestAction i x| ^ 2 ∂ν ≤
          ∫ x, 2 * A x ∂ν := by
        exact integral_mono hrawSq (hAint.const_mul 2) hpointSq
      _ = 2 * ∫ x, A x ∂ν := integral_const_mul 2 A
      _ = 2 * ∫ p, D p ∂ν.prod ν := by rw [integral_prod _ hD]
      _ = 2 * gaussianChordReferenceKernelL1Error n r := by
        rfl
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  calc
    ∫ x,
        inner ℝ
          ((initializationGaussianChordReferenceKernelFiveTestActionL2 n r i -
            diagonalGaussianChordReferenceLimitKernelFiveTestActionL2 i) x)
          ((initializationGaussianChordReferenceKernelFiveTestActionL2 n r i -
            diagonalGaussianChordReferenceLimitKernelFiveTestActionL2 i) x) ∂ν =
        ∫ x, |initializationGaussianChordReferenceKernelFiveTestAction n r i x -
          diagonalGaussianChordReferenceLimitKernelFiveTestAction i x| ^ 2 ∂ν := by
      apply integral_congr_ae
      filter_upwards
        [Lp.coeFn_sub (initializationGaussianChordReferenceKernelFiveTestActionL2 n r i)
          (diagonalGaussianChordReferenceLimitKernelFiveTestActionL2 i),
        initializationGaussianChordReferenceKernelFiveTestActionL2_coeFn_ae n r i,
        diagonalGaussianChordReferenceLimitKernelFiveTestActionL2_coeFn_ae i] with x hsub hf hl
      rw [hsub]
      simp only [Pi.sub_apply]
      rw [hf, hl, Real.inner_apply]
      simpa only [pow_two] using
        (sq_abs (initializationGaussianChordReferenceKernelFiveTestAction n r i x -
          diagonalGaussianChordReferenceLimitKernelFiveTestAction i x)).symm
    _ ≤ 2 * gaussianChordReferenceKernelL1Error n r := hintegral

/-- Square-root form of the strong finite-to-limit image comparison. -/
theorem norm_initializationGaussianChordReferenceKernelFiveTestActionL2_sub_limit_le
    (n r : ℕ) (i : Fin 5) :
    ‖initializationGaussianChordReferenceKernelFiveTestActionL2 n r i -
        diagonalGaussianChordReferenceLimitKernelFiveTestActionL2 i‖ ≤
      Real.sqrt (2 * gaussianChordReferenceKernelL1Error n r) := by
  have hsq :=
    sq_norm_initializationGaussianChordReferenceKernelFiveTestActionL2_sub_limit_le n r i
  have herr : 0 ≤ gaussianChordReferenceKernelL1Error n r := by
    unfold gaussianChordReferenceKernelL1Error
    exact integral_nonneg fun _ ↦ abs_nonneg _
  apply (sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mp
  rw [Real.sq_sqrt (mul_nonneg (by norm_num) herr)]
  exact hsq

end

end MMNNTrain
