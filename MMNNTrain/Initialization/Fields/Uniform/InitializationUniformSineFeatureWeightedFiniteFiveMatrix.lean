import MMNNTrain.Initialization.Covariance.InitializationOuterFeatureMatrixFiberGaussianChordReferenceFiveTestLimit
import MMNNTrain.Initialization.Fields.Uniform.InitializationUniformSineFeatureWeightedLimitFiveMatrix
import MMNNTrain.Scaffold.LinearAlgebra.FiniteFiveMatrixDeterminantLipschitz
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
The finite-width Gaussian-chord five-test matrix after multiplication by a
fixed continuous source section.

This is the finite analogue of
`diagonalGaussianChordReferenceWeightedFiveTestMatrixLimit`.  The entries and
determinant converge along diagonal widths.  Keeping the section fixed here
isolates the deterministic kernel transfer needed before the later uniform
point/chord-chart argument.
-/

namespace MMNNTrain

open Filter MeasureTheory Set Topology

noncomputable section

/-- The finite-width Gaussian-chord reference matrix weighted on both source
variables by one continuous section. -/
def initializationGaussianChordReferenceWeightedFiveTestMatrix
    (n r : ℕ) (v : C(Set.Icc (-1 : ℝ) 1, ℝ)) : Matrix (Fin 5) (Fin 5) ℝ :=
  fun i j ↦ ∫ p : ℝ × ℝ,
    initializationOuterFeatureMatrixFiberGaussianChordReferenceKernel n r p.1 p.2 *
      (uniformSineFeatureCompactDensityExtension v p.1 * trigonometricFiveTest i p.1) *
        (uniformSineFeatureCompactDensityExtension v p.2 * trigonometricFiveTest j p.2)
    ∂(normalizedIntervalMeasure.prod normalizedIntervalMeasure)

/-- The `L¹` error of the diagonal finite reference kernel on the normalized
source square.  This single scalar controls every section of norm at most one. -/
def diagonalGaussianChordReferenceKernelL1Error (t : ℕ) : ℝ :=
  ∫ p : ℝ × ℝ,
    |initializationOuterFeatureMatrixFiberGaussianChordReferenceKernel t t p.1 p.2 -
      diagonalGaussianChordReferenceLimitKernel p.1 p.2|
    ∂(normalizedIntervalMeasure.prod normalizedIntervalMeasure)

private theorem measurable_diagonalGaussianChordReferenceLimitKernel_pair :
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
      (Real.continuous_exp.comp (continuous_uniformSineFeatureInner.div_const 9))).div_const 2 |>.measurable

private theorem diagonalGaussianChordReferenceLimitKernel_nonneg_finiteTransfer
    (x y : ℝ) : 0 ≤ diagonalGaussianChordReferenceLimitKernel x y := by
  unfold diagonalGaussianChordReferenceLimitKernel
  positivity

private theorem diagonalGaussianChordReferenceLimitKernel_le_half_finiteTransfer
    (x y : ℝ) : diagonalGaussianChordReferenceLimitKernel x y ≤ 1 / 2 := by
  unfold diagonalGaussianChordReferenceLimitKernel
  apply (div_le_div_iff_of_pos_right (by norm_num : (0 : ℝ) < 2)).mpr
  exact Real.exp_le_one_iff.mpr (by
    have := uniformSineChordSqMean_nonneg x y
    linarith)

/-- The finite diagonal reference kernel converges to its limit in `L¹` on
the source square.  Pointwise convergence plus the common half-envelope is
enough; no uniform pointwise kernel estimate is required. -/
theorem tendsto_diagonalGaussianChordReferenceKernelL1Error_zero :
    Tendsto diagonalGaussianChordReferenceKernelL1Error atTop (𝓝 0) := by
  let ν : Measure ℝ := normalizedIntervalMeasure
  let F : ℕ → ℝ × ℝ → ℝ := fun t p ↦
    |initializationOuterFeatureMatrixFiberGaussianChordReferenceKernel t t p.1 p.2 -
      diagonalGaussianChordReferenceLimitKernel p.1 p.2|
  let _ : IsFiniteMeasure ν := ⟨by
    dsimp only [ν]
    rw [normalizedIntervalMeasure_univ]
    norm_num⟩
  have hDint : Integrable (fun _ : ℝ × ℝ ↦ (1 : ℝ)) (ν.prod ν) :=
    integrable_const _
  have hmeas (t : ℕ) : AEStronglyMeasurable (F t) (ν.prod ν) := by
    dsimp only [F, ν]
    have hsub :=
      (measurable_initializationOuterFeatureMatrixFiberGaussianChordReferenceKernel t t).sub
        measurable_diagonalGaussianChordReferenceLimitKernel_pair
    simpa only [Pi.sub_apply, Real.norm_eq_abs] using hsub.norm.aestronglyMeasurable
  have hbound (t : ℕ) (p : ℝ × ℝ) : ‖F t p‖ ≤ 1 := by
    dsimp only [F]
    rw [Real.norm_eq_abs, abs_abs]
    apply (abs_le).2
    constructor <;> linarith
      [initializationOuterFeatureMatrixFiberGaussianChordReferenceKernel_nonneg t t p.1 p.2,
       initializationOuterFeatureMatrixFiberGaussianChordReferenceKernel_le_half t t p.1 p.2,
       diagonalGaussianChordReferenceLimitKernel_nonneg_finiteTransfer p.1 p.2,
       diagonalGaussianChordReferenceLimitKernel_le_half_finiteTransfer p.1 p.2]
  have hlim (p : ℝ × ℝ) : Tendsto (fun t : ℕ ↦ F t p) atTop (𝓝 0) := by
    have hsub := (tendsto_diagonalGaussianChordReferenceKernel p.1 p.2).sub_const
      (diagonalGaussianChordReferenceLimitKernel p.1 p.2)
    have habs := hsub.abs
    simpa only [F, sub_self, abs_zero] using habs
  have hintegral : Tendsto (fun t : ℕ ↦ ∫ p, F t p ∂ν.prod ν) atTop
      (𝓝 (∫ _p : ℝ × ℝ, (0 : ℝ) ∂ν.prod ν)) := by
    apply tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ)) hmeas hDint
    · intro t
      exact Eventually.of_forall fun p ↦ hbound t p
    · exact Eventually.of_forall hlim
  change Tendsto (fun t : ℕ ↦ ∫ p : ℝ × ℝ,
    |initializationOuterFeatureMatrixFiberGaussianChordReferenceKernel t t p.1 p.2 -
      diagonalGaussianChordReferenceLimitKernel p.1 p.2|
    ∂(normalizedIntervalMeasure.prod normalizedIntervalMeasure)) atTop (𝓝 0)
  simpa only [F, ν, integral_zero] using hintegral

private theorem integrable_initializationGaussianChordReferenceWeightedFiveTestMatrix_entry
    (n r : ℕ) (v : C(Set.Icc (-1 : ℝ) 1, ℝ)) (i j : Fin 5) :
    Integrable (fun p : ℝ × ℝ ↦
      initializationOuterFeatureMatrixFiberGaussianChordReferenceKernel n r p.1 p.2 *
        (uniformSineFeatureCompactDensityExtension v p.1 * trigonometricFiveTest i p.1) *
          (uniformSineFeatureCompactDensityExtension v p.2 * trigonometricFiveTest j p.2))
      (normalizedIntervalMeasure.prod normalizedIntervalMeasure) := by
  let _ : IsFiniteMeasure normalizedIntervalMeasure :=
    ⟨by rw [normalizedIntervalMeasure_univ]; norm_num⟩
  have hmeas : Measurable (fun p : ℝ × ℝ ↦
      initializationOuterFeatureMatrixFiberGaussianChordReferenceKernel n r p.1 p.2 *
        (uniformSineFeatureCompactDensityExtension v p.1 * trigonometricFiveTest i p.1) *
          (uniformSineFeatureCompactDensityExtension v p.2 * trigonometricFiveTest j p.2)) :=
    ((measurable_initializationOuterFeatureMatrixFiberGaussianChordReferenceKernel n r).mul
      ((continuous_uniformSineFeatureCompactDensityExtension v).measurable.comp measurable_fst
        |>.mul ((continuous_trigonometricFiveTest i).measurable.comp measurable_fst))).mul
      ((continuous_uniformSineFeatureCompactDensityExtension v).measurable.comp measurable_snd
        |>.mul ((continuous_trigonometricFiveTest j).measurable.comp measurable_snd))
  apply Integrable.of_bound hmeas.aestronglyMeasurable (2 * ‖v‖ ^ 2)
  filter_upwards with p
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_mul,
    abs_of_nonneg
      (initializationOuterFeatureMatrixFiberGaussianChordReferenceKernel_nonneg
        n r p.1 p.2)]
  calc
    initializationOuterFeatureMatrixFiberGaussianChordReferenceKernel n r p.1 p.2 *
          (|uniformSineFeatureCompactDensityExtension v p.1| *
            |trigonometricFiveTest i p.1|) *
          (|uniformSineFeatureCompactDensityExtension v p.2| *
            |trigonometricFiveTest j p.2|) ≤
        (1 / 2 : ℝ) * (‖v‖ * 2) * (‖v‖ * 2) := by
      gcongr
      · exact initializationOuterFeatureMatrixFiberGaussianChordReferenceKernel_le_half
          n r p.1 p.2
      · exact abs_uniformSineFeatureCompactDensityExtension_le_norm v p.1
      · exact abs_trigonometricFiveTest_le_two i p.1
      · exact abs_uniformSineFeatureCompactDensityExtension_le_norm v p.2
      · exact abs_trigonometricFiveTest_le_two j p.2
    _ = 2 * ‖v‖ ^ 2 := by ring

/-- The single kernel `L¹` error controls every entry uniformly over all
continuous sections in the unit ball. -/
theorem abs_diagonalGaussianChordReferenceWeightedFiveTestMatrix_sub_limit_le
    (t : ℕ) (v : C(Set.Icc (-1 : ℝ) 1, ℝ)) (hv : ‖v‖ ≤ 1) (i j : Fin 5) :
    |initializationGaussianChordReferenceWeightedFiveTestMatrix t t v i j -
        diagonalGaussianChordReferenceWeightedFiveTestMatrixLimit v i j| ≤
      4 * diagonalGaussianChordReferenceKernelL1Error t := by
  let ν : Measure ℝ := normalizedIntervalMeasure
  let Kt : ℝ × ℝ → ℝ := fun p ↦
    initializationOuterFeatureMatrixFiberGaussianChordReferenceKernel t t p.1 p.2
  let K : ℝ × ℝ → ℝ := fun p ↦
    diagonalGaussianChordReferenceLimitKernel p.1 p.2
  let w : ℝ × ℝ → ℝ := fun p ↦
    (uniformSineFeatureCompactDensityExtension v p.1 * trigonometricFiveTest i p.1) *
      (uniformSineFeatureCompactDensityExtension v p.2 * trigonometricFiveTest j p.2)
  let _ : IsFiniteMeasure ν := ⟨by
    dsimp only [ν]
    rw [normalizedIntervalMeasure_univ]
    norm_num⟩
  have hfinite : Integrable (fun p ↦ Kt p * w p) (ν.prod ν) := by
    simpa only [Kt, w, ν, mul_assoc] using
      integrable_initializationGaussianChordReferenceWeightedFiveTestMatrix_entry
        t t v i j
  have hlimit_meas : Measurable (fun p ↦ K p * w p) := by
    dsimp only [K, w]
    have hleft : Measurable (fun p : ℝ × ℝ ↦
        uniformSineFeatureCompactDensityExtension v p.1 *
          trigonometricFiveTest i p.1) :=
      ((continuous_uniformSineFeatureCompactDensityExtension v).measurable.comp measurable_fst).mul
        ((continuous_trigonometricFiveTest i).measurable.comp measurable_fst)
    have hright : Measurable (fun p : ℝ × ℝ ↦
        uniformSineFeatureCompactDensityExtension v p.2 *
          trigonometricFiveTest j p.2) :=
      ((continuous_uniformSineFeatureCompactDensityExtension v).measurable.comp measurable_snd).mul
        ((continuous_trigonometricFiveTest j).measurable.comp measurable_snd)
    exact measurable_diagonalGaussianChordReferenceLimitKernel_pair.mul (hleft.mul hright)
  have hlimit : Integrable (fun p ↦ K p * w p) (ν.prod ν) := by
    apply Integrable.of_bound hlimit_meas.aestronglyMeasurable 2
    filter_upwards with p
    dsimp only [K, w]
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_mul,
      abs_of_nonneg
        (diagonalGaussianChordReferenceLimitKernel_nonneg_finiteTransfer p.1 p.2)]
    calc
      diagonalGaussianChordReferenceLimitKernel p.1 p.2 *
            ((|uniformSineFeatureCompactDensityExtension v p.1| *
              |trigonometricFiveTest i p.1|) *
            (|uniformSineFeatureCompactDensityExtension v p.2| *
              |trigonometricFiveTest j p.2|)) ≤
          (1 / 2 : ℝ) * ((1 * 2) * (1 * 2)) := by
        gcongr
        · exact diagonalGaussianChordReferenceLimitKernel_le_half_finiteTransfer p.1 p.2
        · exact (abs_uniformSineFeatureCompactDensityExtension_le_norm v p.1).trans hv
        · exact abs_trigonometricFiveTest_le_two i p.1
        · exact (abs_uniformSineFeatureCompactDensityExtension_le_norm v p.2).trans hv
        · exact abs_trigonometricFiveTest_le_two j p.2
      _ = 2 := by norm_num
  have herr_meas : Measurable (fun p ↦ |Kt p - K p|) := by
    have hsub :=
      (measurable_initializationOuterFeatureMatrixFiberGaussianChordReferenceKernel t t).sub
        measurable_diagonalGaussianChordReferenceLimitKernel_pair
    simpa only [Kt, K, Pi.sub_apply, Real.norm_eq_abs] using hsub.norm
  have herr : Integrable (fun p ↦ |Kt p - K p|) (ν.prod ν) := by
    apply Integrable.of_bound herr_meas.aestronglyMeasurable 1
    filter_upwards with p
    rw [Real.norm_eq_abs, abs_abs]
    apply (abs_le).2
    constructor <;> dsimp only [Kt, K] <;> linarith
      [initializationOuterFeatureMatrixFiberGaussianChordReferenceKernel_nonneg t t p.1 p.2,
       initializationOuterFeatureMatrixFiberGaussianChordReferenceKernel_le_half t t p.1 p.2,
       diagonalGaussianChordReferenceLimitKernel_nonneg_finiteTransfer p.1 p.2,
       diagonalGaussianChordReferenceLimitKernel_le_half_finiteTransfer p.1 p.2]
  have hmain : |(∫ p, Kt p * w p ∂ν.prod ν) - (∫ p, K p * w p ∂ν.prod ν)| ≤
      4 * diagonalGaussianChordReferenceKernelL1Error t := by
    rw [← integral_sub hfinite hlimit]
    calc
      |∫ p, Kt p * w p - K p * w p ∂ν.prod ν| ≤
        ∫ p, |Kt p * w p - K p * w p| ∂ν.prod ν :=
        abs_integral_le_integral_abs
      _ ≤ ∫ p, 4 * |Kt p - K p| ∂ν.prod ν := by
        apply integral_mono_ae (hfinite.sub hlimit).abs (herr.const_mul 4)
        filter_upwards with p
        have hwleft :
          |uniformSineFeatureCompactDensityExtension v p.1 *
            trigonometricFiveTest i p.1| ≤ 2 := by
          rw [abs_mul]
          calc
            |uniformSineFeatureCompactDensityExtension v p.1| *
                |trigonometricFiveTest i p.1| ≤ 1 * 2 := by
              gcongr
              exact (abs_uniformSineFeatureCompactDensityExtension_le_norm v p.1).trans hv
              exact abs_trigonometricFiveTest_le_two i p.1
            _ = 2 := by norm_num
        have hwright :
          |uniformSineFeatureCompactDensityExtension v p.2 *
            trigonometricFiveTest j p.2| ≤ 2 := by
          rw [abs_mul]
          calc
            |uniformSineFeatureCompactDensityExtension v p.2| *
                |trigonometricFiveTest j p.2| ≤ 1 * 2 := by
              gcongr
              exact (abs_uniformSineFeatureCompactDensityExtension_le_norm v p.2).trans hv
              exact abs_trigonometricFiveTest_le_two j p.2
            _ = 2 := by norm_num
        change |Kt p * w p - K p * w p| ≤ 4 * |Kt p - K p|
        rw [← sub_mul, abs_mul]
        have hw : |w p| ≤ 4 := by
          dsimp only [w]
          rw [abs_mul]
          nlinarith [abs_nonneg
            (uniformSineFeatureCompactDensityExtension v p.1 *
              trigonometricFiveTest i p.1),
            abs_nonneg
              (uniformSineFeatureCompactDensityExtension v p.2 *
                trigonometricFiveTest j p.2)]
        calc
          |Kt p - K p| * |w p| ≤ |Kt p - K p| * 4 := by gcongr
          _ = 4 * |Kt p - K p| := by ring
      _ = 4 * diagonalGaussianChordReferenceKernelL1Error t := by
        rw [integral_const_mul]
        rfl
  simpa only [initializationGaussianChordReferenceWeightedFiveTestMatrix,
    diagonalGaussianChordReferenceWeightedFiveTestMatrixLimit, Kt, K, w, ν, mul_assoc]
    using hmain

/-- Unit sections keep every finite weighted reference entry in the fixed
interval `[-2,2]`. -/
theorem abs_initializationGaussianChordReferenceWeightedFiveTestMatrix_le_two
    (n r : ℕ) (v : C(Set.Icc (-1 : ℝ) 1, ℝ)) (hv : ‖v‖ ≤ 1) (i j : Fin 5) :
    |initializationGaussianChordReferenceWeightedFiveTestMatrix n r v i j| ≤ 2 := by
  let ν : Measure ℝ := normalizedIntervalMeasure
  let _ : IsFiniteMeasure ν := ⟨by
    dsimp only [ν]
    rw [normalizedIntervalMeasure_univ]
    norm_num⟩
  rw [initializationGaussianChordReferenceWeightedFiveTestMatrix, ← Real.norm_eq_abs]
  calc
    ‖∫ p : ℝ × ℝ,
        initializationOuterFeatureMatrixFiberGaussianChordReferenceKernel n r p.1 p.2 *
          (uniformSineFeatureCompactDensityExtension v p.1 * trigonometricFiveTest i p.1) *
          (uniformSineFeatureCompactDensityExtension v p.2 * trigonometricFiveTest j p.2)
        ∂ν.prod ν‖ ≤ 2 * (ν.prod ν).real Set.univ :=
      norm_integral_le_of_norm_le_const (by
        filter_upwards with p
        rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_mul,
          abs_of_nonneg
            (initializationOuterFeatureMatrixFiberGaussianChordReferenceKernel_nonneg
              n r p.1 p.2)]
        calc
          initializationOuterFeatureMatrixFiberGaussianChordReferenceKernel n r p.1 p.2 *
                (|uniformSineFeatureCompactDensityExtension v p.1| *
                  |trigonometricFiveTest i p.1|) *
                (|uniformSineFeatureCompactDensityExtension v p.2| *
                  |trigonometricFiveTest j p.2|) ≤
              (1 / 2 : ℝ) * (1 * 2) * (1 * 2) := by
            gcongr
            · exact initializationOuterFeatureMatrixFiberGaussianChordReferenceKernel_le_half
                n r p.1 p.2
            · exact (abs_uniformSineFeatureCompactDensityExtension_le_norm v p.1).trans hv
            · exact abs_trigonometricFiveTest_le_two i p.1
            · exact (abs_uniformSineFeatureCompactDensityExtension_le_norm v p.2).trans hv
            · exact abs_trigonometricFiveTest_le_two j p.2
          _ = 2 := by norm_num)
    _ = 2 := by
      dsimp only [ν]
      simp [Measure.real]

/-- Unit sections keep every limiting weighted reference entry in the same
fixed interval `[-2,2]`. -/
theorem abs_diagonalGaussianChordReferenceWeightedFiveTestMatrixLimit_le_two
    (v : C(Set.Icc (-1 : ℝ) 1, ℝ)) (hv : ‖v‖ ≤ 1) (i j : Fin 5) :
    |diagonalGaussianChordReferenceWeightedFiveTestMatrixLimit v i j| ≤ 2 := by
  let ν : Measure ℝ := normalizedIntervalMeasure
  let _ : IsFiniteMeasure ν := ⟨by
    dsimp only [ν]
    rw [normalizedIntervalMeasure_univ]
    norm_num⟩
  rw [diagonalGaussianChordReferenceWeightedFiveTestMatrixLimit, ← Real.norm_eq_abs]
  calc
    ‖∫ p : ℝ × ℝ,
        diagonalGaussianChordReferenceLimitKernel p.1 p.2 *
          (uniformSineFeatureCompactDensityExtension v p.1 * trigonometricFiveTest i p.1) *
          (uniformSineFeatureCompactDensityExtension v p.2 * trigonometricFiveTest j p.2)
        ∂ν.prod ν‖ ≤ 2 * (ν.prod ν).real Set.univ :=
      norm_integral_le_of_norm_le_const (by
        filter_upwards with p
        rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_mul,
          abs_of_nonneg
            (diagonalGaussianChordReferenceLimitKernel_nonneg_finiteTransfer p.1 p.2)]
        calc
          diagonalGaussianChordReferenceLimitKernel p.1 p.2 *
                (|uniformSineFeatureCompactDensityExtension v p.1| *
                  |trigonometricFiveTest i p.1|) *
                (|uniformSineFeatureCompactDensityExtension v p.2| *
                  |trigonometricFiveTest j p.2|) ≤
              (1 / 2 : ℝ) * (1 * 2) * (1 * 2) := by
            gcongr
            · exact diagonalGaussianChordReferenceLimitKernel_le_half_finiteTransfer p.1 p.2
            · exact (abs_uniformSineFeatureCompactDensityExtension_le_norm v p.1).trans hv
            · exact abs_trigonometricFiveTest_le_two i p.1
            · exact (abs_uniformSineFeatureCompactDensityExtension_le_norm v p.2).trans hv
            · exact abs_trigonometricFiveTest_le_two j p.2
          _ = 2 := by norm_num)
    _ = 2 := by
      dsimp only [ν]
      simp [Measure.real]

/-- Consequently the entry error tends to zero uniformly over the unit ball
of continuous source sections. -/
theorem eventually_forall_unitSection_abs_weightedFiveTestMatrix_sub_limit_lt
    {rho : ℝ} (hrho : 0 < rho) :
    ∀ᶠ t : ℕ in atTop, ∀ v : C(Set.Icc (-1 : ℝ) 1, ℝ), ‖v‖ ≤ 1 → ∀ i j,
      |initializationGaussianChordReferenceWeightedFiveTestMatrix t t v i j -
        diagonalGaussianChordReferenceWeightedFiveTestMatrixLimit v i j| < rho := by
  have hfour : Tendsto (fun t ↦ 4 * diagonalGaussianChordReferenceKernelL1Error t)
      atTop (𝓝 0) := by
    simpa only [mul_zero] using
      (tendsto_const_nhds : Tendsto (fun _ : ℕ ↦ (4 : ℝ)) atTop (𝓝 4)).mul
        tendsto_diagonalGaussianChordReferenceKernelL1Error_zero
  filter_upwards [hfour.eventually (Iio_mem_nhds hrho)] with t ht
  intro v hv i j
  exact (abs_diagonalGaussianChordReferenceWeightedFiveTestMatrix_sub_limit_le
    t v hv i j).trans_lt ht

/-- A positive determinant floor shared by any family of unit sections is
eventually inherited, uniformly over that family, by the finite-width
weighted references. -/
theorem eventually_forall_unitSection_weightedFiveTestMatrix_det_lower_of_limit
    {d : ℝ} (hd : 0 < d) :
    ∀ᶠ t : ℕ in atTop, ∀ v : C(Set.Icc (-1 : ℝ) 1, ℝ), ‖v‖ ≤ 1 →
      d ≤ (diagonalGaussianChordReferenceWeightedFiveTestMatrixLimit v).det →
      d / 2 ≤ (initializationGaussianChordReferenceWeightedFiveTestMatrix t t v).det := by
  let rho : ℝ := d / 19200
  have hrho : 0 < rho := by
    dsimp only [rho]
    positivity
  filter_upwards [
    eventually_forall_unitSection_abs_weightedFiveTestMatrix_sub_limit_lt hrho]
    with t ht
  intro v hv hdet
  let A := diagonalGaussianChordReferenceWeightedFiveTestMatrixLimit v
  let B := initializationGaussianChordReferenceWeightedFiveTestMatrix t t v
  have hstable := det_lower_of_entrywise_abs_le A B
    (C := 2) (rho := rho) (d := d) (by norm_num) hrho.le
    (fun i j ↦ abs_diagonalGaussianChordReferenceWeightedFiveTestMatrixLimit_le_two
      v hv i j)
    (fun i j ↦ abs_initializationGaussianChordReferenceWeightedFiveTestMatrix_le_two
      t t v hv i j)
    (fun i j ↦ (ht v hv i j).le) hdet
  dsimp only [A, B] at hstable ⊢
  have hloss : 600 * rho * (2 : ℝ) ^ 4 = d / 2 := by
    dsimp only [rho]
    ring
  rw [hloss] at hstable
  linarith

/-- For a fixed continuous section, each finite weighted reference entry
converges to the corresponding limiting weighted entry. -/
theorem tendsto_diagonalGaussianChordReferenceWeightedFiveTestMatrix_apply
    (v : C(Set.Icc (-1 : ℝ) 1, ℝ)) (i j : Fin 5) :
    Tendsto (fun t : ℕ ↦
      initializationGaussianChordReferenceWeightedFiveTestMatrix t t v i j)
      atTop (𝓝 (diagonalGaussianChordReferenceWeightedFiveTestMatrixLimit v i j)) := by
  let ν : Measure ℝ := normalizedIntervalMeasure
  let F : ℕ → ℝ × ℝ → ℝ := fun t p ↦
    initializationOuterFeatureMatrixFiberGaussianChordReferenceKernel t t p.1 p.2 *
      (uniformSineFeatureCompactDensityExtension v p.1 * trigonometricFiveTest i p.1) *
        (uniformSineFeatureCompactDensityExtension v p.2 * trigonometricFiveTest j p.2)
  let f : ℝ × ℝ → ℝ := fun p ↦
    diagonalGaussianChordReferenceLimitKernel p.1 p.2 *
      (uniformSineFeatureCompactDensityExtension v p.1 * trigonometricFiveTest i p.1) *
        (uniformSineFeatureCompactDensityExtension v p.2 * trigonometricFiveTest j p.2)
  let _ : IsFiniteMeasure ν := ⟨by
    dsimp only [ν]
    rw [normalizedIntervalMeasure_univ]
    norm_num⟩
  have hDint : Integrable (fun _ : ℝ × ℝ ↦ 2 * ‖v‖ ^ 2) (ν.prod ν) :=
    integrable_const _
  have hmeas (t : ℕ) : AEStronglyMeasurable (F t) (ν.prod ν) := by
    dsimp only [F, ν]
    exact (integrable_initializationGaussianChordReferenceWeightedFiveTestMatrix_entry
      t t v i j).aestronglyMeasurable
  have hbound (t : ℕ) (p : ℝ × ℝ) : ‖F t p‖ ≤ 2 * ‖v‖ ^ 2 := by
    dsimp only [F]
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_mul,
      abs_of_nonneg
        (initializationOuterFeatureMatrixFiberGaussianChordReferenceKernel_nonneg
          t t p.1 p.2)]
    calc
      initializationOuterFeatureMatrixFiberGaussianChordReferenceKernel t t p.1 p.2 *
            (|uniformSineFeatureCompactDensityExtension v p.1| *
              |trigonometricFiveTest i p.1|) *
            (|uniformSineFeatureCompactDensityExtension v p.2| *
              |trigonometricFiveTest j p.2|) ≤
          (1 / 2 : ℝ) * (‖v‖ * 2) * (‖v‖ * 2) := by
        gcongr
        · exact initializationOuterFeatureMatrixFiberGaussianChordReferenceKernel_le_half
            t t p.1 p.2
        · exact abs_uniformSineFeatureCompactDensityExtension_le_norm v p.1
        · exact abs_trigonometricFiveTest_le_two i p.1
        · exact abs_uniformSineFeatureCompactDensityExtension_le_norm v p.2
        · exact abs_trigonometricFiveTest_le_two j p.2
      _ = 2 * ‖v‖ ^ 2 := by ring
  have hlim (p : ℝ × ℝ) : Tendsto (fun t : ℕ ↦ F t p) atTop (𝓝 (f p)) := by
    dsimp only [F, f]
    exact ((tendsto_diagonalGaussianChordReferenceKernel p.1 p.2).mul_const
      (uniformSineFeatureCompactDensityExtension v p.1 * trigonometricFiveTest i p.1))
      |>.mul_const
        (uniformSineFeatureCompactDensityExtension v p.2 * trigonometricFiveTest j p.2)
  have hintegral : Tendsto (fun t : ℕ ↦ ∫ p, F t p ∂ν.prod ν) atTop
      (𝓝 (∫ p, f p ∂ν.prod ν)) := by
    apply tendsto_integral_of_dominated_convergence
      (fun _ ↦ 2 * ‖v‖ ^ 2) hmeas hDint
    · intro t
      exact Eventually.of_forall fun p ↦ hbound t p
    · exact Eventually.of_forall hlim
  simpa only [initializationGaussianChordReferenceWeightedFiveTestMatrix,
    diagonalGaussianChordReferenceWeightedFiveTestMatrixLimit, F, f, ν] using hintegral

/-- The finite weighted reference matrices converge for every fixed
continuous section. -/
theorem tendsto_diagonalGaussianChordReferenceWeightedFiveTestMatrix
    (v : C(Set.Icc (-1 : ℝ) 1, ℝ)) :
    Tendsto (fun t : ℕ ↦ initializationGaussianChordReferenceWeightedFiveTestMatrix t t v)
      atTop (𝓝 (diagonalGaussianChordReferenceWeightedFiveTestMatrixLimit v)) := by
  apply tendsto_pi_nhds.2
  intro i
  apply tendsto_pi_nhds.2
  intro j
  exact tendsto_diagonalGaussianChordReferenceWeightedFiveTestMatrix_apply v i j

/-- Determinants of the finite weighted references converge for every fixed
continuous section. -/
theorem tendsto_diagonalGaussianChordReferenceWeightedFiveTestMatrix_det
    (v : C(Set.Icc (-1 : ℝ) 1, ℝ)) :
    Tendsto (fun t : ℕ ↦
      (initializationGaussianChordReferenceWeightedFiveTestMatrix t t v).det)
      atTop (𝓝 (diagonalGaussianChordReferenceWeightedFiveTestMatrixLimit v).det) := by
  have hdet : Continuous (fun M : Matrix (Fin 5) (Fin 5) ℝ ↦ M.det) :=
    Continuous.matrix_det continuous_id
  have hdet_at : Tendsto (fun M : Matrix (Fin 5) (Fin 5) ℝ ↦ M.det)
      (𝓝 (diagonalGaussianChordReferenceWeightedFiveTestMatrixLimit v))
      (𝓝 (diagonalGaussianChordReferenceWeightedFiveTestMatrixLimit v).det) :=
    hdet.tendsto (diagonalGaussianChordReferenceWeightedFiveTestMatrixLimit v)
  apply hdet_at.comp
  exact tendsto_diagonalGaussianChordReferenceWeightedFiveTestMatrix v

/-- Any strict lower bound for a fixed limiting weighted determinant is
eventually inherited by the finite-width weighted references. -/
theorem eventually_diagonalGaussianChordReferenceWeightedFiveTest_det_lower_of_limit_det_lt
    (v : C(Set.Icc (-1 : ℝ) 1, ℝ)) {d : ℝ}
    (hd : d < (diagonalGaussianChordReferenceWeightedFiveTestMatrixLimit v).det) :
    ∀ᶠ t : ℕ in atTop,
      d ≤ (initializationGaussianChordReferenceWeightedFiveTestMatrix t t v).det := by
  filter_upwards [
    (tendsto_diagonalGaussianChordReferenceWeightedFiveTestMatrix_det v).eventually
      (Ioi_mem_nhds hd)] with t ht
  exact ht.le

end

end MMNNTrain
