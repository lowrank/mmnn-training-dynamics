import MMNNTrain.Initialization.Fields.Uniform.InitializationUniformSineFeatureFiniteTripleKernelFiveMatrixUniformMargin
import MMNNTrain.Initialization.Fields.Uniform.InitializationUniformSineFeatureWeightedFiniteFiveMatrixIndependentMargin
import MMNNTrain.Initialization.Covariance.InitializationOuterFeatureMatrixFiberGaussianChordReferenceFiveTestCofinalLimit

/-!
# Two-width finite triple-kernel reference matrices

The finite reference for `K M_v K M_v K` naturally depends on the hidden
width and hidden rank independently.  This module removes the diagonal
specialization and proves convergence, entry comparison, and a uniform
positive determinant margin along every pair of cofinal width schedules.
-/

namespace MMNNTrain

open Filter MeasureTheory Set Topology

noncomputable section

private abbrev generalSourceFourMeasure : Measure ((ℝ × ℝ) × (ℝ × ℝ)) :=
  (normalizedIntervalMeasure.prod normalizedIntervalMeasure).prod
    (normalizedIntervalMeasure.prod normalizedIntervalMeasure)

/-- Product of the three finite Gaussian-chord kernels at independent width
and rank. -/
def generalFiniteTripleKernelProduct
    (n r : ℕ) (q : (ℝ × ℝ) × (ℝ × ℝ)) : ℝ :=
  initializationOuterFeatureMatrixFiberGaussianChordReferenceKernel n r q.1.1 q.1.2 *
    (initializationOuterFeatureMatrixFiberGaussianChordReferenceKernel n r q.1.1 q.2.1 *
      initializationOuterFeatureMatrixFiberGaussianChordReferenceKernel n r q.1.2 q.2.2)

/-- Product of the corresponding three limiting Gaussian-chord kernels. -/
def generalLimitTripleKernelProduct (q : (ℝ × ℝ) × (ℝ × ℝ)) : ℝ :=
  diagonalGaussianChordReferenceLimitKernel q.1.1 q.1.2 *
    (diagonalGaussianChordReferenceLimitKernel q.1.1 q.2.1 *
      diagonalGaussianChordReferenceLimitKernel q.1.2 q.2.2)

/-- The section and five-test weight in the four-source-variable expansion. -/
def generalTripleKernelFiveWeight
    (v : C(Set.Icc (-1 : ℝ) 1, ℝ)) (i j : Fin 5)
    (q : (ℝ × ℝ) × (ℝ × ℝ)) : ℝ :=
  uniformSineFeatureCompactDensityExtension v q.1.1 *
    uniformSineFeatureCompactDensityExtension v q.1.2 *
      trigonometricFiveTest i q.2.1 * trigonometricFiveTest j q.2.2

/-- The deterministic finite triple-kernel matrix at independent hidden
width and rank. -/
def initializationGaussianChordReferenceTripleKernelFiveTestMatrixGeneral
    (n r : ℕ) (v : C(Set.Icc (-1 : ℝ) 1, ℝ)) : Matrix (Fin 5) (Fin 5) ℝ :=
  fun i j ↦ ∫ q : (ℝ × ℝ) × (ℝ × ℝ),
    generalFiniteTripleKernelProduct n r q * generalTripleKernelFiveWeight v i j q
    ∂generalSourceFourMeasure

/-- Expanded formula for the independent-width finite triple-kernel matrix. -/
theorem initializationGaussianChordReferenceTripleKernelFiveTestMatrixGeneral_apply_eq_integral
    (n r : ℕ) (v : C(Set.Icc (-1 : ℝ) 1, ℝ)) (i j : Fin 5) :
    initializationGaussianChordReferenceTripleKernelFiveTestMatrixGeneral n r v i j =
      ∫ q : (ℝ × ℝ) × (ℝ × ℝ),
        initializationOuterFeatureMatrixFiberGaussianChordReferenceKernel n r q.1.1 q.1.2 *
          (initializationOuterFeatureMatrixFiberGaussianChordReferenceKernel n r q.1.1 q.2.1 *
            initializationOuterFeatureMatrixFiberGaussianChordReferenceKernel n r q.1.2 q.2.2) *
          uniformSineFeatureCompactDensityExtension v q.1.1 *
          uniformSineFeatureCompactDensityExtension v q.1.2 *
          trigonometricFiveTest i q.2.1 * trigonometricFiveTest j q.2.2
        ∂((normalizedIntervalMeasure.prod normalizedIntervalMeasure).prod
          (normalizedIntervalMeasure.prod normalizedIntervalMeasure)) := by
  unfold initializationGaussianChordReferenceTripleKernelFiveTestMatrixGeneral
    generalFiniteTripleKernelProduct generalTripleKernelFiveWeight generalSourceFourMeasure
  apply integral_congr_ae
  filter_upwards with q
  ring

/-- The `L¹` error of the independent-width three-kernel product. -/
def generalGaussianChordReferenceTripleKernelL1Error (n r : ℕ) : ℝ :=
  ∫ q : (ℝ × ℝ) × (ℝ × ℝ),
    |generalFiniteTripleKernelProduct n r q - generalLimitTripleKernelProduct q|
    ∂generalSourceFourMeasure

private theorem measurable_generalFiniteTripleKernelProduct (n r : ℕ) :
    Measurable (generalFiniteTripleKernelProduct n r) := by
  let K : ℝ × ℝ → ℝ := fun p ↦
    initializationOuterFeatureMatrixFiberGaussianChordReferenceKernel n r p.1 p.2
  have hK : Measurable K :=
    measurable_initializationOuterFeatureMatrixFiberGaussianChordReferenceKernel n r
  have hxy : Measurable (fun q : (ℝ × ℝ) × (ℝ × ℝ) ↦ K (q.1.1, q.1.2)) :=
    hK.comp ((measurable_fst.comp measurable_fst).prodMk
      (measurable_snd.comp measurable_fst))
  have hxa : Measurable (fun q : (ℝ × ℝ) × (ℝ × ℝ) ↦ K (q.1.1, q.2.1)) :=
    hK.comp ((measurable_fst.comp measurable_fst).prodMk
      (measurable_fst.comp measurable_snd))
  have hyb : Measurable (fun q : (ℝ × ℝ) × (ℝ × ℝ) ↦ K (q.1.2, q.2.2)) :=
    hK.comp ((measurable_snd.comp measurable_fst).prodMk
      (measurable_snd.comp measurable_snd))
  exact hxy.mul (hxa.mul hyb)

private theorem measurable_generalLimitKernelPair :
    Measurable (fun p : ℝ × ℝ ↦ diagonalGaussianChordReferenceLimitKernel p.1 p.2) := by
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

private theorem measurable_generalLimitTripleKernelProduct :
    Measurable generalLimitTripleKernelProduct := by
  let K : ℝ × ℝ → ℝ := fun p ↦ diagonalGaussianChordReferenceLimitKernel p.1 p.2
  have hK : Measurable K := measurable_generalLimitKernelPair
  have hxy : Measurable (fun q : (ℝ × ℝ) × (ℝ × ℝ) ↦ K (q.1.1, q.1.2)) :=
    hK.comp ((measurable_fst.comp measurable_fst).prodMk
      (measurable_snd.comp measurable_fst))
  have hxa : Measurable (fun q : (ℝ × ℝ) × (ℝ × ℝ) ↦ K (q.1.1, q.2.1)) :=
    hK.comp ((measurable_fst.comp measurable_fst).prodMk
      (measurable_fst.comp measurable_snd))
  have hyb : Measurable (fun q : (ℝ × ℝ) × (ℝ × ℝ) ↦ K (q.1.2, q.2.2)) :=
    hK.comp ((measurable_snd.comp measurable_fst).prodMk
      (measurable_snd.comp measurable_snd))
  exact hxy.mul (hxa.mul hyb)

private theorem generalFiniteTripleKernelProduct_mem_Icc
    (n r : ℕ) (q : (ℝ × ℝ) × (ℝ × ℝ)) :
    generalFiniteTripleKernelProduct n r q ∈ Set.Icc 0 (1 / 8) := by
  have ha := initializationOuterFeatureMatrixFiberGaussianChordReferenceKernel_nonneg
    n r q.1.1 q.1.2
  have ha' := initializationOuterFeatureMatrixFiberGaussianChordReferenceKernel_le_half
    n r q.1.1 q.1.2
  have hb := initializationOuterFeatureMatrixFiberGaussianChordReferenceKernel_nonneg
    n r q.1.1 q.2.1
  have hb' := initializationOuterFeatureMatrixFiberGaussianChordReferenceKernel_le_half
    n r q.1.1 q.2.1
  have hc := initializationOuterFeatureMatrixFiberGaussianChordReferenceKernel_nonneg
    n r q.1.2 q.2.2
  have hc' := initializationOuterFeatureMatrixFiberGaussianChordReferenceKernel_le_half
    n r q.1.2 q.2.2
  unfold generalFiniteTripleKernelProduct
  constructor
  · positivity
  · nlinarith [mul_le_mul hb' hc' hc (by norm_num : (0 : ℝ) ≤ 1 / 2),
      mul_le_mul ha' (show
        initializationOuterFeatureMatrixFiberGaussianChordReferenceKernel n r q.1.1 q.2.1 *
          initializationOuterFeatureMatrixFiberGaussianChordReferenceKernel n r q.1.2 q.2.2 ≤
            (1 / 4 : ℝ) by nlinarith)
        (mul_nonneg hb hc) (by norm_num : (0 : ℝ) ≤ 1 / 2)]

private theorem generalLimitKernel_mem_Icc (x y : ℝ) :
    diagonalGaussianChordReferenceLimitKernel x y ∈ Set.Icc 0 (1 / 2) := by
  constructor
  · unfold diagonalGaussianChordReferenceLimitKernel
    positivity
  · unfold diagonalGaussianChordReferenceLimitKernel
    apply (div_le_div_iff_of_pos_right (by norm_num : (0 : ℝ) < 2)).mpr
    exact Real.exp_le_one_iff.mpr (by
      have := uniformSineChordSqMean_nonneg x y
      linarith)

private theorem generalLimitTripleKernelProduct_mem_Icc
    (q : (ℝ × ℝ) × (ℝ × ℝ)) :
    generalLimitTripleKernelProduct q ∈ Set.Icc 0 (1 / 8) := by
  obtain ⟨ha, ha'⟩ := generalLimitKernel_mem_Icc q.1.1 q.1.2
  obtain ⟨hb, hb'⟩ := generalLimitKernel_mem_Icc q.1.1 q.2.1
  obtain ⟨hc, hc'⟩ := generalLimitKernel_mem_Icc q.1.2 q.2.2
  unfold generalLimitTripleKernelProduct
  constructor
  · positivity
  · nlinarith [mul_le_mul hb' hc' hc (by norm_num : (0 : ℝ) ≤ 1 / 2),
      mul_le_mul ha' (show
        diagonalGaussianChordReferenceLimitKernel q.1.1 q.2.1 *
          diagonalGaussianChordReferenceLimitKernel q.1.2 q.2.2 ≤ (1 / 4 : ℝ) by nlinarith)
        (mul_nonneg hb hc) (by norm_num : (0 : ℝ) ≤ 1 / 2)]

/-- The general three-kernel `L¹` error vanishes along every pair of
cofinal width and rank schedules. -/
theorem tendsto_generalGaussianChordReferenceTripleKernelL1Error_zero_of_cofinal
    (width rank : ℕ → ℕ) (hwidth : Tendsto width atTop atTop)
    (hrank : Tendsto rank atTop atTop) :
    Tendsto (fun k ↦ generalGaussianChordReferenceTripleKernelL1Error
      (width k) (rank k)) atTop (𝓝 0) := by
  let F : ℕ → (ℝ × ℝ) × (ℝ × ℝ) → ℝ := fun k q ↦
    |generalFiniteTripleKernelProduct (width k) (rank k) q -
      generalLimitTripleKernelProduct q|
  let _ : IsFiniteMeasure generalSourceFourMeasure := by infer_instance
  have hmeas (k : ℕ) : AEStronglyMeasurable (F k) generalSourceFourMeasure := by
    exact ((measurable_generalFiniteTripleKernelProduct (width k) (rank k)).sub
      measurable_generalLimitTripleKernelProduct).norm.aestronglyMeasurable
  have hbound (k : ℕ) (q : (ℝ × ℝ) × (ℝ × ℝ)) : ‖F k q‖ ≤ 1 := by
    obtain ⟨hf0, hf1⟩ := generalFiniteTripleKernelProduct_mem_Icc (width k) (rank k) q
    obtain ⟨hl0, hl1⟩ := generalLimitTripleKernelProduct_mem_Icc q
    dsimp only [F]
    rw [Real.norm_eq_abs, abs_abs, abs_le]
    constructor <;> linarith
  have hlim (q : (ℝ × ℝ) × (ℝ × ℝ)) :
      Tendsto (fun k ↦ F k q) atTop (𝓝 0) := by
    have hxy := tendsto_initializationGaussianChordReferenceKernel_of_cofinal
      width rank hwidth hrank q.1.1 q.1.2
    have hxa := tendsto_initializationGaussianChordReferenceKernel_of_cofinal
      width rank hwidth hrank q.1.1 q.2.1
    have hyb := tendsto_initializationGaussianChordReferenceKernel_of_cofinal
      width rank hwidth hrank q.1.2 q.2.2
    have hp : Tendsto
        (fun k ↦ generalFiniteTripleKernelProduct (width k) (rank k) q) atTop
        (𝓝 (generalLimitTripleKernelProduct q)) := by
      simpa only [generalFiniteTripleKernelProduct, generalLimitTripleKernelProduct] using
        hxy.mul (hxa.mul hyb)
    simpa only [F, sub_self, abs_zero] using
      (hp.sub_const (generalLimitTripleKernelProduct q)).abs
  have hconv := tendsto_integral_of_dominated_convergence
    (μ := generalSourceFourMeasure) (fun _ ↦ (1 : ℝ)) hmeas (integrable_const 1)
    (fun k ↦ Eventually.of_forall (hbound k)) (Eventually.of_forall hlim)
  change Tendsto (fun k ↦ ∫ q, F k q ∂generalSourceFourMeasure) atTop (𝓝 0)
  simpa only [F, generalGaussianChordReferenceTripleKernelL1Error, integral_zero] using hconv

private theorem measurable_generalTripleKernelFiveWeight
    (v : C(Set.Icc (-1 : ℝ) 1, ℝ)) (i j : Fin 5) :
    Measurable (generalTripleKernelFiveWeight v i j) := by
  unfold generalTripleKernelFiveWeight
  exact ((((continuous_uniformSineFeatureCompactDensityExtension v).measurable.comp
      (measurable_fst.comp measurable_fst)).mul
    ((continuous_uniformSineFeatureCompactDensityExtension v).measurable.comp
      (measurable_snd.comp measurable_fst))).mul
    ((continuous_trigonometricFiveTest i).measurable.comp
      (measurable_fst.comp measurable_snd))).mul
    ((continuous_trigonometricFiveTest j).measurable.comp
      (measurable_snd.comp measurable_snd))

private theorem abs_generalTripleKernelFiveWeight_le_four
    (v : C(Set.Icc (-1 : ℝ) 1, ℝ)) (hv : ‖v‖ ≤ 1) (i j : Fin 5)
    (q : (ℝ × ℝ) × (ℝ × ℝ)) :
    |generalTripleKernelFiveWeight v i j q| ≤ 4 := by
  rw [generalTripleKernelFiveWeight, abs_mul, abs_mul, abs_mul]
  calc
    _ ≤ ‖v‖ * ‖v‖ * 2 * 2 := by
      gcongr
      · exact abs_uniformSineFeatureCompactDensityExtension_le_norm v q.1.1
      · exact abs_uniformSineFeatureCompactDensityExtension_le_norm v q.1.2
      · exact abs_trigonometricFiveTest_le_two i q.2.1
      · exact abs_trigonometricFiveTest_le_two j q.2.2
    _ ≤ 4 := by nlinarith [norm_nonneg v]

private theorem integrable_generalFiniteTripleKernelMatrixIntegrand
    (n r : ℕ) (v : C(Set.Icc (-1 : ℝ) 1, ℝ)) (i j : Fin 5) :
    Integrable (fun q ↦ generalFiniteTripleKernelProduct n r q *
      generalTripleKernelFiveWeight v i j q) generalSourceFourMeasure := by
  let _ : IsFiniteMeasure generalSourceFourMeasure := by infer_instance
  apply Integrable.of_bound
    ((measurable_generalFiniteTripleKernelProduct n r).mul
      (measurable_generalTripleKernelFiveWeight v i j)).aestronglyMeasurable (4 * ‖v‖ ^ 2)
  filter_upwards with q
  change |generalFiniteTripleKernelProduct n r q *
    generalTripleKernelFiveWeight v i j q| ≤ 4 * ‖v‖ ^ 2
  rw [abs_mul]
  have hp := generalFiniteTripleKernelProduct_mem_Icc n r q
  rw [abs_of_nonneg hp.1]
  have hw : |generalTripleKernelFiveWeight v i j q| ≤ 4 * ‖v‖ ^ 2 := by
    rw [generalTripleKernelFiveWeight, abs_mul, abs_mul, abs_mul]
    calc
      _ ≤ ‖v‖ * ‖v‖ * 2 * 2 := by
        gcongr
        · exact abs_uniformSineFeatureCompactDensityExtension_le_norm v q.1.1
        · exact abs_uniformSineFeatureCompactDensityExtension_le_norm v q.1.2
        · exact abs_trigonometricFiveTest_le_two i q.2.1
        · exact abs_trigonometricFiveTest_le_two j q.2.2
      _ = 4 * ‖v‖ ^ 2 := by ring
  exact (mul_le_mul (hp.2.trans (by norm_num)) hw (abs_nonneg _) zero_le_one).trans_eq
    (one_mul _)

private theorem integrable_generalLimitTripleKernelMatrixIntegrand
    (v : C(Set.Icc (-1 : ℝ) 1, ℝ)) (i j : Fin 5) :
    Integrable (fun q ↦ generalLimitTripleKernelProduct q *
      generalTripleKernelFiveWeight v i j q) generalSourceFourMeasure := by
  let _ : IsFiniteMeasure generalSourceFourMeasure := by infer_instance
  apply Integrable.of_bound
    (measurable_generalLimitTripleKernelProduct.mul
      (measurable_generalTripleKernelFiveWeight v i j)).aestronglyMeasurable (4 * ‖v‖ ^ 2)
  filter_upwards with q
  change |generalLimitTripleKernelProduct q *
    generalTripleKernelFiveWeight v i j q| ≤ 4 * ‖v‖ ^ 2
  rw [abs_mul]
  have hp := generalLimitTripleKernelProduct_mem_Icc q
  rw [abs_of_nonneg hp.1]
  have hw : |generalTripleKernelFiveWeight v i j q| ≤ 4 * ‖v‖ ^ 2 := by
    rw [generalTripleKernelFiveWeight, abs_mul, abs_mul, abs_mul]
    calc
      _ ≤ ‖v‖ * ‖v‖ * 2 * 2 := by
        gcongr
        · exact abs_uniformSineFeatureCompactDensityExtension_le_norm v q.1.1
        · exact abs_uniformSineFeatureCompactDensityExtension_le_norm v q.1.2
        · exact abs_trigonometricFiveTest_le_two i q.2.1
        · exact abs_trigonometricFiveTest_le_two j q.2.2
      _ = 4 * ‖v‖ ^ 2 := by ring
  exact (mul_le_mul (hp.2.trans (by norm_num)) hw (abs_nonneg _) zero_le_one).trans_eq
    (one_mul _)

private theorem integrable_generalTripleKernelProductError (n r : ℕ) :
    Integrable (fun q ↦ |generalFiniteTripleKernelProduct n r q -
      generalLimitTripleKernelProduct q|) generalSourceFourMeasure := by
  let _ : IsFiniteMeasure generalSourceFourMeasure := by infer_instance
  apply Integrable.of_bound
    (((measurable_generalFiniteTripleKernelProduct n r).sub
      measurable_generalLimitTripleKernelProduct).norm.aestronglyMeasurable) 1
  filter_upwards with q
  change ‖|generalFiniteTripleKernelProduct n r q - generalLimitTripleKernelProduct q|‖ ≤ 1
  rw [Real.norm_eq_abs, abs_abs, abs_le]
  obtain ⟨hf0, hf1⟩ := generalFiniteTripleKernelProduct_mem_Icc n r q
  obtain ⟨hl0, hl1⟩ := generalLimitTripleKernelProduct_mem_Icc q
  constructor <;> linarith

private theorem diagonalGaussianChordReferenceTripleKernelFiveTestMatrixExpandedLimit_apply_eq_general
    (v : C(Set.Icc (-1 : ℝ) 1, ℝ)) (i j : Fin 5) :
    diagonalGaussianChordReferenceTripleKernelFiveTestMatrixExpandedLimit v i j =
      ∫ q, generalLimitTripleKernelProduct q * generalTripleKernelFiveWeight v i j q
        ∂generalSourceFourMeasure := by
  rfl

/-- The general triple-product `L¹` error controls every matrix entry,
uniformly over compact sections in the unit ball. -/
theorem abs_initializationGaussianChordReferenceTripleKernelFiveTestMatrixGeneral_sub_expandedLimit_le
    (n r : ℕ) (v : C(Set.Icc (-1 : ℝ) 1, ℝ)) (hv : ‖v‖ ≤ 1) (i j : Fin 5) :
    |initializationGaussianChordReferenceTripleKernelFiveTestMatrixGeneral n r v i j -
      diagonalGaussianChordReferenceTripleKernelFiveTestMatrixExpandedLimit v i j| ≤
        4 * generalGaussianChordReferenceTripleKernelL1Error n r := by
  rw [initializationGaussianChordReferenceTripleKernelFiveTestMatrixGeneral,
    diagonalGaussianChordReferenceTripleKernelFiveTestMatrixExpandedLimit_apply_eq_general,
    ← integral_sub (integrable_generalFiniteTripleKernelMatrixIntegrand n r v i j)
      (integrable_generalLimitTripleKernelMatrixIntegrand v i j)]
  calc
    _ ≤ ∫ q, |generalFiniteTripleKernelProduct n r q *
        generalTripleKernelFiveWeight v i j q -
        generalLimitTripleKernelProduct q * generalTripleKernelFiveWeight v i j q|
        ∂generalSourceFourMeasure := abs_integral_le_integral_abs
    _ ≤ ∫ q, 4 * |generalFiniteTripleKernelProduct n r q -
        generalLimitTripleKernelProduct q| ∂generalSourceFourMeasure := by
      apply integral_mono_ae
      · exact ((integrable_generalFiniteTripleKernelMatrixIntegrand n r v i j).sub
          (integrable_generalLimitTripleKernelMatrixIntegrand v i j)).norm
      · exact (integrable_generalTripleKernelProductError n r).const_mul 4
      · filter_upwards with q
        rw [show generalFiniteTripleKernelProduct n r q * generalTripleKernelFiveWeight v i j q -
            generalLimitTripleKernelProduct q * generalTripleKernelFiveWeight v i j q =
          (generalFiniteTripleKernelProduct n r q - generalLimitTripleKernelProduct q) *
            generalTripleKernelFiveWeight v i j q by ring, abs_mul]
        calc
          _ ≤ |generalFiniteTripleKernelProduct n r q - generalLimitTripleKernelProduct q| * 4 :=
            mul_le_mul_of_nonneg_left
              (abs_generalTripleKernelFiveWeight_le_four v hv i j q) (abs_nonneg _)
          _ = _ := by ring
    _ = 4 * generalGaussianChordReferenceTripleKernelL1Error n r := by
      rw [integral_const_mul]
      rfl

/-- Every entry of the independent-width matrix converges to the same
expanded limiting matrix along arbitrary cofinal schedules. -/
theorem tendsto_initializationGaussianChordReferenceTripleKernelFiveTestMatrixGeneral_entry_of_cofinal
    (width rank : ℕ → ℕ) (hwidth : Tendsto width atTop atTop)
    (hrank : Tendsto rank atTop atTop)
    (v : C(Set.Icc (-1 : ℝ) 1, ℝ)) (hv : ‖v‖ ≤ 1) (i j : Fin 5) :
    Tendsto (fun k ↦
      initializationGaussianChordReferenceTripleKernelFiveTestMatrixGeneral
        (width k) (rank k) v i j) atTop
      (𝓝 (diagonalGaussianChordReferenceTripleKernelFiveTestMatrixExpandedLimit v i j)) := by
  apply tendsto_iff_norm_sub_tendsto_zero.2
  refine squeeze_zero'
    (g := fun k ↦ 4 * generalGaussianChordReferenceTripleKernelL1Error
      (width k) (rank k)) ?_ ?_ ?_
  · exact Eventually.of_forall fun k ↦ norm_nonneg _
  · exact Eventually.of_forall fun k ↦ by
      rw [Real.norm_eq_abs]
      exact
        abs_initializationGaussianChordReferenceTripleKernelFiveTestMatrixGeneral_sub_expandedLimit_le
          (width k) (rank k) v hv i j
  · simpa only [mul_zero] using
      (tendsto_const_nhds.mul
        (tendsto_generalGaussianChordReferenceTripleKernelL1Error_zero_of_cofinal
          width rank hwidth hrank))

/-- Along arbitrary cofinal width/rank schedules, every unit section whose
limiting triple determinant is at least `d` eventually has general finite
triple determinant at least `d / 2`, uniformly in the section. -/
theorem eventually_forall_unitSection_generalTripleKernelFiveTestMatrix_det_lower_of_cofinal
    (width rank : ℕ → ℕ) (hwidth : Tendsto width atTop atTop)
    (hrank : Tendsto rank atTop atTop) {d : ℝ} (hd : 0 < d) :
    ∀ᶠ k : ℕ in atTop, ∀ v : C(Set.Icc (-1 : ℝ) 1, ℝ), ‖v‖ ≤ 1 →
      d ≤ (diagonalGaussianChordReferenceTripleKernelFiveTestMatrixLimit v).det →
      d / 2 ≤
        (initializationGaussianChordReferenceTripleKernelFiveTestMatrixGeneral
          (width k) (rank k) v).det := by
  let rho : ℝ := min (d / 19200) 1
  have hrho : 0 < rho := lt_min (div_pos hd (by norm_num)) zero_lt_one
  have hfour : Tendsto
      (fun k ↦ 4 * generalGaussianChordReferenceTripleKernelL1Error
        (width k) (rank k)) atTop (𝓝 0) := by
    simpa only [mul_zero] using
      (tendsto_const_nhds : Tendsto (fun _ : ℕ ↦ (4 : ℝ)) atTop (𝓝 4)).mul
        (tendsto_generalGaussianChordReferenceTripleKernelL1Error_zero_of_cofinal
          width rank hwidth hrank)
  filter_upwards [hfour.eventually (Iio_mem_nhds hrho)] with k hk
  intro v hv hdet
  let A := diagonalGaussianChordReferenceTripleKernelFiveTestMatrixExpandedLimit v
  let B := initializationGaussianChordReferenceTripleKernelFiveTestMatrixGeneral
    (width k) (rank k) v
  have hclose (i j : Fin 5) : |B i j - A i j| ≤ rho := by
    exact (abs_initializationGaussianChordReferenceTripleKernelFiveTestMatrixGeneral_sub_expandedLimit_le
      (width k) (rank k) v hv i j).trans hk.le
  have hAhalf (i j : Fin 5) : |A i j| ≤ 1 / 2 := by
    exact abs_diagonalGaussianChordReferenceTripleKernelFiveTestMatrixExpandedLimit_le_half
      v hv i j
  have hA (i j : Fin 5) : |A i j| ≤ 2 := (hAhalf i j).trans (by norm_num)
  have hB (i j : Fin 5) : |B i j| ≤ 2 := by
    calc
      |B i j| = |A i j + (B i j - A i j)| := by ring_nf
      _ ≤ |A i j| + |B i j - A i j| := abs_add_le _ _
      _ ≤ 2 := by
        have hrhoOne : rho ≤ 1 := min_le_right _ _
        linarith [hAhalf i j, hclose i j]
  have hdetA : d ≤ A.det := by
    dsimp only [A]
    rw [diagonalGaussianChordReferenceTripleKernelFiveTestMatrixExpandedLimit_eq_limit]
    exact hdet
  have hstable := det_lower_of_entrywise_abs_le A B
    (C := 2) (rho := rho) (d := d) (by norm_num) hrho.le hA hB hclose hdetA
  have hloss : 600 * rho * (2 : ℝ) ^ 4 ≤ d / 2 := by
    have hrhoD : rho ≤ d / 19200 := min_le_left _ _
    nlinarith
  dsimp only [B] at hstable ⊢
  linarith

/-- The compactified chord chart has one positive determinant floor along
every pair of cofinal independent width/rank schedules. -/
theorem exists_pos_eventually_uniform_compactifiedGeneralTripleKernelFiveTestMatrix_det_lower_of_cofinal
    (width rank : ℕ → ℕ) (hwidth : Tendsto width atTop atTop)
    (hrank : Tendsto rank atTop atTop) :
    ∃ d : ℝ, 0 < d ∧ ∀ᶠ k : ℕ in atTop,
      ∀ xy : Set.Icc (-1 : ℝ) 1 × Set.Icc (-1 : ℝ) 1,
        d ≤ (initializationGaussianChordReferenceTripleKernelFiveTestMatrixGeneral
          (width k) (rank k)
          (uniformSineFeatureLimitCompactifiedChordCompactSection xy.1 xy.2)).det := by
  obtain ⟨D, hD, hlimit⟩ :=
    exists_pos_uniform_compactifiedTripleKernelFiveTestMatrixLimit_det_lower
  refine ⟨D / 2, half_pos hD, ?_⟩
  filter_upwards [
    eventually_forall_unitSection_generalTripleKernelFiveTestMatrix_det_lower_of_cofinal
      width rank hwidth hrank hD] with k hk
  intro xy
  exact hk (uniformSineFeatureLimitCompactifiedChordCompactSection xy.1 xy.2)
    (norm_uniformSineFeatureLimitCompactifiedChordCompactSection_le_one xy.1 xy.2)
    (hlimit xy)

end

end MMNNTrain
