import MMNNTrain.Initialization.Fields.Uniform.InitializationUniformSineFeatureTripleKernelFiveMatrix
import MMNNTrain.Initialization.Fields.Uniform.InitializationUniformSineFeatureWeightedFiniteFiveMatrix

/-! Deterministic finite reference objects for `K M_v K M_v K`. -/

namespace MMNNTrain

open Filter MeasureTheory Set Topology

noncomputable section

private abbrev sourceFourMeasure : Measure ((ℝ × ℝ) × (ℝ × ℝ)) :=
  (normalizedIntervalMeasure.prod normalizedIntervalMeasure).prod
    (normalizedIntervalMeasure.prod normalizedIntervalMeasure)

private def sourceFourXY (q : (ℝ × ℝ) × (ℝ × ℝ)) : ℝ × ℝ := (q.1.1, q.1.2)
private def sourceFourXA (q : (ℝ × ℝ) × (ℝ × ℝ)) : ℝ × ℝ := (q.1.1, q.2.1)
private def sourceFourYB (q : (ℝ × ℝ) × (ℝ × ℝ)) : ℝ × ℝ := (q.1.2, q.2.2)
private def sourceFourX (q : (ℝ × ℝ) × (ℝ × ℝ)) : ℝ := q.1.1
private def sourceFourY (q : (ℝ × ℝ) × (ℝ × ℝ)) : ℝ := q.1.2
private def sourceFourA (q : (ℝ × ℝ) × (ℝ × ℝ)) : ℝ := q.2.1
private def sourceFourB (q : (ℝ × ℝ) × (ℝ × ℝ)) : ℝ := q.2.2

private theorem measurable_sourceFourXY : Measurable sourceFourXY := by
  exact (measurable_fst.comp measurable_fst).prodMk (measurable_snd.comp measurable_fst)

private theorem measurable_sourceFourXA : Measurable sourceFourXA := by
  exact (measurable_fst.comp measurable_fst).prodMk (measurable_fst.comp measurable_snd)

private theorem measurable_sourceFourYB : Measurable sourceFourYB := by
  exact (measurable_snd.comp measurable_fst).prodMk (measurable_snd.comp measurable_snd)

private theorem measurable_sourceFourX : Measurable sourceFourX := measurable_fst.comp measurable_fst
private theorem measurable_sourceFourY : Measurable sourceFourY := measurable_snd.comp measurable_fst
private theorem measurable_sourceFourA : Measurable sourceFourA := measurable_fst.comp measurable_snd
private theorem measurable_sourceFourB : Measurable sourceFourB := measurable_snd.comp measurable_snd

private def tripleKernelFiveWeight
    (v : C(Set.Icc (-1 : ℝ) 1, ℝ)) (i j : Fin 5)
    (q : (ℝ × ℝ) × (ℝ × ℝ)) : ℝ :=
  uniformSineFeatureCompactDensityExtension v (sourceFourX q) *
    uniformSineFeatureCompactDensityExtension v (sourceFourY q) *
      trigonometricFiveTest i (sourceFourA q) * trigonometricFiveTest j (sourceFourB q)

private def finiteTripleKernelProduct (t : ℕ) (q : (ℝ × ℝ) × (ℝ × ℝ)) : ℝ :=
  initializationOuterFeatureMatrixFiberGaussianChordReferenceKernel t t
      (sourceFourXY q).1 (sourceFourXY q).2 *
    (initializationOuterFeatureMatrixFiberGaussianChordReferenceKernel t t
        (sourceFourXA q).1 (sourceFourXA q).2 *
      initializationOuterFeatureMatrixFiberGaussianChordReferenceKernel t t
        (sourceFourYB q).1 (sourceFourYB q).2)

private def limitTripleKernelProduct (q : (ℝ × ℝ) × (ℝ × ℝ)) : ℝ :=
  diagonalGaussianChordReferenceLimitKernel (sourceFourXY q).1 (sourceFourXY q).2 *
    (diagonalGaussianChordReferenceLimitKernel (sourceFourXA q).1 (sourceFourXA q).2 *
      diagonalGaussianChordReferenceLimitKernel (sourceFourYB q).1 (sourceFourYB q).2)

/-- The deterministic finite-width matrix with the Gaussian-chord reference
kernel in all three slots. -/
def initializationGaussianChordReferenceTripleKernelFiveTestMatrix
    (t : ℕ) (v : C(Set.Icc (-1 : ℝ) 1, ℝ)) : Matrix (Fin 5) (Fin 5) ℝ :=
  fun i j ↦ ∫ q : (ℝ × ℝ) × (ℝ × ℝ),
    finiteTripleKernelProduct t q * tripleKernelFiveWeight v i j q
    ∂sourceFourMeasure

/-- Public expanded entry formula for the finite triple-kernel matrix.  This
keeps downstream Fubini arguments independent of the private projection
helpers used in its definition. -/
theorem initializationGaussianChordReferenceTripleKernelFiveTestMatrix_apply_eq_integral
    (t : ℕ) (v : C(Set.Icc (-1 : ℝ) 1, ℝ)) (i j : Fin 5) :
    initializationGaussianChordReferenceTripleKernelFiveTestMatrix t v i j =
      ∫ q : (ℝ × ℝ) × (ℝ × ℝ),
        initializationOuterFeatureMatrixFiberGaussianChordReferenceKernel t t q.1.1 q.1.2 *
          (initializationOuterFeatureMatrixFiberGaussianChordReferenceKernel t t q.1.1 q.2.1 *
            initializationOuterFeatureMatrixFiberGaussianChordReferenceKernel t t q.1.2 q.2.2) *
          uniformSineFeatureCompactDensityExtension v q.1.1 *
          uniformSineFeatureCompactDensityExtension v q.1.2 *
          trigonometricFiveTest i q.2.1 * trigonometricFiveTest j q.2.2
        ∂((normalizedIntervalMeasure.prod normalizedIntervalMeasure).prod
          (normalizedIntervalMeasure.prod normalizedIntervalMeasure)) := by
  unfold initializationGaussianChordReferenceTripleKernelFiveTestMatrix
    finiteTripleKernelProduct tripleKernelFiveWeight sourceFourMeasure
    sourceFourXY sourceFourXA sourceFourYB sourceFourX sourceFourY sourceFourA sourceFourB
  apply integral_congr_ae
  filter_upwards with q
  ring

/-- The four-variable expansion of the limiting triple-kernel matrix. -/
def diagonalGaussianChordReferenceTripleKernelFiveTestMatrixExpandedLimit
    (v : C(Set.Icc (-1 : ℝ) 1, ℝ)) : Matrix (Fin 5) (Fin 5) ℝ :=
  fun i j ↦ ∫ q : (ℝ × ℝ) × (ℝ × ℝ),
    limitTripleKernelProduct q * tripleKernelFiveWeight v i j q
    ∂sourceFourMeasure

/-- The natural `L¹` transfer error of the finite three-kernel product. -/
def diagonalGaussianChordReferenceTripleKernelL1Error (t : ℕ) : ℝ :=
  ∫ q : (ℝ × ℝ) × (ℝ × ℝ),
    |finiteTripleKernelProduct t q - limitTripleKernelProduct q| ∂sourceFourMeasure

private theorem measurable_finiteTripleKernelProduct (t : ℕ) :
    Measurable (finiteTripleKernelProduct t) := by
  let K : ℝ × ℝ → ℝ := fun p ↦
    initializationOuterFeatureMatrixFiberGaussianChordReferenceKernel t t p.1 p.2
  have hK : Measurable K :=
    measurable_initializationOuterFeatureMatrixFiberGaussianChordReferenceKernel t t
  change Measurable (fun q ↦ K (sourceFourXY q) *
    (K (sourceFourXA q) * K (sourceFourYB q)))
  exact (hK.comp measurable_sourceFourXY).mul
    ((hK.comp measurable_sourceFourXA).mul (hK.comp measurable_sourceFourYB))

private theorem measurable_limitKernelPair :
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

private theorem measurable_limitTripleKernelProduct :
    Measurable limitTripleKernelProduct := by
  let K : ℝ × ℝ → ℝ := fun p ↦ diagonalGaussianChordReferenceLimitKernel p.1 p.2
  change Measurable (fun q ↦ K (sourceFourXY q) *
    (K (sourceFourXA q) * K (sourceFourYB q)))
  exact (measurable_limitKernelPair.comp measurable_sourceFourXY).mul
    ((measurable_limitKernelPair.comp measurable_sourceFourXA).mul
      (measurable_limitKernelPair.comp measurable_sourceFourYB))

private theorem finiteTripleKernelProduct_mem_Icc (t : ℕ)
    (q : (ℝ × ℝ) × (ℝ × ℝ)) : finiteTripleKernelProduct t q ∈ Set.Icc 0 (1 / 8) := by
  let a := initializationOuterFeatureMatrixFiberGaussianChordReferenceKernel t t
    (sourceFourXY q).1 (sourceFourXY q).2
  let b := initializationOuterFeatureMatrixFiberGaussianChordReferenceKernel t t
    (sourceFourXA q).1 (sourceFourXA q).2
  let c := initializationOuterFeatureMatrixFiberGaussianChordReferenceKernel t t
    (sourceFourYB q).1 (sourceFourYB q).2
  have ha : a ∈ Set.Icc 0 (1 / 2) := ⟨
    initializationOuterFeatureMatrixFiberGaussianChordReferenceKernel_nonneg _ _ _ _,
    initializationOuterFeatureMatrixFiberGaussianChordReferenceKernel_le_half _ _ _ _⟩
  have hb : b ∈ Set.Icc 0 (1 / 2) := ⟨
    initializationOuterFeatureMatrixFiberGaussianChordReferenceKernel_nonneg _ _ _ _,
    initializationOuterFeatureMatrixFiberGaussianChordReferenceKernel_le_half _ _ _ _⟩
  have hc : c ∈ Set.Icc 0 (1 / 2) := ⟨
    initializationOuterFeatureMatrixFiberGaussianChordReferenceKernel_nonneg _ _ _ _,
    initializationOuterFeatureMatrixFiberGaussianChordReferenceKernel_le_half _ _ _ _⟩
  change a * (b * c) ∈ Set.Icc 0 (1 / 8)
  constructor
  · exact mul_nonneg ha.1 (mul_nonneg hb.1 hc.1)
  · have hbc : b * c ≤ (1 / 4 : ℝ) := by
      nlinarith [mul_le_mul hb.2 hc.2 hc.1 (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    calc
      a * (b * c) ≤ (1 / 2 : ℝ) * (1 / 4) :=
        mul_le_mul ha.2 hbc (mul_nonneg hb.1 hc.1) (by norm_num)
      _ = 1 / 8 := by norm_num

private theorem limitKernel_mem_Icc (x y : ℝ) :
    diagonalGaussianChordReferenceLimitKernel x y ∈ Set.Icc 0 (1 / 2) := by
  constructor
  · unfold diagonalGaussianChordReferenceLimitKernel
    positivity
  · unfold diagonalGaussianChordReferenceLimitKernel
    apply (div_le_div_iff_of_pos_right (by norm_num : (0 : ℝ) < 2)).mpr
    exact Real.exp_le_one_iff.mpr (by
      have := uniformSineChordSqMean_nonneg x y
      linarith)

private theorem limitTripleKernelProduct_mem_Icc
    (q : (ℝ × ℝ) × (ℝ × ℝ)) : limitTripleKernelProduct q ∈ Set.Icc 0 (1 / 8) := by
  let a := diagonalGaussianChordReferenceLimitKernel (sourceFourXY q).1 (sourceFourXY q).2
  let b := diagonalGaussianChordReferenceLimitKernel (sourceFourXA q).1 (sourceFourXA q).2
  let c := diagonalGaussianChordReferenceLimitKernel (sourceFourYB q).1 (sourceFourYB q).2
  have ha : a ∈ Set.Icc 0 (1 / 2) := limitKernel_mem_Icc _ _
  have hb : b ∈ Set.Icc 0 (1 / 2) := limitKernel_mem_Icc _ _
  have hc : c ∈ Set.Icc 0 (1 / 2) := limitKernel_mem_Icc _ _
  change a * (b * c) ∈ Set.Icc 0 (1 / 8)
  constructor
  · exact mul_nonneg ha.1 (mul_nonneg hb.1 hc.1)
  · have hbc : b * c ≤ (1 / 4 : ℝ) := by
      nlinarith [mul_le_mul hb.2 hc.2 hc.1 (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    calc
      a * (b * c) ≤ (1 / 2 : ℝ) * (1 / 4) :=
        mul_le_mul ha.2 hbc (mul_nonneg hb.1 hc.1) (by norm_num)
      _ = 1 / 8 := by norm_num

/-- The deterministic three-kernel product converges in `L¹` along diagonal widths. -/
theorem tendsto_diagonalGaussianChordReferenceTripleKernelL1Error_zero :
    Tendsto diagonalGaussianChordReferenceTripleKernelL1Error atTop (𝓝 0) := by
  let F : ℕ → (ℝ × ℝ) × (ℝ × ℝ) → ℝ := fun t q ↦
    |finiteTripleKernelProduct t q - limitTripleKernelProduct q|
  let _ : IsFiniteMeasure sourceFourMeasure := by infer_instance
  have hmeas (t : ℕ) : AEStronglyMeasurable (F t) sourceFourMeasure := by
    change AEStronglyMeasurable
      (fun q ↦ ‖finiteTripleKernelProduct t q - limitTripleKernelProduct q‖) sourceFourMeasure
    exact ((measurable_finiteTripleKernelProduct t).sub measurable_limitTripleKernelProduct).norm
      |>.aestronglyMeasurable
  have hbound (t : ℕ) (q : (ℝ × ℝ) × (ℝ × ℝ)) : ‖F t q‖ ≤ 1 := by
    obtain ⟨hf0, hf1⟩ := finiteTripleKernelProduct_mem_Icc t q
    obtain ⟨hl0, hl1⟩ := limitTripleKernelProduct_mem_Icc q
    dsimp only [F]
    rw [Real.norm_eq_abs, abs_abs, abs_le]
    constructor <;> linarith
  have hlim (q : (ℝ × ℝ) × (ℝ × ℝ)) : Tendsto (fun t ↦ F t q) atTop (𝓝 0) := by
    have hxy := tendsto_diagonalGaussianChordReferenceKernel
      (sourceFourXY q).1 (sourceFourXY q).2
    have hxa := tendsto_diagonalGaussianChordReferenceKernel
      (sourceFourXA q).1 (sourceFourXA q).2
    have hyb := tendsto_diagonalGaussianChordReferenceKernel
      (sourceFourYB q).1 (sourceFourYB q).2
    have hp : Tendsto (fun t ↦ finiteTripleKernelProduct t q) atTop
        (𝓝 (limitTripleKernelProduct q)) := by
      simpa only [finiteTripleKernelProduct, limitTripleKernelProduct] using hxy.mul (hxa.mul hyb)
    simpa only [F, sub_self, abs_zero] using
      (hp.sub_const (limitTripleKernelProduct q)).abs
  have hconv := tendsto_integral_of_dominated_convergence
    (μ := sourceFourMeasure) (fun _ ↦ (1 : ℝ)) hmeas (integrable_const 1)
    (fun t ↦ Eventually.of_forall (hbound t)) (Eventually.of_forall hlim)
  change Tendsto (fun t ↦ ∫ q, F t q ∂sourceFourMeasure) atTop (𝓝 0)
  simpa only [F, diagonalGaussianChordReferenceTripleKernelL1Error, integral_zero] using hconv

private theorem measurable_tripleKernelFiveWeight
    (v : C(Set.Icc (-1 : ℝ) 1, ℝ)) (i j : Fin 5) :
    Measurable (tripleKernelFiveWeight v i j) := by
  unfold tripleKernelFiveWeight
  exact ((((continuous_uniformSineFeatureCompactDensityExtension v).measurable.comp
      measurable_sourceFourX).mul
    ((continuous_uniformSineFeatureCompactDensityExtension v).measurable.comp
      measurable_sourceFourY)).mul
    ((continuous_trigonometricFiveTest i).measurable.comp measurable_sourceFourA)).mul
    ((continuous_trigonometricFiveTest j).measurable.comp measurable_sourceFourB)

private theorem abs_tripleKernelFiveWeight_le_four
    (v : C(Set.Icc (-1 : ℝ) 1, ℝ)) (hv : ‖v‖ ≤ 1) (i j : Fin 5)
    (q : (ℝ × ℝ) × (ℝ × ℝ)) :
    |tripleKernelFiveWeight v i j q| ≤ 4 := by
  rw [tripleKernelFiveWeight, abs_mul, abs_mul, abs_mul]
  calc
    _ ≤ ‖v‖ * ‖v‖ * 2 * 2 := by
      gcongr
      · exact abs_uniformSineFeatureCompactDensityExtension_le_norm v (sourceFourX q)
      · exact abs_uniformSineFeatureCompactDensityExtension_le_norm v (sourceFourY q)
      · exact abs_trigonometricFiveTest_le_two i (sourceFourA q)
      · exact abs_trigonometricFiveTest_le_two j (sourceFourB q)
    _ ≤ 4 := by nlinarith [norm_nonneg v]

private theorem integrable_finiteTripleKernelMatrixIntegrand
    (t : ℕ) (v : C(Set.Icc (-1 : ℝ) 1, ℝ)) (i j : Fin 5) :
    Integrable (fun q ↦ finiteTripleKernelProduct t q * tripleKernelFiveWeight v i j q)
      sourceFourMeasure := by
  let _ : IsFiniteMeasure sourceFourMeasure := by infer_instance
  apply Integrable.of_bound
    ((measurable_finiteTripleKernelProduct t).mul
      (measurable_tripleKernelFiveWeight v i j)).aestronglyMeasurable (4 * ‖v‖ ^ 2)
  filter_upwards with q
  change |finiteTripleKernelProduct t q * tripleKernelFiveWeight v i j q| ≤ 4 * ‖v‖ ^ 2
  rw [abs_mul]
  have hf := finiteTripleKernelProduct_mem_Icc t q
  have hw : |tripleKernelFiveWeight v i j q| ≤ 4 * ‖v‖ ^ 2 := by
    rw [tripleKernelFiveWeight, abs_mul, abs_mul, abs_mul]
    calc
      _ ≤ ‖v‖ * ‖v‖ * 2 * 2 := by
        gcongr
        · exact abs_uniformSineFeatureCompactDensityExtension_le_norm v (sourceFourX q)
        · exact abs_uniformSineFeatureCompactDensityExtension_le_norm v (sourceFourY q)
        · exact abs_trigonometricFiveTest_le_two i (sourceFourA q)
        · exact abs_trigonometricFiveTest_le_two j (sourceFourB q)
      _ = 4 * ‖v‖ ^ 2 := by ring
  rw [abs_of_nonneg hf.1]
  calc
    finiteTripleKernelProduct t q * |tripleKernelFiveWeight v i j q| ≤
        (1 / 8 : ℝ) * (4 * ‖v‖ ^ 2) :=
      mul_le_mul hf.2 hw (abs_nonneg _) (by norm_num)
    _ ≤ 4 * ‖v‖ ^ 2 := by nlinarith [sq_nonneg ‖v‖]

private theorem integrable_limitTripleKernelMatrixIntegrand
    (v : C(Set.Icc (-1 : ℝ) 1, ℝ)) (i j : Fin 5) :
    Integrable (fun q ↦ limitTripleKernelProduct q * tripleKernelFiveWeight v i j q)
      sourceFourMeasure := by
  let _ : IsFiniteMeasure sourceFourMeasure := by infer_instance
  apply Integrable.of_bound
    (measurable_limitTripleKernelProduct.mul
      (measurable_tripleKernelFiveWeight v i j)).aestronglyMeasurable (4 * ‖v‖ ^ 2)
  filter_upwards with q
  change |limitTripleKernelProduct q * tripleKernelFiveWeight v i j q| ≤ 4 * ‖v‖ ^ 2
  rw [abs_mul]
  have hf := limitTripleKernelProduct_mem_Icc q
  have hw : |tripleKernelFiveWeight v i j q| ≤ 4 * ‖v‖ ^ 2 := by
    rw [tripleKernelFiveWeight, abs_mul, abs_mul, abs_mul]
    calc
      _ ≤ ‖v‖ * ‖v‖ * 2 * 2 := by
        gcongr
        · exact abs_uniformSineFeatureCompactDensityExtension_le_norm v (sourceFourX q)
        · exact abs_uniformSineFeatureCompactDensityExtension_le_norm v (sourceFourY q)
        · exact abs_trigonometricFiveTest_le_two i (sourceFourA q)
        · exact abs_trigonometricFiveTest_le_two j (sourceFourB q)
      _ = 4 * ‖v‖ ^ 2 := by ring
  rw [abs_of_nonneg hf.1]
  calc
    limitTripleKernelProduct q * |tripleKernelFiveWeight v i j q| ≤
        (1 / 8 : ℝ) * (4 * ‖v‖ ^ 2) :=
      mul_le_mul hf.2 hw (abs_nonneg _) (by norm_num)
    _ ≤ 4 * ‖v‖ ^ 2 := by nlinarith [sq_nonneg ‖v‖]

private theorem integrable_tripleKernelProductError (t : ℕ) :
    Integrable (fun q ↦ |finiteTripleKernelProduct t q - limitTripleKernelProduct q|)
      sourceFourMeasure := by
  let _ : IsFiniteMeasure sourceFourMeasure := by infer_instance
  apply Integrable.of_bound
    (((measurable_finiteTripleKernelProduct t).sub measurable_limitTripleKernelProduct).norm
      |>.aestronglyMeasurable) 1
  filter_upwards with q
  change abs (abs (finiteTripleKernelProduct t q - limitTripleKernelProduct q)) ≤ 1
  rw [abs_abs, abs_le]
  obtain ⟨hf0, hf1⟩ := finiteTripleKernelProduct_mem_Icc t q
  obtain ⟨hl0, hl1⟩ := limitTripleKernelProduct_mem_Icc q
  constructor <;> linarith

/-- The triple-product `L¹` error controls every finite matrix entry uniformly
over compact sections in the unit ball. -/
theorem abs_initializationGaussianChordReferenceTripleKernelFiveTestMatrix_sub_expandedLimit_le
    (t : ℕ) (v : C(Set.Icc (-1 : ℝ) 1, ℝ)) (hv : ‖v‖ ≤ 1) (i j : Fin 5) :
    |initializationGaussianChordReferenceTripleKernelFiveTestMatrix t v i j -
      diagonalGaussianChordReferenceTripleKernelFiveTestMatrixExpandedLimit v i j| ≤
        4 * diagonalGaussianChordReferenceTripleKernelL1Error t := by
  rw [initializationGaussianChordReferenceTripleKernelFiveTestMatrix,
    diagonalGaussianChordReferenceTripleKernelFiveTestMatrixExpandedLimit,
    ← integral_sub (integrable_finiteTripleKernelMatrixIntegrand t v i j)
      (integrable_limitTripleKernelMatrixIntegrand v i j)]
  calc
    _ ≤ ∫ q, |finiteTripleKernelProduct t q * tripleKernelFiveWeight v i j q -
        limitTripleKernelProduct q * tripleKernelFiveWeight v i j q| ∂sourceFourMeasure :=
      abs_integral_le_integral_abs
    _ ≤ ∫ q, 4 * |finiteTripleKernelProduct t q - limitTripleKernelProduct q|
        ∂sourceFourMeasure := by
      apply integral_mono_ae
      · exact ((integrable_finiteTripleKernelMatrixIntegrand t v i j).sub
          (integrable_limitTripleKernelMatrixIntegrand v i j)).norm
      · exact (integrable_tripleKernelProductError t).const_mul 4
      · filter_upwards with q
        rw [show finiteTripleKernelProduct t q * tripleKernelFiveWeight v i j q -
            limitTripleKernelProduct q * tripleKernelFiveWeight v i j q =
          (finiteTripleKernelProduct t q - limitTripleKernelProduct q) *
            tripleKernelFiveWeight v i j q by ring, abs_mul]
        calc
          |finiteTripleKernelProduct t q - limitTripleKernelProduct q| *
              |tripleKernelFiveWeight v i j q| ≤
              |finiteTripleKernelProduct t q - limitTripleKernelProduct q| * 4 :=
            mul_le_mul_of_nonneg_left
              (abs_tripleKernelFiveWeight_le_four v hv i j q) (abs_nonneg _)
          _ = 4 * |finiteTripleKernelProduct t q - limitTripleKernelProduct q| := by ring
    _ = 4 * diagonalGaussianChordReferenceTripleKernelL1Error t := by
      rw [integral_const_mul]
      rfl

/-- Every fixed entry converges to the expanded limiting triple-kernel entry. -/
theorem tendsto_initializationGaussianChordReferenceTripleKernelFiveTestMatrix_entry
    (v : C(Set.Icc (-1 : ℝ) 1, ℝ)) (hv : ‖v‖ ≤ 1) (i j : Fin 5) :
    Tendsto (fun t ↦ initializationGaussianChordReferenceTripleKernelFiveTestMatrix t v i j)
      atTop (𝓝 (diagonalGaussianChordReferenceTripleKernelFiveTestMatrixExpandedLimit v i j)) := by
  rw [Metric.tendsto_atTop]
  intro epsilon hepsilon
  have herror := tendsto_diagonalGaussianChordReferenceTripleKernelL1Error_zero
  rw [Metric.tendsto_atTop] at herror
  obtain ⟨N, hN⟩ := herror (epsilon / 4) (div_pos hepsilon (by norm_num))
  refine ⟨N, fun t ht ↦ ?_⟩
  rw [Real.dist_eq]
  exact (abs_initializationGaussianChordReferenceTripleKernelFiveTestMatrix_sub_expandedLimit_le
    t v hv i j).trans_lt (by
      have := hN t ht
      rw [Real.dist_eq, sub_zero] at this
      have herr : 0 ≤ diagonalGaussianChordReferenceTripleKernelL1Error t := by
        unfold diagonalGaussianChordReferenceTripleKernelL1Error
        exact integral_nonneg fun _ ↦ abs_nonneg _
      rw [abs_of_nonneg herr] at this
      nlinarith)

end

end MMNNTrain
