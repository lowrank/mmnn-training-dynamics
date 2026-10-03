import MMNNTrain.Initialization.Fields.FrozenTaylor.InitializationFrozenHiddenTaylorCosineImageReferenceGoodEvent
import MMNNTrain.Initialization.Fields.FrozenTaylor.InitializationFrozenHiddenTaylorFiberSineCovarianceMatrixGlobalTail
import MMNNTrain.Initialization.Fields.FrozenTaylor.InitializationFrozenHiddenTaylorSineBilinearMeanL2Kernel
import MMNNTrain.Initialization.Fields.Score.InitializationGaussianChordReferenceKernelOperatorBilinear
import MMNNTrain.Initialization.Fields.FrozenTaylor.InitializationFrozenHiddenTaylorCosineKernelAdaptedOperatorForm
import MMNNTrain.Initialization.Fields.Uniform.InitializationUniformSineFeatureGeneralFiniteTripleKernelFiveMatrix

/-!
# General-width kernel-adapted reference comparison

This removes the diagonal-width restriction from the empirical
kernel-adapted comparison.  The deterministic weighted tests use the finite
reference operator with independent hidden width `n` and source rank `r`.
The final statement is rewritten all the way to the independent-width finite
triple-matrix entry, via an exact Fubini identification proved below.
-/

namespace MMNNTrain

open MeasureTheory Set
open scoped ENNReal

noncomputable section

private instance : IsFiniteMeasure normalizedIntervalMeasure := ⟨by
  rw [normalizedIntervalMeasure_univ]
  norm_num⟩

private theorem measureUnivNNReal_normalizedIntervalMeasure_generalWidthComparison :
    measureUnivNNReal normalizedIntervalMeasure = 1 := by
  change (normalizedIntervalMeasure Set.univ).toNNReal = 1
  rw [normalizedIntervalMeasure_univ]
  norm_num

private abbrev sourceL2 := Lp ℝ 2 normalizedIntervalMeasure

/-- The compact-section weighted reference image at independent widths
`n` and `r`. -/
def initializationGaussianChordReferenceKernelWeightedFiveTestL2General
    (n r : ℕ) (v : C(Set.Icc (-1 : ℝ) 1, ℝ)) (i : Fin 5) : sourceL2 :=
  sourceL2Multiplication (uniformSineFeatureCompactDensityLInf v)
    (initializationGaussianChordReferenceKernelOperator n r (trigonometricFiveTestL2 i))

theorem initializationGaussianChordReferenceKernelWeightedFiveTestL2General_coeFn_ae
    (n r : ℕ) (v : C(Set.Icc (-1 : ℝ) 1, ℝ)) (i : Fin 5) :
    initializationGaussianChordReferenceKernelWeightedFiveTestL2General n r v i =ᵐ[
      normalizedIntervalMeasure] fun x ↦
        uniformSineFeatureCompactDensityExtension v x *
          initializationGaussianChordReferenceKernelFiveTestAction n r i x := by
  unfold initializationGaussianChordReferenceKernelWeightedFiveTestL2General
  change (uniformSineFeatureCompactDensityLInf v •
    initializationGaussianChordReferenceKernelOperator n r (trigonometricFiveTestL2 i) :
      sourceL2) =ᵐ[normalizedIntervalMeasure] _
  filter_upwards
    [Lp.coeFn_lpSMul (r := (2 : ℝ≥0∞)) (uniformSineFeatureCompactDensityLInf v)
      (initializationGaussianChordReferenceKernelOperator n r (trigonometricFiveTestL2 i)),
    uniformSineFeatureCompactDensityLInf_coeFn_ae v,
    initializationGaussianChordReferenceKernelFiveTestActionL2_coeFn_ae n r i]
      with x hmul hv haction
  rw [initializationGaussianChordReferenceKernelOperator_fiveTest n r i] at hmul
  rw [initializationGaussianChordReferenceKernelOperator_fiveTest n r i]
  rw [hmul, Pi.smul_apply', smul_eq_mul, hv, haction]

/-- Every general-width weighted reference image lies in the source `L²`
unit ball when the compact section does. -/
theorem norm_initializationGaussianChordReferenceKernelWeightedFiveTestL2General_le_one
    (n r : ℕ) (v : C(Set.Icc (-1 : ℝ) 1, ℝ)) (hv : ‖v‖ ≤ 1) (i : Fin 5) :
    ‖initializationGaussianChordReferenceKernelWeightedFiveTestL2General n r v i‖ ≤ 1 := by
  refine (Lp.norm_le_of_ae_bound
    (f := initializationGaussianChordReferenceKernelWeightedFiveTestL2General n r v i)
    (C := 1) (by norm_num) ?_).trans_eq ?_
  · filter_upwards
      [initializationGaussianChordReferenceKernelWeightedFiveTestL2General_coeFn_ae n r v i]
      with x hx
    rw [hx, Real.norm_eq_abs, abs_mul]
    calc
      |uniformSineFeatureCompactDensityExtension v x| *
          |initializationGaussianChordReferenceKernelFiveTestAction n r i x| ≤
          ‖v‖ * 1 := by
        gcongr
        · exact abs_uniformSineFeatureCompactDensityExtension_le_norm v x
        · exact abs_initializationGaussianChordReferenceKernelFiveTestAction_le_one n r i x
      _ ≤ 1 := by simpa only [mul_one] using hv
  · rw [measureUnivNNReal_normalizedIntervalMeasure_generalWidthComparison]
    norm_num

private theorem initializationGaussianChordReferenceKernel_comm_general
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

private def generalFiniteTripleIntegrand
    (n r : ℕ) (v : C(Set.Icc (-1 : ℝ) 1, ℝ)) (i j : Fin 5)
    (q : (ℝ × ℝ) × (ℝ × ℝ)) : ℝ :=
  initializationOuterFeatureMatrixFiberGaussianChordReferenceKernel n r q.1.1 q.1.2 *
    (initializationOuterFeatureMatrixFiberGaussianChordReferenceKernel n r q.1.1 q.2.1 *
      initializationOuterFeatureMatrixFiberGaussianChordReferenceKernel n r q.1.2 q.2.2) *
    uniformSineFeatureCompactDensityExtension v q.1.1 *
    uniformSineFeatureCompactDensityExtension v q.1.2 *
    trigonometricFiveTest i q.2.1 * trigonometricFiveTest j q.2.2

private theorem integrable_generalFiniteTripleIntegrand
    (n r : ℕ) (v : C(Set.Icc (-1 : ℝ) 1, ℝ)) (i j : Fin 5) :
    Integrable (generalFiniteTripleIntegrand n r v i j)
      ((normalizedIntervalMeasure.prod normalizedIntervalMeasure).prod
        (normalizedIntervalMeasure.prod normalizedIntervalMeasure)) := by
  have hK := measurable_initializationOuterFeatureMatrixFiberGaussianChordReferenceKernel n r
  have hmeas : Measurable (generalFiniteTripleIntegrand n r v i j) := by
    unfold generalFiniteTripleIntegrand
    exact (((((hK.comp
      ((measurable_fst.comp measurable_fst).prodMk
        (measurable_snd.comp measurable_fst))).mul
      ((hK.comp ((measurable_fst.comp measurable_fst).prodMk
          (measurable_fst.comp measurable_snd))).mul
        (hK.comp ((measurable_snd.comp measurable_fst).prodMk
          (measurable_snd.comp measurable_snd))))).mul
      ((continuous_uniformSineFeatureCompactDensityExtension v).measurable.comp
        (measurable_fst.comp measurable_fst))).mul
      ((continuous_uniformSineFeatureCompactDensityExtension v).measurable.comp
        (measurable_snd.comp measurable_fst))).mul
      ((continuous_trigonometricFiveTest i).measurable.comp
        (measurable_fst.comp measurable_snd))).mul
      ((continuous_trigonometricFiveTest j).measurable.comp
        (measurable_snd.comp measurable_snd))
  apply Integrable.of_bound hmeas.aestronglyMeasurable (2 * (‖v‖ + 1) ^ 2)
  filter_upwards with q
  unfold generalFiniteTripleIntegrand
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_mul, abs_mul, abs_mul]
  have hhalf (a b : ℝ) :
      |initializationOuterFeatureMatrixFiberGaussianChordReferenceKernel n r a b| ≤
        1 / 2 := by
    rw [abs_of_nonneg
      (initializationOuterFeatureMatrixFiberGaussianChordReferenceKernel_nonneg n r a b)]
    exact initializationOuterFeatureMatrixFiberGaussianChordReferenceKernel_le_half n r a b
  calc
    |initializationOuterFeatureMatrixFiberGaussianChordReferenceKernel n r q.1.1 q.1.2| *
        (|initializationOuterFeatureMatrixFiberGaussianChordReferenceKernel n r q.1.1 q.2.1| *
          |initializationOuterFeatureMatrixFiberGaussianChordReferenceKernel n r q.1.2 q.2.2|) *
        |uniformSineFeatureCompactDensityExtension v q.1.1| *
        |uniformSineFeatureCompactDensityExtension v q.1.2| *
        |trigonometricFiveTest i q.2.1| * |trigonometricFiveTest j q.2.2| ≤
        (1 / 2 : ℝ) * ((1 / 2 : ℝ) * (1 / 2 : ℝ)) * ‖v‖ * ‖v‖ * 2 * 2 := by
      gcongr
      · exact hhalf _ _
      · exact hhalf _ _
      · exact hhalf _ _
      · exact abs_uniformSineFeatureCompactDensityExtension_le_norm v _
      · exact abs_uniformSineFeatureCompactDensityExtension_le_norm v _
      · exact abs_trigonometricFiveTest_le_two i _
      · exact abs_trigonometricFiveTest_le_two j _
    _ ≤ 2 * (‖v‖ + 1) ^ 2 := by nlinarith [norm_nonneg v]

private theorem integrable_generalFiniteKernel_mul_test
    (n r : ℕ) (i : Fin 5) (x : ℝ) :
    Integrable (fun a ↦
      initializationOuterFeatureMatrixFiberGaussianChordReferenceKernel n r x a *
        trigonometricFiveTest i a) normalizedIntervalMeasure := by
  apply Integrable.of_bound
    (((measurable_initializationOuterFeatureMatrixFiberGaussianChordReferenceKernel n r
      |>.comp (measurable_const.prodMk measurable_id))).mul
        (continuous_trigonometricFiveTest i).measurable |>.aestronglyMeasurable) 1
  filter_upwards with a
  change |initializationOuterFeatureMatrixFiberGaussianChordReferenceKernel n r x a *
    trigonometricFiveTest i a| ≤ 1
  rw [abs_mul,
    abs_of_nonneg
      (initializationOuterFeatureMatrixFiberGaussianChordReferenceKernel_nonneg n r x a)]
  calc
    _ ≤ (1 / 2 : ℝ) * 2 := by
      gcongr
      · exact initializationOuterFeatureMatrixFiberGaussianChordReferenceKernel_le_half n r x a
      · exact abs_trigonometricFiveTest_le_two i a
    _ = 1 := by norm_num

private theorem generalTripleKernelFiveTestMatrix_eq_nested
    (n r : ℕ) (v : C(Set.Icc (-1 : ℝ) 1, ℝ)) (i j : Fin 5) :
    initializationGaussianChordReferenceTripleKernelFiveTestMatrixGeneral n r v i j =
      ∫ y, (∫ x,
        initializationOuterFeatureMatrixFiberGaussianChordReferenceKernel n r y x *
          (uniformSineFeatureCompactDensityExtension v x *
            initializationGaussianChordReferenceKernelFiveTestAction n r i x)
        ∂normalizedIntervalMeasure) *
        (uniformSineFeatureCompactDensityExtension v y *
          initializationGaussianChordReferenceKernelFiveTestAction n r j y)
        ∂normalizedIntervalMeasure := by
  let ν : Measure ℝ := normalizedIntervalMeasure
  let H := generalFiniteTripleIntegrand n r v i j
  let G : ℝ × ℝ → ℝ := fun xy ↦
    initializationOuterFeatureMatrixFiberGaussianChordReferenceKernel n r xy.1 xy.2 *
      uniformSineFeatureCompactDensityExtension v xy.1 *
      uniformSineFeatureCompactDensityExtension v xy.2 *
      initializationGaussianChordReferenceKernelFiveTestAction n r i xy.1 *
      initializationGaussianChordReferenceKernelFiveTestAction n r j xy.2
  have hH := integrable_generalFiniteTripleIntegrand n r v i j
  rw [initializationGaussianChordReferenceTripleKernelFiveTestMatrixGeneral_apply_eq_integral]
  change (∫ q, H q ∂(ν.prod ν).prod (ν.prod ν)) = _
  rw [MeasureTheory.integral_prod _ hH]
  have hab (x y : ℝ) :
      (∫ ab : ℝ × ℝ, H ((x, y), ab) ∂ν.prod ν) =
        initializationOuterFeatureMatrixFiberGaussianChordReferenceKernel n r x y *
          uniformSineFeatureCompactDensityExtension v x *
          uniformSineFeatureCompactDensityExtension v y *
          initializationGaussianChordReferenceKernelFiveTestAction n r i x *
          initializationGaussianChordReferenceKernelFiveTestAction n r j y := by
    unfold H generalFiniteTripleIntegrand
    rw [show (fun ab : ℝ × ℝ ↦
        initializationOuterFeatureMatrixFiberGaussianChordReferenceKernel n r x y *
          (initializationOuterFeatureMatrixFiberGaussianChordReferenceKernel n r x ab.1 *
            initializationOuterFeatureMatrixFiberGaussianChordReferenceKernel n r y ab.2) *
          uniformSineFeatureCompactDensityExtension v x *
          uniformSineFeatureCompactDensityExtension v y *
          trigonometricFiveTest i ab.1 * trigonometricFiveTest j ab.2) =
        fun ab ↦
          (initializationOuterFeatureMatrixFiberGaussianChordReferenceKernel n r x y *
            uniformSineFeatureCompactDensityExtension v x *
            uniformSineFeatureCompactDensityExtension v y) *
          ((initializationOuterFeatureMatrixFiberGaussianChordReferenceKernel n r x ab.1 *
            trigonometricFiveTest i ab.1) *
           (initializationOuterFeatureMatrixFiberGaussianChordReferenceKernel n r y ab.2 *
            trigonometricFiveTest j ab.2)) by
      funext ab; ring,
      integral_const_mul,
      integral_prod_mul (μ := ν) (ν := ν)
        (fun a ↦ initializationOuterFeatureMatrixFiberGaussianChordReferenceKernel n r x a *
          trigonometricFiveTest i a)
        (fun b ↦ initializationOuterFeatureMatrixFiberGaussianChordReferenceKernel n r y b *
          trigonometricFiveTest j b)]
    unfold initializationGaussianChordReferenceKernelFiveTestAction
    ring
  have hinner : (fun xy : ℝ × ℝ ↦ ∫ ab, H (xy, ab) ∂ν.prod ν) = G := by
    funext xy
    exact hab xy.1 xy.2
  have hG : Integrable G (ν.prod ν) := by
    rw [← hinner]
    exact hH.integral_prod_left
  rw [hinner, ← integral_prod_swap]
  change (∫ z : ℝ × ℝ, (G ∘ Prod.swap) z ∂ν.prod ν) = _
  rw [MeasureTheory.integral_prod _ hG.swap]
  apply integral_congr_ae
  filter_upwards with y
  dsimp only [G, Function.comp_apply, Prod.swap, ν]
  rw [show (fun x ↦
      initializationOuterFeatureMatrixFiberGaussianChordReferenceKernel n r x y *
          uniformSineFeatureCompactDensityExtension v x *
        uniformSineFeatureCompactDensityExtension v y *
          initializationGaussianChordReferenceKernelFiveTestAction n r i x *
        initializationGaussianChordReferenceKernelFiveTestAction n r j y) =
      fun x ↦
        (initializationOuterFeatureMatrixFiberGaussianChordReferenceKernel n r y x *
          (uniformSineFeatureCompactDensityExtension v x *
            initializationGaussianChordReferenceKernelFiveTestAction n r i x)) *
        (uniformSineFeatureCompactDensityExtension v y *
          initializationGaussianChordReferenceKernelFiveTestAction n r j y) by
    funext x
    rw [initializationGaussianChordReferenceKernel_comm_general n r x y]
    ring]
  rw [integral_mul_const]

/-- Exact operator identification of the general finite triple-kernel matrix. -/
theorem third_inner_initializationGaussianChordReferenceKernelOperator_generalWeighted_eq
    (n r : ℕ) (v : C(Set.Icc (-1 : ℝ) 1, ℝ)) (i j : Fin 5) :
    (1 / 3 : ℝ) * inner ℝ
      (initializationGaussianChordReferenceKernelOperator n r
        (initializationGaussianChordReferenceKernelWeightedFiveTestL2General n r v i))
      (initializationGaussianChordReferenceKernelWeightedFiveTestL2General n r v j) =
      (1 / 3 : ℝ) *
        initializationGaussianChordReferenceTripleKernelFiveTestMatrixGeneral n r v i j := by
  congr 1
  rw [generalTripleKernelFiveTestMatrix_eq_nested, L2.inner_def]
  apply integral_congr_ae
  filter_upwards
    [initializationGaussianChordReferenceKernelOperator_coeFn_ae n r
      (initializationGaussianChordReferenceKernelWeightedFiveTestL2General n r v i),
     initializationGaussianChordReferenceKernelWeightedFiveTestL2General_coeFn_ae n r v j]
      with y hop hj
  rw [hop, hj, Real.inner_apply]
  unfold initializationGaussianChordReferenceKernelAction
  congr 1
  apply integral_congr_ae
  filter_upwards
    [initializationGaussianChordReferenceKernelWeightedFiveTestL2General_coeFn_ae n r v i]
      with x hi
  rw [hi]

/-- Bad event for the middle sine covariance on the general-width weighted
reference family. -/
def initializationFrozenHiddenTaylorGeneralReferenceWeightedSineCovarianceBadEvent
    (n r M : ℕ) (v : C(Set.Icc (-1 : ℝ) 1, ℝ)) (epsilon : ℝ) :
    Set (InitializationCoordinate n r → ℝ) :=
  {z | outerFeatureMatrixFiberFrozenHiddenTaylorSineCenteredCovarianceMatrix M
      (outerFeatureMatrixEnvironmentTuple n r z)
      (initializationGaussianChordReferenceKernelWeightedFiveTestL2General n r v)
      (initializationOuterFeatureMatrix n r z) ∈
        frozenHiddenTaylorSineCenteredCovarianceMatrixTwoSidedBadSet epsilon}

theorem measure_initializationFrozenHiddenTaylorGeneralReferenceWeightedSineCovarianceBadEvent_le
    {n r : ℕ} (M : ℕ) (v : C(Set.Icc (-1 : ℝ) 1, ℝ))
    (hv : ‖v‖ ≤ 1) {epsilon : ℝ} (hepsilon : 0 ≤ epsilon) :
    (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
      (initializationFrozenHiddenTaylorGeneralReferenceWeightedSineCovarianceBadEvent
        n r M v epsilon) ≤
      ENNReal.ofReal (∑ _ij : Fin 5 × Fin 5,
        4 * Real.exp (-(2 * epsilon) ^ 2 /
          (2 * ∑ _k : Fin n,
            boundedIntervalSubgaussianVariance 0 ((n : ℝ)⁻¹ * (2 * 1) ^ 2)))) := by
  exact
    measure_initialization_frozenHiddenTaylorSineCenteredCovarianceMatrixBadSet_le
      M (initializationGaussianChordReferenceKernelWeightedFiveTestL2General n r v)
      (B := 1) (by norm_num)
      (norm_initializationGaussianChordReferenceKernelWeightedFiveTestL2General_le_one
        n r v hv) hepsilon

private theorem abs_inner_generalReferenceWeighted_sub_fibreMean_lt_of_not_mem
    {n r : ℕ} (M : ℕ) (v : C(Set.Icc (-1 : ℝ) 1, ℝ))
    (epsilon : ℝ) {z : InitializationCoordinate n r → ℝ}
    (hgood : z ∉
      initializationFrozenHiddenTaylorGeneralReferenceWeightedSineCovarianceBadEvent
        n r M v epsilon)
    (i j : Fin 5) :
    |inner ℝ
        (frozenHiddenTaylorConditionalSineCovariance n r M
          (nonAmplitudeEnvironmentTuple n r z)
          (initializationGaussianChordReferenceKernelWeightedFiveTestL2General n r v i))
        (initializationGaussianChordReferenceKernelWeightedFiveTestL2General n r v j) -
      outerFeatureMatrixFiberFrozenHiddenTaylorSineBilinearMean M
        (outerFeatureMatrixEnvironmentTuple n r z)
        (initializationGaussianChordReferenceKernelWeightedFiveTestL2General n r v i)
        (initializationGaussianChordReferenceKernelWeightedFiveTestL2General n r v j)| <
      epsilon := by
  have hrows : initializationOuterFeatureMatrix n r z ∉
      outerFeatureMatrixFiberFrozenHiddenTaylorSineCenteredCovarianceMatrixBadEvent M
        (outerFeatureMatrixEnvironmentTuple n r z)
        (initializationGaussianChordReferenceKernelWeightedFiveTestL2General n r v) epsilon := by
    rw [← preimage_frozenHiddenTaylorSineCenteredCovarianceMatrixTwoSidedBadSet]
    exact hgood
  have h :=
    abs_inner_frozenHiddenTaylorConditionalSineCovariance_apply_sub_bilinearMean_lt
      M (outerFeatureMatrixEnvironmentTuple n r z)
      (initializationGaussianChordReferenceKernelWeightedFiveTestL2General n r v)
      epsilon (initializationOuterFeatureMatrix n r z) hrows i j
  simpa only [outerFeatureMatrixReassembly_environment_rows_eq] using h

private theorem integrable_kernel_mul_l2_prod
    (K : ℝ → ℝ → ℝ) (hK : Measurable (fun p : ℝ × ℝ ↦ K p.1 p.2))
    (hbound : ∀ x y, |K x y| ≤ 1) (f g : sourceL2) :
    Integrable (fun p : ℝ × ℝ ↦ K p.1 p.2 * f p.1 * g p.2)
      (normalizedIntervalMeasure.prod normalizedIntervalMeasure) := by
  have hfint : Integrable f normalizedIntervalMeasure :=
    (Lp.memLp f).integrable (by norm_num)
  have hgint : Integrable g normalizedIntervalMeasure :=
    (Lp.memLp g).integrable (by norm_num)
  have hdom : Integrable (fun p : ℝ × ℝ ↦ |f p.1| * |g p.2|)
      (normalizedIntervalMeasure.prod normalizedIntervalMeasure) :=
    hfint.norm.mul_prod hgint.norm
  apply Integrable.mono' hdom
    ((hK.mul ((Lp.stronglyMeasurable f).measurable.comp measurable_fst)).mul
      ((Lp.stronglyMeasurable g).measurable.comp measurable_snd)).aestronglyMeasurable
  filter_upwards with p
  change |K p.1 p.2 * f p.1 * g p.2| ≤ |f p.1| * |g p.2|
  rw [abs_mul, abs_mul]
  calc
    |K p.1 p.2| * |f p.1| * |g p.2| ≤ 1 * |f p.1| * |g p.2| := by
      gcongr
      exact hbound p.1 p.2
    _ = |f p.1| * |g p.2| := by ring

private theorem abs_frozenKernelIntegral_generalReferenceWeighted_sub_reference_le
    {n r : ℕ} (M : ℕ)
    (e : (Finset.univ \ initializationOuterFeatureCoordinates n r :
      Finset (InitializationCoordinate n r)) → ℝ)
    (v : C(Set.Icc (-1 : ℝ) 1, ℝ)) (hv : ‖v‖ ≤ 1)
    (i j : Fin 5) {epsilon : ℝ} (hepsilon : 0 ≤ epsilon)
    (happrox : ∀ x ∈ Set.Icc (-1 : ℝ) 1, ∀ y ∈ Set.Icc (-1 : ℝ) 1,
      |outerFeatureMatrixFiberFrozenHiddenTaylorGaussianChordKernel M e x y -
        initializationOuterFeatureMatrixFiberGaussianChordReferenceKernel n r x y| ≤ epsilon) :
    |(∫ x, ∫ y, outerFeatureMatrixFiberFrozenHiddenTaylorGaussianChordKernel M e x y *
          initializationGaussianChordReferenceKernelWeightedFiveTestL2General n r v i x *
          initializationGaussianChordReferenceKernelWeightedFiveTestL2General n r v j y
        ∂normalizedIntervalMeasure ∂normalizedIntervalMeasure) -
      ∫ x, ∫ y, initializationOuterFeatureMatrixFiberGaussianChordReferenceKernel n r x y *
          initializationGaussianChordReferenceKernelWeightedFiveTestL2General n r v i x *
          initializationGaussianChordReferenceKernelWeightedFiveTestL2General n r v j y
        ∂normalizedIntervalMeasure ∂normalizedIntervalMeasure| ≤ epsilon := by
  let fi := initializationGaussianChordReferenceKernelWeightedFiveTestL2General n r v i
  let fj := initializationGaussianChordReferenceKernelWeightedFiveTestL2General n r v j
  have hfi : ∀ᵐ x ∂normalizedIntervalMeasure, |fi x| ≤ 1 := by
    filter_upwards
      [initializationGaussianChordReferenceKernelWeightedFiveTestL2General_coeFn_ae n r v i]
      with x hx
    rw [hx, abs_mul]
    exact (mul_le_mul
      (abs_uniformSineFeatureCompactDensityExtension_le_norm v x)
      (abs_initializationGaussianChordReferenceKernelFiveTestAction_le_one n r i x)
      (abs_nonneg _) (norm_nonneg v)).trans (by simpa only [mul_one] using hv)
  have hfj : ∀ᵐ y ∂normalizedIntervalMeasure, |fj y| ≤ 1 := by
    filter_upwards
      [initializationGaussianChordReferenceKernelWeightedFiveTestL2General_coeFn_ae n r v j]
      with y hy
    rw [hy, abs_mul]
    exact (mul_le_mul
      (abs_uniformSineFeatureCompactDensityExtension_le_norm v y)
      (abs_initializationGaussianChordReferenceKernelFiveTestAction_le_one n r j y)
      (abs_nonneg _) (norm_nonneg v)).trans (by simpa only [mul_one] using hv)
  have hfrozen := integrable_kernel_mul_l2_prod
    (outerFeatureMatrixFiberFrozenHiddenTaylorGaussianChordKernel M e)
    (measurable_outerFeatureMatrixFiberFrozenHiddenTaylorGaussianChordKernel_source M e)
    (fun x y ↦ by
      rw [abs_of_nonneg
        (outerFeatureMatrixFiberFrozenHiddenTaylorGaussianChordKernel_nonneg M e x y)]
      exact (outerFeatureMatrixFiberFrozenHiddenTaylorGaussianChordKernel_le_half M e x y).trans
        (by norm_num)) fi fj
  have href := integrable_kernel_mul_l2_prod
    (initializationOuterFeatureMatrixFiberGaussianChordReferenceKernel n r)
    (measurable_initializationOuterFeatureMatrixFiberGaussianChordReferenceKernel n r)
    (fun x y ↦ by
      rw [abs_of_nonneg
        (initializationOuterFeatureMatrixFiberGaussianChordReferenceKernel_nonneg n r x y)]
      exact (initializationOuterFeatureMatrixFiberGaussianChordReferenceKernel_le_half n r x y).trans
        (by norm_num)) fi fj
  change |(∫ x, ∫ y,
      outerFeatureMatrixFiberFrozenHiddenTaylorGaussianChordKernel M e x y * fi x * fj y
        ∂normalizedIntervalMeasure ∂normalizedIntervalMeasure) -
    ∫ x, ∫ y,
      initializationOuterFeatureMatrixFiberGaussianChordReferenceKernel n r x y * fi x * fj y
        ∂normalizedIntervalMeasure ∂normalizedIntervalMeasure| ≤ epsilon
  rw [← integral_prod _ hfrozen, ← integral_prod _ href, ← integral_sub hfrozen href]
  rw [← Real.norm_eq_abs]
  calc
    ‖∫ p : ℝ × ℝ,
        outerFeatureMatrixFiberFrozenHiddenTaylorGaussianChordKernel M e p.1 p.2 *
              fi p.1 * fj p.2 -
            initializationOuterFeatureMatrixFiberGaussianChordReferenceKernel n r p.1 p.2 *
              fi p.1 * fj p.2
        ∂normalizedIntervalMeasure.prod normalizedIntervalMeasure‖ ≤
        epsilon * (normalizedIntervalMeasure.prod normalizedIntervalMeasure).real Set.univ :=
      norm_integral_le_of_norm_le_const (by
        have hIcc : ∀ᵐ x ∂normalizedIntervalMeasure, x ∈ Set.Icc (-1 : ℝ) 1 := by
          rw [normalizedIntervalMeasure]
          exact Measure.ae_smul_measure (ae_restrict_mem measurableSet_Icc)
            (1 / 2 : ENNReal)
        refine (Measure.ae_prod_iff_ae_ae (p := fun p : ℝ × ℝ ↦
          ‖outerFeatureMatrixFiberFrozenHiddenTaylorGaussianChordKernel M e p.1 p.2 *
                fi p.1 * fj p.2 -
              initializationOuterFeatureMatrixFiberGaussianChordReferenceKernel n r p.1 p.2 *
                fi p.1 * fj p.2‖ ≤ epsilon) ?_).2 ?_
        · exact measurableSet_le
            (((measurable_outerFeatureMatrixFiberFrozenHiddenTaylorGaussianChordKernel_source M e
                |>.mul ((Lp.stronglyMeasurable fi).measurable.comp measurable_fst))
                |>.mul ((Lp.stronglyMeasurable fj).measurable.comp measurable_snd))
              |>.sub
                ((measurable_initializationOuterFeatureMatrixFiberGaussianChordReferenceKernel n r
                    |>.mul ((Lp.stronglyMeasurable fi).measurable.comp measurable_fst))
                  |>.mul ((Lp.stronglyMeasurable fj).measurable.comp measurable_snd))
              |>.norm) measurable_const
        · filter_upwards [hIcc, hfi] with x hx hfix
          filter_upwards [hIcc, hfj] with y hy hfjy
          rw [Real.norm_eq_abs, show
            outerFeatureMatrixFiberFrozenHiddenTaylorGaussianChordKernel M e x y * fi x * fj y -
                initializationOuterFeatureMatrixFiberGaussianChordReferenceKernel n r x y *
                  fi x * fj y =
              (outerFeatureMatrixFiberFrozenHiddenTaylorGaussianChordKernel M e x y -
                initializationOuterFeatureMatrixFiberGaussianChordReferenceKernel n r x y) *
                  fi x * fj y by ring]
          simp only [abs_mul]
          calc
            |outerFeatureMatrixFiberFrozenHiddenTaylorGaussianChordKernel M e x y -
                initializationOuterFeatureMatrixFiberGaussianChordReferenceKernel n r x y| *
                |fi x| * |fj y| ≤ epsilon * 1 * 1 := by
              gcongr
              exact happrox x hx y hy
            _ = epsilon := by ring)
    _ = epsilon := by simp [Measure.real]

theorem abs_generalReferenceWeighted_sineCovariance_sub_referenceOperator_le
    {n r : ℕ} (hn : n ≠ 0) (M : ℕ)
    (v : C(Set.Icc (-1 : ℝ) 1, ℝ)) (hv : ‖v‖ ≤ 1)
    {sineEpsilon kernelError : ℝ} (hkernelError : 0 ≤ kernelError)
    {z : InitializationCoordinate n r → ℝ}
    (hgood : z ∉
      initializationFrozenHiddenTaylorGeneralReferenceWeightedSineCovarianceBadEvent
        n r M v sineEpsilon)
    (happrox : ∀ x ∈ Set.Icc (-1 : ℝ) 1, ∀ y ∈ Set.Icc (-1 : ℝ) 1,
      |outerFeatureMatrixFiberFrozenHiddenTaylorGaussianChordKernel M
          (outerFeatureMatrixEnvironmentTuple n r z) x y -
        initializationOuterFeatureMatrixFiberGaussianChordReferenceKernel n r x y| ≤
          kernelError)
    (i j : Fin 5) :
    |inner ℝ
          (frozenHiddenTaylorConditionalSineCovariance n r M
            (nonAmplitudeEnvironmentTuple n r z)
            (initializationGaussianChordReferenceKernelWeightedFiveTestL2General n r v i))
          (initializationGaussianChordReferenceKernelWeightedFiveTestL2General n r v j) -
        inner ℝ
          (initializationGaussianChordReferenceKernelOperator n r
            (initializationGaussianChordReferenceKernelWeightedFiveTestL2General n r v i))
          (initializationGaussianChordReferenceKernelWeightedFiveTestL2General n r v j)| ≤
      sineEpsilon + kernelError := by
  let mean := outerFeatureMatrixFiberFrozenHiddenTaylorSineBilinearMean M
    (outerFeatureMatrixEnvironmentTuple n r z)
    (initializationGaussianChordReferenceKernelWeightedFiveTestL2General n r v i)
    (initializationGaussianChordReferenceKernelWeightedFiveTestL2General n r v j)
  have hpopulation : |mean - inner ℝ
      (initializationGaussianChordReferenceKernelOperator n r
        (initializationGaussianChordReferenceKernelWeightedFiveTestL2General n r v i))
      (initializationGaussianChordReferenceKernelWeightedFiveTestL2General n r v j)| ≤
      kernelError := by
    dsimp only [mean]
    rw [outerFeatureMatrixFiberFrozenHiddenTaylorSineBilinearMean_eq_kernel_l2 hn]
    rw [inner_initializationGaussianChordReferenceKernelOperator_eq_integral_kernel]
    exact abs_frozenKernelIntegral_generalReferenceWeighted_sub_reference_le
      M (outerFeatureMatrixEnvironmentTuple n r z) v hv i j hkernelError happrox
  exact (abs_sub_le _ mean _).trans <| add_le_add
    (abs_inner_generalReferenceWeighted_sub_fibreMean_lt_of_not_mem
      M v sineEpsilon hgood i j).le hpopulation

/-- Joint strong-cosine-image and general-width weighted-sine event. -/
def initializationFrozenHiddenTaylorGeneralWidthReferenceWeightedJointGoodEvent
    (n r N M : ℕ) (B A W H deviation tau : ℝ)
    (v : C(Set.Icc (-1 : ℝ) 1, ℝ)) (cosineEpsilon sineEpsilon : ℝ) :
    Set (InitializationCoordinate n r → ℝ) :=
  initializationFrozenHiddenTaylorCosineImageReferenceGoodEvent
      n r N M B A W H deviation tau cosineEpsilon ∩
    (initializationFrozenHiddenTaylorGeneralReferenceWeightedSineCovarianceBadEvent
      n r M v sineEpsilon)ᶜ

/-- At independent widths `n,r`, the empirical adapted Gram is entrywise
close to one third of the exact general finite triple-kernel matrix. -/
theorem abs_frozenHiddenTaylorKernelAdaptedGram_sub_generalTriple_le_of_mem
    {n r N : ℕ} (hn : n ≠ 0) (M : ℕ) (B A W H deviation tau : ℝ)
    (v : C(Set.Icc (-1 : ℝ) 1, ℝ)) (hv : ‖v‖ ≤ 1)
    (cosineEpsilon sineEpsilon : ℝ)
    {z : InitializationCoordinate n r → ℝ}
    (hcenter : 1 ≤ ((n : ℝ) + 1) * H)
    (hsmall : initializationFrozenHiddenTaylorGaussianChordUniformError n r M H ≤ 1)
    (hgood : z ∈ initializationFrozenHiddenTaylorGeneralWidthReferenceWeightedJointGoodEvent
      n r N M B A W H deviation tau v cosineEpsilon sineEpsilon)
    (i j : Fin 5) :
    |frozenHiddenTaylorConditionalCosineKernelAdaptedAnalysisGram
          (n := n) (r := r) (M := M) (nonAmplitudeEnvironmentTuple n r z)
          (uniformSineFeatureCompactDensityExtension v)
          (continuous_uniformSineFeatureCompactDensityExtension v)
          trigonometricFiveTests i j -
        (1 / 3 : ℝ) *
          initializationGaussianChordReferenceTripleKernelFiveTestMatrixGeneral n r v i j| ≤
      (2 * (cosineEpsilon + 2 *
          (initializationFrozenHiddenTaylorGaussianChordUniformError n r M H +
            (deviation +
              initializationOuterFeatureMatrixFiberGaussianChordReferenceAbsTailMeshExcess
                n r N tau))) +
        (sineEpsilon +
          (initializationFrozenHiddenTaylorGaussianChordUniformError n r M H +
            (deviation +
              initializationOuterFeatureMatrixFiberGaussianChordReferenceAbsTailMeshExcess
                n r N tau)))) / 3 := by
  let e := nonAmplitudeEnvironmentTuple n r z
  let E := initializationFrozenHiddenTaylorGaussianChordUniformError n r M H +
    (deviation +
      initializationOuterFeatureMatrixFiberGaussianChordReferenceAbsTailMeshExcess n r N tau)
  let delta := cosineEpsilon + 2 * E
  let eta := sineEpsilon + E
  rcases hgood with ⟨hcosine, hsine⟩
  have hfactorial := hcosine.1.1
  have htail := hcosine.1.2
  have happrox : ∀ x ∈ Icc (-1 : ℝ) 1, ∀ y ∈ Icc (-1 : ℝ) 1,
      |outerFeatureMatrixFiberFrozenHiddenTaylorGaussianChordKernel M
          (outerFeatureMatrixEnvironmentTuple n r z) x y -
        initializationOuterFeatureMatrixFiberGaussianChordReferenceKernel n r x y| ≤ E := by
    exact
      abs_frozenHiddenTaylorGaussianChordKernel_sub_reference_le_of_mem_and_not_mem_tail
        B A W H hcenter hfactorial M hsmall htail
  have hE : 0 ≤ E :=
    (abs_nonneg _).trans (happrox 0 (by norm_num) 0 (by norm_num))
  have hmultiplier : ‖sourceL2Multiplication (uniformSineFeatureCompactDensityLInf v)‖ ≤ 1 :=
    (sourceL2Multiplication_norm_le _).trans
      ((norm_uniformSineFeatureCompactDensityLInf_le v).trans hv)
  have houter (q : Fin 5) :
      ‖frozenHiddenTaylorConditionalCosineCovariance n r M e
            (trigonometricFiveTests q) -
          initializationGaussianChordReferenceKernelOperator n r
            (trigonometricFiveTests q)‖ ≤ delta := by
    change ‖frozenHiddenTaylorConditionalCosineCovariance n r M e
            (trigonometricFiveTestL2 q) -
          initializationGaussianChordReferenceKernelOperator n r
            (trigonometricFiveTestL2 q)‖ ≤ delta
    rw [initializationGaussianChordReferenceKernelOperator_fiveTest]
    exact
      norm_frozenHiddenTaylorConditionalCosineCovariance_fiveTest_sub_referenceAction_le_of_mem
        hn B A W H hcenter M cosineEpsilon hsmall hcosine q
  have hweighted (q : Fin 5) :
      ‖frozenHiddenTaylorConditionalCosineKernelAdaptedWeightedImage (M := M) e v
            (trigonometricFiveTests q) -
          initializationGaussianChordReferenceKernelWeightedFiveTestL2General n r v q‖ ≤
        delta := by
    unfold frozenHiddenTaylorConditionalCosineKernelAdaptedWeightedImage
      initializationGaussianChordReferenceKernelWeightedFiveTestL2General
    rw [← map_sub]
    calc
      _ ≤ ‖sourceL2Multiplication (uniformSineFeatureCompactDensityLInf v)‖ *
          ‖frozenHiddenTaylorConditionalCosineCovariance n r M e
              (trigonometricFiveTests q) -
            initializationGaussianChordReferenceKernelOperator n r
              (trigonometricFiveTests q)‖ :=
        (sourceL2Multiplication (uniformSineFeatureCompactDensityLInf v)).le_opNorm _
      _ ≤ 1 * delta := by gcongr; exact houter q
      _ = delta := one_mul _
  have hactual (q : Fin 5) :
      ‖frozenHiddenTaylorConditionalCosineKernelAdaptedWeightedImage (M := M) e v
        (trigonometricFiveTests q)‖ ≤ 1 := by
    unfold frozenHiddenTaylorConditionalCosineKernelAdaptedWeightedImage
    calc
      _ ≤ ‖sourceL2Multiplication (uniformSineFeatureCompactDensityLInf v)‖ *
            ‖frozenHiddenTaylorConditionalCosineCovariance n r M e
              (trigonometricFiveTests q)‖ :=
        (sourceL2Multiplication (uniformSineFeatureCompactDensityLInf v)).le_opNorm _
      _ ≤ 1 * (1 * 1) := by
        gcongr
        calc
          _ ≤ ‖frozenHiddenTaylorConditionalCosineCovariance n r M e‖ *
                ‖trigonometricFiveTests q‖ :=
            (frozenHiddenTaylorConditionalCosineCovariance n r M e).le_opNorm _
          _ ≤ 1 * 1 := by
            gcongr
            · exact norm_frozenHiddenTaylorConditionalCosineCovariance_le_one hn r M e
            · simpa only [trigonometricFiveTests] using
                (orthonormal_trigonometricFiveTests.norm_eq_one q).le
      _ = 1 := by ring
  have hreference (q : Fin 5) :
      ‖initializationGaussianChordReferenceKernelWeightedFiveTestL2General n r v q‖ ≤ 1 :=
    norm_initializationGaussianChordReferenceKernelWeightedFiveTestL2General_le_one n r v hv q
  have hdelta : 0 ≤ delta :=
    (norm_nonneg
      (frozenHiddenTaylorConditionalCosineKernelAdaptedWeightedImage (M := M) e v
          (trigonometricFiveTests 0) -
        initializationGaussianChordReferenceKernelWeightedFiveTestL2General n r v 0)).trans
      (hweighted 0)
  have hmiddle (q s : Fin 5) :
      |inner ℝ
            (frozenHiddenTaylorConditionalSineCovariance n r M e
              (initializationGaussianChordReferenceKernelWeightedFiveTestL2General n r v q))
            (initializationGaussianChordReferenceKernelWeightedFiveTestL2General n r v s) -
          inner ℝ
            (initializationGaussianChordReferenceKernelOperator n r
              (initializationGaussianChordReferenceKernelWeightedFiveTestL2General n r v q))
            (initializationGaussianChordReferenceKernelWeightedFiveTestL2General n r v s)| ≤
        eta :=
    abs_generalReferenceWeighted_sineCovariance_sub_referenceOperator_le
      hn M v hv hE hsine happrox q s
  rw [frozenHiddenTaylorConditionalCosineKernelAdaptedAnalysisGram_apply_operator]
  rw [← third_inner_initializationGaussianChordReferenceKernelOperator_generalWeighted_eq]
  exact abs_third_inner_two_contractions_family_sub_le
    (frozenHiddenTaylorConditionalSineCovariance n r M e)
    (initializationGaussianChordReferenceKernelOperator n r)
    (norm_frozenHiddenTaylorConditionalSineCovariance_le_one hn r M e)
    (fun q ↦ frozenHiddenTaylorConditionalCosineKernelAdaptedWeightedImage (M := M) e v
      (trigonometricFiveTests q))
    (initializationGaussianChordReferenceKernelWeightedFiveTestL2General n r v)
    hdelta hactual hreference hweighted hmiddle i j

end

end MMNNTrain
