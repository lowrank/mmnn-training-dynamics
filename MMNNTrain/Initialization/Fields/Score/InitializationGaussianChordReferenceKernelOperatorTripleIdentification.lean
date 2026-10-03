import MMNNTrain.Initialization.Fields.Score.InitializationGaussianChordReferenceKernelOperator

/-!
# Finite reference triple kernel in operator form

This file identifies the explicit four-source-variable finite triple matrix
with the corresponding `K M_v K` inner product.  The factor `1/3` is retained
literally, matching the initialized-amplitude normalization.
-/

namespace MMNNTrain

open MeasureTheory Set
open scoped ENNReal

noncomputable section

private instance : IsFiniteMeasure normalizedIntervalMeasure := ⟨by
  rw [normalizedIntervalMeasure_univ]
  norm_num⟩

private theorem measureUnivNNReal_normalizedIntervalMeasure_tripleOperator :
    measureUnivNNReal normalizedIntervalMeasure = 1 := by
  change (normalizedIntervalMeasure Set.univ).toNNReal = 1
  rw [normalizedIntervalMeasure_univ]
  norm_num

private abbrev sourceL2 := Lp ℝ 2 normalizedIntervalMeasure

/-- The section-weighted finite reference-kernel image of the `i`th test. -/
def initializationGaussianChordReferenceKernelWeightedFiveTestL2
    (t : ℕ) (v : C(Set.Icc (-1 : ℝ) 1, ℝ)) (i : Fin 5) : sourceL2 :=
  sourceL2Multiplication (uniformSineFeatureCompactDensityLInf v)
    (initializationGaussianChordReferenceKernelOperator t t (trigonometricFiveTestL2 i))

theorem initializationGaussianChordReferenceKernelWeightedFiveTestL2_coeFn_ae
    (t : ℕ) (v : C(Set.Icc (-1 : ℝ) 1, ℝ)) (i : Fin 5) :
    initializationGaussianChordReferenceKernelWeightedFiveTestL2 t v i =ᵐ[
      normalizedIntervalMeasure] fun x ↦
        uniformSineFeatureCompactDensityExtension v x *
          initializationGaussianChordReferenceKernelFiveTestAction t t i x := by
  unfold initializationGaussianChordReferenceKernelWeightedFiveTestL2
  change (uniformSineFeatureCompactDensityLInf v •
    initializationGaussianChordReferenceKernelOperator t t (trigonometricFiveTestL2 i) :
      sourceL2) =ᵐ[normalizedIntervalMeasure] _
  filter_upwards
    [Lp.coeFn_lpSMul (r := (2 : ℝ≥0∞)) (uniformSineFeatureCompactDensityLInf v)
      (initializationGaussianChordReferenceKernelOperator t t (trigonometricFiveTestL2 i)),
     uniformSineFeatureCompactDensityLInf_coeFn_ae v,
     initializationGaussianChordReferenceKernelFiveTestActionL2_coeFn_ae t t i]
      with x hmul hv haction
  rw [initializationGaussianChordReferenceKernelOperator_fiveTest t t i] at hmul
  rw [initializationGaussianChordReferenceKernelOperator_fiveTest t t i]
  rw [hmul, Pi.smul_apply', smul_eq_mul, hv, haction]

/-- Every section-weighted finite reference image lies in the source `L²`
unit ball when the compact section does. -/
theorem norm_initializationGaussianChordReferenceKernelWeightedFiveTestL2_le_one
    (t : ℕ) (v : C(Set.Icc (-1 : ℝ) 1, ℝ)) (hv : ‖v‖ ≤ 1) (i : Fin 5) :
    ‖initializationGaussianChordReferenceKernelWeightedFiveTestL2 t v i‖ ≤ 1 := by
  refine (Lp.norm_le_of_ae_bound
    (f := initializationGaussianChordReferenceKernelWeightedFiveTestL2 t v i)
    (C := 1) (by norm_num) ?_).trans_eq ?_
  · filter_upwards
      [initializationGaussianChordReferenceKernelWeightedFiveTestL2_coeFn_ae t v i]
      with x hx
    rw [hx, Real.norm_eq_abs, abs_mul]
    calc
      |uniformSineFeatureCompactDensityExtension v x| *
          |initializationGaussianChordReferenceKernelFiveTestAction t t i x| ≤
          ‖v‖ * 1 := by
        gcongr
        · exact abs_uniformSineFeatureCompactDensityExtension_le_norm v x
        · exact abs_initializationGaussianChordReferenceKernelFiveTestAction_le_one t t i x
      _ ≤ 1 := by simpa only [mul_one] using hv
  · rw [measureUnivNNReal_normalizedIntervalMeasure_tripleOperator]
    norm_num

private theorem initializationGaussianChordReferenceKernel_comm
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

private def finiteTripleIntegrand
    (t : ℕ) (v : C(Set.Icc (-1 : ℝ) 1, ℝ)) (i j : Fin 5)
    (q : (ℝ × ℝ) × (ℝ × ℝ)) : ℝ :=
  initializationOuterFeatureMatrixFiberGaussianChordReferenceKernel t t q.1.1 q.1.2 *
    (initializationOuterFeatureMatrixFiberGaussianChordReferenceKernel t t q.1.1 q.2.1 *
      initializationOuterFeatureMatrixFiberGaussianChordReferenceKernel t t q.1.2 q.2.2) *
    uniformSineFeatureCompactDensityExtension v q.1.1 *
    uniformSineFeatureCompactDensityExtension v q.1.2 *
    trigonometricFiveTest i q.2.1 * trigonometricFiveTest j q.2.2

private theorem integrable_finiteTripleIntegrand
    (t : ℕ) (v : C(Set.Icc (-1 : ℝ) 1, ℝ)) (i j : Fin 5) :
    Integrable (finiteTripleIntegrand t v i j)
      ((normalizedIntervalMeasure.prod normalizedIntervalMeasure).prod
        (normalizedIntervalMeasure.prod normalizedIntervalMeasure)) := by
  have hmeas : Measurable (finiteTripleIntegrand t v i j) := by
    unfold finiteTripleIntegrand
    have hK := measurable_initializationOuterFeatureMatrixFiberGaussianChordReferenceKernel t t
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
  unfold finiteTripleIntegrand
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_mul, abs_mul, abs_mul]
  have hK (a b : ℝ) :
      |initializationOuterFeatureMatrixFiberGaussianChordReferenceKernel t t a b| ≤ 1 / 2 := by
    rw [abs_of_nonneg
      (initializationOuterFeatureMatrixFiberGaussianChordReferenceKernel_nonneg t t a b)]
    exact initializationOuterFeatureMatrixFiberGaussianChordReferenceKernel_le_half t t a b
  calc
    |initializationOuterFeatureMatrixFiberGaussianChordReferenceKernel t t q.1.1 q.1.2| *
        (|initializationOuterFeatureMatrixFiberGaussianChordReferenceKernel t t q.1.1 q.2.1| *
          |initializationOuterFeatureMatrixFiberGaussianChordReferenceKernel t t q.1.2 q.2.2|) *
        |uniformSineFeatureCompactDensityExtension v q.1.1| *
        |uniformSineFeatureCompactDensityExtension v q.1.2| *
        |trigonometricFiveTest i q.2.1| * |trigonometricFiveTest j q.2.2| ≤
        (1 / 2 : ℝ) * ((1 / 2 : ℝ) * (1 / 2 : ℝ)) * ‖v‖ * ‖v‖ * 2 * 2 := by
      gcongr
      · exact hK _ _
      · exact hK _ _
      · exact hK _ _
      · exact abs_uniformSineFeatureCompactDensityExtension_le_norm v _
      · exact abs_uniformSineFeatureCompactDensityExtension_le_norm v _
      · exact abs_trigonometricFiveTest_le_two i _
      · exact abs_trigonometricFiveTest_le_two j _
    _ ≤ 2 * (‖v‖ + 1) ^ 2 := by nlinarith [norm_nonneg v]

private theorem integrable_finiteKernel_mul_test
    (t : ℕ) (i : Fin 5) (x : ℝ) :
    Integrable (fun a ↦
      initializationOuterFeatureMatrixFiberGaussianChordReferenceKernel t t x a *
        trigonometricFiveTest i a) normalizedIntervalMeasure := by
  apply Integrable.of_bound
    (((measurable_initializationOuterFeatureMatrixFiberGaussianChordReferenceKernel t t
      |>.comp (measurable_const.prodMk measurable_id))).mul
        (continuous_trigonometricFiveTest i).measurable |>.aestronglyMeasurable) 1
  filter_upwards with a
  change |initializationOuterFeatureMatrixFiberGaussianChordReferenceKernel t t x a *
    trigonometricFiveTest i a| ≤ 1
  rw [abs_mul,
    abs_of_nonneg
      (initializationOuterFeatureMatrixFiberGaussianChordReferenceKernel_nonneg t t x a)]
  calc
    initializationOuterFeatureMatrixFiberGaussianChordReferenceKernel t t x a *
        |trigonometricFiveTest i a| ≤ (1 / 2 : ℝ) * 2 := by
      gcongr
      · exact initializationOuterFeatureMatrixFiberGaussianChordReferenceKernel_le_half t t x a
      · exact abs_trigonometricFiveTest_le_two i a
    _ = 1 := by norm_num

private theorem finiteTripleMatrix_eq_nested
    (t : ℕ) (v : C(Set.Icc (-1 : ℝ) 1, ℝ)) (i j : Fin 5) :
    initializationGaussianChordReferenceTripleKernelFiveTestMatrix t v i j =
      ∫ y, (∫ x,
        initializationOuterFeatureMatrixFiberGaussianChordReferenceKernel t t y x *
          (uniformSineFeatureCompactDensityExtension v x *
            initializationGaussianChordReferenceKernelFiveTestAction t t i x)
        ∂normalizedIntervalMeasure) *
        (uniformSineFeatureCompactDensityExtension v y *
          initializationGaussianChordReferenceKernelFiveTestAction t t j y)
        ∂normalizedIntervalMeasure := by
  let ν : Measure ℝ := normalizedIntervalMeasure
  let H := finiteTripleIntegrand t v i j
  let G : ℝ × ℝ → ℝ := fun xy ↦
    initializationOuterFeatureMatrixFiberGaussianChordReferenceKernel t t xy.1 xy.2 *
      uniformSineFeatureCompactDensityExtension v xy.1 *
      uniformSineFeatureCompactDensityExtension v xy.2 *
      initializationGaussianChordReferenceKernelFiveTestAction t t i xy.1 *
      initializationGaussianChordReferenceKernelFiveTestAction t t j xy.2
  have hH := integrable_finiteTripleIntegrand t v i j
  rw [initializationGaussianChordReferenceTripleKernelFiveTestMatrix_apply_eq_integral]
  change (∫ q, H q ∂(ν.prod ν).prod (ν.prod ν)) = _
  rw [MeasureTheory.integral_prod _ hH]
  have hab (x y : ℝ) :
      (∫ ab : ℝ × ℝ, H ((x, y), ab) ∂ν.prod ν) =
        initializationOuterFeatureMatrixFiberGaussianChordReferenceKernel t t x y *
          uniformSineFeatureCompactDensityExtension v x *
          uniformSineFeatureCompactDensityExtension v y *
          initializationGaussianChordReferenceKernelFiveTestAction t t i x *
          initializationGaussianChordReferenceKernelFiveTestAction t t j y := by
    unfold H finiteTripleIntegrand
    rw [show (fun ab : ℝ × ℝ ↦
        initializationOuterFeatureMatrixFiberGaussianChordReferenceKernel t t x y *
          (initializationOuterFeatureMatrixFiberGaussianChordReferenceKernel t t x ab.1 *
            initializationOuterFeatureMatrixFiberGaussianChordReferenceKernel t t y ab.2) *
          uniformSineFeatureCompactDensityExtension v x *
          uniformSineFeatureCompactDensityExtension v y *
          trigonometricFiveTest i ab.1 * trigonometricFiveTest j ab.2) =
        fun ab ↦
          (initializationOuterFeatureMatrixFiberGaussianChordReferenceKernel t t x y *
            uniformSineFeatureCompactDensityExtension v x *
            uniformSineFeatureCompactDensityExtension v y) *
          ((initializationOuterFeatureMatrixFiberGaussianChordReferenceKernel t t x ab.1 *
            trigonometricFiveTest i ab.1) *
           (initializationOuterFeatureMatrixFiberGaussianChordReferenceKernel t t y ab.2 *
            trigonometricFiveTest j ab.2)) by
      funext ab; ring,
      integral_const_mul,
      integral_prod_mul (μ := ν) (ν := ν)
        (fun a ↦ initializationOuterFeatureMatrixFiberGaussianChordReferenceKernel t t x a *
          trigonometricFiveTest i a)
        (fun b ↦ initializationOuterFeatureMatrixFiberGaussianChordReferenceKernel t t y b *
          trigonometricFiveTest j b)]
    unfold initializationGaussianChordReferenceKernelFiveTestAction
    ring
  have hinner : (fun xy : ℝ × ℝ ↦ ∫ ab, H (xy, ab) ∂ν.prod ν) = G := by
    funext xy
    exact hab xy.1 xy.2
  have hG : Integrable G (ν.prod ν) := by
    rw [← hinner]
    exact hH.integral_prod_left
  rw [hinner]
  rw [← integral_prod_swap]
  change (∫ z : ℝ × ℝ, (G ∘ Prod.swap) z ∂ν.prod ν) = _
  rw [MeasureTheory.integral_prod _ hG.swap]
  apply integral_congr_ae
  filter_upwards with y
  dsimp only [G, Function.comp_apply, Prod.swap, ν]
  rw [show (fun x ↦
      initializationOuterFeatureMatrixFiberGaussianChordReferenceKernel t t x y *
          uniformSineFeatureCompactDensityExtension v x *
        uniformSineFeatureCompactDensityExtension v y *
          initializationGaussianChordReferenceKernelFiveTestAction t t i x *
        initializationGaussianChordReferenceKernelFiveTestAction t t j y) =
      fun x ↦
        (initializationOuterFeatureMatrixFiberGaussianChordReferenceKernel t t y x *
          (uniformSineFeatureCompactDensityExtension v x *
            initializationGaussianChordReferenceKernelFiveTestAction t t i x)) *
        (uniformSineFeatureCompactDensityExtension v y *
          initializationGaussianChordReferenceKernelFiveTestAction t t j y) by
    funext x
    rw [initializationGaussianChordReferenceKernel_comm t t x y]
    ring]
  rw [integral_mul_const]

/-- Exact operator form of the scaled finite triple-kernel matrix entry. -/
theorem third_inner_initializationGaussianChordReferenceKernelOperator_weightedFiveTest_eq
    (t : ℕ) (v : C(Set.Icc (-1 : ℝ) 1, ℝ)) (i j : Fin 5) :
    (1 / 3 : ℝ) * inner ℝ
      (initializationGaussianChordReferenceKernelOperator t t
        (initializationGaussianChordReferenceKernelWeightedFiveTestL2 t v i))
      (initializationGaussianChordReferenceKernelWeightedFiveTestL2 t v j) =
      (1 / 3 : ℝ) *
        initializationGaussianChordReferenceTripleKernelFiveTestMatrix t v i j := by
  congr 1
  rw [finiteTripleMatrix_eq_nested]
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards
    [initializationGaussianChordReferenceKernelOperator_coeFn_ae t t
      (initializationGaussianChordReferenceKernelWeightedFiveTestL2 t v i),
     initializationGaussianChordReferenceKernelWeightedFiveTestL2_coeFn_ae t v j]
      with y hop hj
  rw [hop, hj, Real.inner_apply]
  unfold initializationGaussianChordReferenceKernelAction
  congr 1
  apply integral_congr_ae
  filter_upwards [initializationGaussianChordReferenceKernelWeightedFiveTestL2_coeFn_ae t v i]
    with x hi
  rw [hi]

end

end MMNNTrain
