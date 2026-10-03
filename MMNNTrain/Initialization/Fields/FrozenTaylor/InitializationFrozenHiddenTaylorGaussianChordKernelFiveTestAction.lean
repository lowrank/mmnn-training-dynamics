import MMNNTrain.Initialization.Fields.FrozenTaylor.InitializationFrozenHiddenTaylorCosinePopulationImageGaussianChord
import MMNNTrain.Initialization.Fields.Score.InitializationGaussianChordReferenceKernelFiveTestAction
import MMNNTrain.Initialization.Fields.FrozenTaylor.InitializationFrozenHiddenTaylorFiberGaussianChordReferenceTail
import MMNNTrain.Model.Operators.IntegralRowSourceFiveTestL2Kernel

/-!
# Frozen Gaussian-chord kernel images of the five source tests

This module realizes the frozen kernel action pointwise and in source `L²`,
and transfers a uniform source-square kernel comparison to a strong `L²`
comparison with the deterministic reference action.
-/

namespace MMNNTrain

open MeasureTheory Set

noncomputable section

private instance : IsFiniteMeasure normalizedIntervalMeasure := ⟨by
  rw [normalizedIntervalMeasure_univ]
  norm_num⟩

private theorem measureUnivNNReal_normalizedIntervalMeasure_action :
    measureUnivNNReal normalizedIntervalMeasure = 1 := by
  change (normalizedIntervalMeasure Set.univ).toNNReal = 1
  rw [normalizedIntervalMeasure_univ]
  norm_num

/-- Pointwise action of the frozen Gaussian-chord kernel on one fixed
trigonometric test. -/
def outerFeatureMatrixFiberFrozenHiddenTaylorGaussianChordKernelFiveTestAction
    {n r : ℕ} (M : ℕ)
    (e : (Finset.univ \ initializationOuterFeatureCoordinates n r :
      Finset (InitializationCoordinate n r)) → ℝ)
    (i : Fin 5) (x : ℝ) : ℝ :=
  ∫ y, outerFeatureMatrixFiberFrozenHiddenTaylorGaussianChordKernel M e x y *
    trigonometricFiveTest i y ∂normalizedIntervalMeasure

theorem measurable_outerFeatureMatrixFiberFrozenHiddenTaylorGaussianChordKernelFiveTestAction
    {n r : ℕ} (M : ℕ)
    (e : (Finset.univ \ initializationOuterFeatureCoordinates n r :
      Finset (InitializationCoordinate n r)) → ℝ)
    (i : Fin 5) :
    Measurable
      (outerFeatureMatrixFiberFrozenHiddenTaylorGaussianChordKernelFiveTestAction M e i) := by
  let F : ℝ × ℝ → ℝ := fun p ↦
    outerFeatureMatrixFiberFrozenHiddenTaylorGaussianChordKernel M e p.1 p.2 *
      trigonometricFiveTest i p.2
  have hF : Measurable F :=
    (measurable_outerFeatureMatrixFiberFrozenHiddenTaylorGaussianChordKernel_source M e).mul
      ((continuous_trigonometricFiveTest i).measurable.comp measurable_snd)
  unfold outerFeatureMatrixFiberFrozenHiddenTaylorGaussianChordKernelFiveTestAction
  simpa only [F] using hF.stronglyMeasurable.integral_prod_right'.measurable

theorem abs_outerFeatureMatrixFiberFrozenHiddenTaylorGaussianChordKernelFiveTestAction_le_one
    {n r : ℕ} (M : ℕ)
    (e : (Finset.univ \ initializationOuterFeatureCoordinates n r :
      Finset (InitializationCoordinate n r)) → ℝ)
    (i : Fin 5) (x : ℝ) :
    |outerFeatureMatrixFiberFrozenHiddenTaylorGaussianChordKernelFiveTestAction M e i x| ≤ 1 := by
  unfold outerFeatureMatrixFiberFrozenHiddenTaylorGaussianChordKernelFiveTestAction
  calc
    |∫ y, outerFeatureMatrixFiberFrozenHiddenTaylorGaussianChordKernel M e x y *
        trigonometricFiveTest i y ∂normalizedIntervalMeasure| ≤
        ∫ y, |outerFeatureMatrixFiberFrozenHiddenTaylorGaussianChordKernel M e x y *
          trigonometricFiveTest i y| ∂normalizedIntervalMeasure :=
      abs_integral_le_integral_abs
    _ ≤ ∫ _y, (1 : ℝ) ∂normalizedIntervalMeasure := by
      apply integral_mono_ae
      · exact Integrable.of_bound
          ((((measurable_outerFeatureMatrixFiberFrozenHiddenTaylorGaussianChordKernel_source
              M e).comp (measurable_const.prodMk measurable_id)).mul
            (continuous_trigonometricFiveTest i).measurable).norm.aestronglyMeasurable) 1
          (Filter.Eventually.of_forall fun y ↦ by
            rw [Real.norm_eq_abs, abs_abs, abs_mul, abs_of_nonneg
              (outerFeatureMatrixFiberFrozenHiddenTaylorGaussianChordKernel_nonneg M e x y)]
            calc
              outerFeatureMatrixFiberFrozenHiddenTaylorGaussianChordKernel M e x y *
                  |trigonometricFiveTest i y| ≤ (1 / 2 : ℝ) * 2 := by
                gcongr
                · exact outerFeatureMatrixFiberFrozenHiddenTaylorGaussianChordKernel_le_half
                    M e x y
                · exact abs_trigonometricFiveTest_le_two i y
              _ = 1 := by norm_num)
      · exact integrable_const _
      · exact Filter.Eventually.of_forall fun y ↦ by
          dsimp only
          rw [abs_mul, abs_of_nonneg
            (outerFeatureMatrixFiberFrozenHiddenTaylorGaussianChordKernel_nonneg M e x y)]
          calc
            outerFeatureMatrixFiberFrozenHiddenTaylorGaussianChordKernel M e x y *
                |trigonometricFiveTest i y| ≤ (1 / 2 : ℝ) * 2 := by
              gcongr
              · exact outerFeatureMatrixFiberFrozenHiddenTaylorGaussianChordKernel_le_half M e x y
              · exact abs_trigonometricFiveTest_le_two i y
            _ = 1 := by norm_num
    _ = 1 := by simp

theorem outerFeatureMatrixFiberFrozenHiddenTaylorGaussianChordKernelFiveTestAction_memLpTwo
    {n r : ℕ} (M : ℕ)
    (e : (Finset.univ \ initializationOuterFeatureCoordinates n r :
      Finset (InitializationCoordinate n r)) → ℝ)
    (i : Fin 5) :
    MemLp (outerFeatureMatrixFiberFrozenHiddenTaylorGaussianChordKernelFiveTestAction M e i) 2
      normalizedIntervalMeasure := by
  rw [memLp_two_iff_integrable_sq
    (measurable_outerFeatureMatrixFiberFrozenHiddenTaylorGaussianChordKernelFiveTestAction M e i
      |>.aestronglyMeasurable)]
  exact Integrable.of_bound
    ((measurable_outerFeatureMatrixFiberFrozenHiddenTaylorGaussianChordKernelFiveTestAction M e i
      |>.pow_const 2).aestronglyMeasurable) 1
    (Filter.Eventually.of_forall fun x ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      have habs :=
        abs_outerFeatureMatrixFiberFrozenHiddenTaylorGaussianChordKernelFiveTestAction_le_one
          M e i x
      have habsnonneg : 0 ≤
          |outerFeatureMatrixFiberFrozenHiddenTaylorGaussianChordKernelFiveTestAction M e i x| :=
        abs_nonneg _
      rw [← sq_abs]
      nlinarith [sq_nonneg
        (1 - |outerFeatureMatrixFiberFrozenHiddenTaylorGaussianChordKernelFiveTestAction
          M e i x|)] )

/-- Source `L²` realization of the frozen kernel action. -/
def outerFeatureMatrixFiberFrozenHiddenTaylorGaussianChordKernelFiveTestActionL2
    {n r : ℕ} (M : ℕ)
    (e : (Finset.univ \ initializationOuterFeatureCoordinates n r :
      Finset (InitializationCoordinate n r)) → ℝ)
    (i : Fin 5) : Lp ℝ 2 normalizedIntervalMeasure :=
  (outerFeatureMatrixFiberFrozenHiddenTaylorGaussianChordKernelFiveTestAction_memLpTwo M e i).toLp
    (outerFeatureMatrixFiberFrozenHiddenTaylorGaussianChordKernelFiveTestAction M e i)

theorem outerFeatureMatrixFiberFrozenHiddenTaylorGaussianChordKernelFiveTestActionL2_coeFn_ae
    {n r : ℕ} (M : ℕ)
    (e : (Finset.univ \ initializationOuterFeatureCoordinates n r :
      Finset (InitializationCoordinate n r)) → ℝ)
    (i : Fin 5) :
    outerFeatureMatrixFiberFrozenHiddenTaylorGaussianChordKernelFiveTestActionL2 M e i =ᵐ[
      normalizedIntervalMeasure]
        outerFeatureMatrixFiberFrozenHiddenTaylorGaussianChordKernelFiveTestAction M e i :=
  (outerFeatureMatrixFiberFrozenHiddenTaylorGaussianChordKernelFiveTestAction_memLpTwo M e i).coeFn_toLp

/-- Pairing an arbitrary `L²` test against a row-local cosine feature is the
integral against its explicit affine-phase representative. -/
private theorem inner_frozenHiddenTaylorCosineFeatureL2_eq_phase_integral
    {n r M : ℕ}
    (e : (Finset.univ \ initializationOuterFeatureCoordinates n r :
      Finset (InitializationCoordinate n r)) → ℝ)
    (k : Fin n) (p : ℝ × (Fin r → ℝ))
    (g : Lp ℝ 2 normalizedIntervalMeasure) :
    inner ℝ (outerFeatureMatrixFiberFrozenHiddenTaylorCosineFeatureL2 M e k p) g =
      ∫ x, Real.cos
        (outerFeatureMatrixFiberFrozenHiddenTaylorPhase M e k p ((x + 1) / 2)) * g x
        ∂normalizedIntervalMeasure := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards
    [outerFeatureMatrixFiberFrozenHiddenTaylorCosineFeatureL2_coeFn_ae_eq_phase e k p]
      with x hx
  rw [hx]
  rw [Real.inner_apply]

/-- Symmetry of the frozen squared-chord kernel. -/
private theorem outerFeatureMatrixFiberFrozenHiddenTaylorGaussianChordKernel_symm
    {n r : ℕ} (M : ℕ)
    (e : (Finset.univ \ initializationOuterFeatureCoordinates n r :
      Finset (InitializationCoordinate n r)) → ℝ)
    (x y : ℝ) :
    outerFeatureMatrixFiberFrozenHiddenTaylorGaussianChordKernel M e x y =
      outerFeatureMatrixFiberFrozenHiddenTaylorGaussianChordKernel M e y x := by
  unfold outerFeatureMatrixFiberFrozenHiddenTaylorGaussianChordKernel
  have hsum : (∑ i,
      (outerFeatureMatrixFiberFrozenHiddenTaylorPolynomial M e i ((x + 1) / 2) -
        outerFeatureMatrixFiberFrozenHiddenTaylorPolynomial M e i ((y + 1) / 2)) ^ 2 / 2) =
      ∑ i,
      (outerFeatureMatrixFiberFrozenHiddenTaylorPolynomial M e i ((y + 1) / 2) -
        outerFeatureMatrixFiberFrozenHiddenTaylorPolynomial M e i ((x + 1) / 2)) ^ 2 / 2 := by
    apply Finset.sum_congr rfl
    intro j _
    ring
  rw [hsum]

/-- The explicit frozen-kernel `L²` action is exactly the one-row population
cosine covariance operator applied to the same five-test. -/
theorem outerFeatureMatrixFiberFrozenHiddenTaylorGaussianChordKernelFiveTestActionL2_eq_covarianceOperator
    {n r : ℕ} (M : ℕ)
    (e : (Finset.univ \ initializationOuterFeatureCoordinates n r :
      Finset (InitializationCoordinate n r)) → ℝ)
    (k : Fin n) (i : Fin 5) :
    outerFeatureMatrixFiberFrozenHiddenTaylorGaussianChordKernelFiveTestActionL2 M e i =
      outerFeatureMatrixFiberFrozenHiddenTaylorGaussianChordCovarianceOperator M e k
        (trigonometricFiveTestL2 i) := by
  apply ext_inner_right ℝ
  intro g
  rw [inner_outerFeatureMatrixFiberFrozenHiddenTaylorGaussianChordCovarianceOperator]
  rw [L2.inner_def]
  have haction :=
    outerFeatureMatrixFiberFrozenHiddenTaylorGaussianChordKernelFiveTestActionL2_coeFn_ae M e i
  rw [integral_congr_ae (by
    filter_upwards [haction] with x hx
    rw [hx, Real.inner_apply])]
  rw [show (∫ p,
      inner ℝ (outerFeatureMatrixFiberFrozenHiddenTaylorCosineFeatureL2 M e k p)
          (trigonometricFiveTestL2 i) *
        inner ℝ (outerFeatureMatrixFiberFrozenHiddenTaylorCosineFeatureL2 M e k p) g
      ∂outerFeatureMatrixFrozenHiddenTaylorCosineRowMeasure n r k) =
      ∫ p,
        (∫ y, Real.cos
            (outerFeatureMatrixFiberFrozenHiddenTaylorPhase M e k p ((y + 1) / 2)) *
              trigonometricFiveTest i y ∂normalizedIntervalMeasure) *
        (∫ x, Real.cos
            (outerFeatureMatrixFiberFrozenHiddenTaylorPhase M e k p ((x + 1) / 2)) * g x
          ∂normalizedIntervalMeasure)
      ∂outerFeatureMatrixFrozenHiddenTaylorCosineRowMeasure n r k by
    apply integral_congr_ae
    filter_upwards with p
    rw [real_inner_comm,
      inner_trigonometricFiveTestL2_frozenHiddenTaylorCosineFeature_eq_coefficient]
    unfold outerFeatureMatrixFiberFrozenHiddenTaylorCosineFiveTestCoefficient
    rw [inner_frozenHiddenTaylorCosineFeatureL2_eq_phase_integral]]
  have hFubini := integral_rowSourceFiveTestCoefficient_mul_l2Coefficient_eq_kernel
    (outerFeatureMatrixFrozenHiddenTaylorCosineRowMeasure n r k)
    (fun p x ↦ Real.cos
      (outerFeatureMatrixFiberFrozenHiddenTaylorPhase M e k p ((x + 1) / 2)))
    (outerFeatureMatrixFiberFrozenHiddenTaylorGaussianChordKernel M e)
    (by
      have hpoly (j : Fin r) : Continuous (fun q : (ℝ × (Fin r → ℝ)) × ℝ ↦
          outerFeatureMatrixFiberFrozenHiddenTaylorPolynomial M e j ((q.2 + 1) / 2)) := by
        unfold outerFeatureMatrixFiberFrozenHiddenTaylorPolynomial
        apply (continuous_outerWeightMatrixEnvironmentHiddenTaylorPolynomial n r M
          (outerWeightMatrixEnvironmentTuple n r
            (nonAmplitudeEnvironmentLift n r
              (nonAmplitudeEnvironmentTuple n r
                (outerFeatureMatrixReassembly n r e
                  (outerFeatureMatrixConstantRows (0, fun _ ↦ 0)))))) j).comp
        fun_prop
      have hphase : Continuous (fun q : (ℝ × (Fin r → ℝ)) × ℝ ↦
          outerFeatureMatrixFiberFrozenHiddenTaylorPhase M e k q.1 ((q.2 + 1) / 2)) := by
        unfold outerFeatureMatrixFiberFrozenHiddenTaylorPhase
        apply Continuous.add
        · exact continuous_fst.comp continuous_fst
        · apply continuous_finsetSum
          intro j _
          exact ((continuous_apply j).comp (continuous_snd.comp continuous_fst)).mul (hpoly j)
      exact (Real.continuous_cos.comp hphase).measurable)
    (fun p x ↦ Real.abs_cos_le_one _)
    (fun x y ↦ by
      unfold outerFeatureMatrixFrozenHiddenTaylorCosineRowMeasure
      simpa only using
        integral_outerFeatureRowPair_frozenHiddenTaylorCosine_covariance_eq_gaussianChord
          M e k x y)
    i g
  rw [hFubini]
  have hgint : Integrable (fun x ↦ g x) normalizedIntervalMeasure :=
    (Lp.memLp g).integrable (by norm_num)
  have hweighted : Integrable (fun p : ℝ × ℝ ↦
      outerFeatureMatrixFiberFrozenHiddenTaylorGaussianChordKernel M e p.1 p.2 *
        trigonometricFiveTest i p.2 * g p.1)
      (normalizedIntervalMeasure.prod normalizedIntervalMeasure) := by
    have hmeas : Measurable (fun p : ℝ × ℝ ↦
        outerFeatureMatrixFiberFrozenHiddenTaylorGaussianChordKernel M e p.1 p.2 *
          trigonometricFiveTest i p.2 * g p.1) :=
      ((measurable_outerFeatureMatrixFiberFrozenHiddenTaylorGaussianChordKernel_source M e).mul
        ((continuous_trigonometricFiveTest i).measurable.comp measurable_snd)).mul
          ((Lp.stronglyMeasurable g).measurable.comp measurable_fst)
    apply Integrable.mono'
      ((hgint.norm.comp_fst normalizedIntervalMeasure).const_mul 1)
      hmeas.aestronglyMeasurable
    filter_upwards with p
    rw [Real.norm_eq_abs, abs_mul, abs_mul]
    calc
      |outerFeatureMatrixFiberFrozenHiddenTaylorGaussianChordKernel M e p.1 p.2| *
          |trigonometricFiveTest i p.2| * |g p.1| ≤ (1 / 2 : ℝ) * 2 * |g p.1| := by
        gcongr
        · rw [abs_of_nonneg
            (outerFeatureMatrixFiberFrozenHiddenTaylorGaussianChordKernel_nonneg M e p.1 p.2)]
          exact outerFeatureMatrixFiberFrozenHiddenTaylorGaussianChordKernel_le_half M e p.1 p.2
        · exact abs_trigonometricFiveTest_le_two i p.2
      _ = 1 * |g p.1| := by ring
  unfold outerFeatureMatrixFiberFrozenHiddenTaylorGaussianChordKernelFiveTestAction
  calc
    (∫ x, (∫ y, outerFeatureMatrixFiberFrozenHiddenTaylorGaussianChordKernel M e x y *
          trigonometricFiveTest i y ∂normalizedIntervalMeasure) * g x
        ∂normalizedIntervalMeasure) =
        ∫ x, ∫ y, outerFeatureMatrixFiberFrozenHiddenTaylorGaussianChordKernel M e x y *
          trigonometricFiveTest i y * g x
          ∂normalizedIntervalMeasure ∂normalizedIntervalMeasure := by
      apply integral_congr_ae
      filter_upwards with x
      rw [← integral_mul_const]
    _ = ∫ y, ∫ x, outerFeatureMatrixFiberFrozenHiddenTaylorGaussianChordKernel M e x y *
          trigonometricFiveTest i y * g x
          ∂normalizedIntervalMeasure ∂normalizedIntervalMeasure :=
      integral_integral_swap hweighted
    _ = ∫ y, ∫ x, outerFeatureMatrixFiberFrozenHiddenTaylorGaussianChordKernel M e y x *
          trigonometricFiveTest i y * g x
          ∂normalizedIntervalMeasure ∂normalizedIntervalMeasure := by
      apply integral_congr_ae
      filter_upwards with y
      apply integral_congr_ae
      filter_upwards with x
      rw [outerFeatureMatrixFiberFrozenHiddenTaylorGaussianChordKernel_symm]

/-- A uniform frozen/reference kernel comparison transfers directly to the
strong `L²` distance between their five-test images. -/
theorem norm_outerFeatureMatrixFiberFrozenHiddenTaylorGaussianChordKernelFiveTestActionL2_sub_reference_le_of_uniform
    {n r : ℕ} (M : ℕ)
    (e : (Finset.univ \ initializationOuterFeatureCoordinates n r :
      Finset (InitializationCoordinate n r)) → ℝ)
    (i : Fin 5) {epsilon : ℝ} (hepsilon : 0 ≤ epsilon)
    (happrox : ∀ x ∈ Set.Icc (-1 : ℝ) 1, ∀ y ∈ Set.Icc (-1 : ℝ) 1,
      |outerFeatureMatrixFiberFrozenHiddenTaylorGaussianChordKernel M e x y -
        initializationOuterFeatureMatrixFiberGaussianChordReferenceKernel n r x y| ≤ epsilon) :
    ‖outerFeatureMatrixFiberFrozenHiddenTaylorGaussianChordKernelFiveTestActionL2 M e i -
        initializationGaussianChordReferenceKernelFiveTestActionL2 n r i‖ ≤ 2 * epsilon := by
  refine (Lp.norm_le_of_ae_bound
    (f := outerFeatureMatrixFiberFrozenHiddenTaylorGaussianChordKernelFiveTestActionL2 M e i -
      initializationGaussianChordReferenceKernelFiveTestActionL2 n r i)
    (C := 2 * epsilon)
    (mul_nonneg (by norm_num) hepsilon) ?_).trans_eq ?_
  have hIcc : ∀ᵐ x ∂normalizedIntervalMeasure, x ∈ Set.Icc (-1 : ℝ) 1 := by
    rw [normalizedIntervalMeasure]
    exact Measure.ae_smul_measure (ae_restrict_mem measurableSet_Icc) (1 / 2 : ENNReal)
  · filter_upwards
    [Lp.coeFn_sub
      (outerFeatureMatrixFiberFrozenHiddenTaylorGaussianChordKernelFiveTestActionL2 M e i)
      (initializationGaussianChordReferenceKernelFiveTestActionL2 n r i),
    outerFeatureMatrixFiberFrozenHiddenTaylorGaussianChordKernelFiveTestActionL2_coeFn_ae
      M e i,
    initializationGaussianChordReferenceKernelFiveTestActionL2_coeFn_ae n r i,
    hIcc] with x hsub hxfrozen hxreference hxIcc
    rw [hsub, Pi.sub_apply, hxfrozen, hxreference, Real.norm_eq_abs]
    unfold outerFeatureMatrixFiberFrozenHiddenTaylorGaussianChordKernelFiveTestAction
      initializationGaussianChordReferenceKernelFiveTestAction
    have hfrozenInt : Integrable (fun y ↦
        outerFeatureMatrixFiberFrozenHiddenTaylorGaussianChordKernel M e x y *
          trigonometricFiveTest i y) normalizedIntervalMeasure := by
      apply Integrable.of_bound
        (((measurable_outerFeatureMatrixFiberFrozenHiddenTaylorGaussianChordKernel_source M e).comp
          (measurable_const.prodMk measurable_id)).mul
            (continuous_trigonometricFiveTest i).measurable |>.aestronglyMeasurable) 1
      filter_upwards with y
      change |outerFeatureMatrixFiberFrozenHiddenTaylorGaussianChordKernel M e x y *
        trigonometricFiveTest i y| ≤ 1
      rw [abs_mul, abs_of_nonneg
        (outerFeatureMatrixFiberFrozenHiddenTaylorGaussianChordKernel_nonneg M e x y)]
      calc
        outerFeatureMatrixFiberFrozenHiddenTaylorGaussianChordKernel M e x y *
            |trigonometricFiveTest i y| ≤ (1 / 2 : ℝ) * 2 := by
          gcongr
          · exact outerFeatureMatrixFiberFrozenHiddenTaylorGaussianChordKernel_le_half M e x y
          · exact abs_trigonometricFiveTest_le_two i y
        _ = 1 := by norm_num
    have hreferenceInt : Integrable (fun y ↦
        initializationOuterFeatureMatrixFiberGaussianChordReferenceKernel n r x y *
          trigonometricFiveTest i y) normalizedIntervalMeasure := by
      apply Integrable.of_bound
        (((measurable_initializationOuterFeatureMatrixFiberGaussianChordReferenceKernel n r).comp
          (measurable_const.prodMk measurable_id)).mul
            (continuous_trigonometricFiveTest i).measurable |>.aestronglyMeasurable) 1
      filter_upwards with y
      change |initializationOuterFeatureMatrixFiberGaussianChordReferenceKernel n r x y *
        trigonometricFiveTest i y| ≤ 1
      rw [abs_mul, abs_of_nonneg
        (initializationOuterFeatureMatrixFiberGaussianChordReferenceKernel_nonneg n r x y)]
      calc
        initializationOuterFeatureMatrixFiberGaussianChordReferenceKernel n r x y *
            |trigonometricFiveTest i y| ≤ (1 / 2 : ℝ) * 2 := by
          gcongr
          · exact initializationOuterFeatureMatrixFiberGaussianChordReferenceKernel_le_half n r x y
          · exact abs_trigonometricFiveTest_le_two i y
        _ = 1 := by norm_num
    rw [← integral_sub hfrozenInt hreferenceInt]
    apply abs_integral_normalizedIntervalMeasure_le_of_ae_abs_le
    filter_upwards [hIcc] with y hyIcc
    rw [show
      outerFeatureMatrixFiberFrozenHiddenTaylorGaussianChordKernel M e x y *
            trigonometricFiveTest i y -
          initializationOuterFeatureMatrixFiberGaussianChordReferenceKernel n r x y *
            trigonometricFiveTest i y =
        (outerFeatureMatrixFiberFrozenHiddenTaylorGaussianChordKernel M e x y -
          initializationOuterFeatureMatrixFiberGaussianChordReferenceKernel n r x y) *
            trigonometricFiveTest i y by ring,
      abs_mul]
    calc
      |outerFeatureMatrixFiberFrozenHiddenTaylorGaussianChordKernel M e x y -
          initializationOuterFeatureMatrixFiberGaussianChordReferenceKernel n r x y| *
          |trigonometricFiveTest i y| ≤ epsilon * 2 := by
        gcongr
        · exact happrox x hxIcc y hyIcc
        · exact abs_trigonometricFiveTest_le_two i y
      _ = 2 * epsilon := by ring
  · simp [measureUnivNNReal_normalizedIntervalMeasure_action]

end

end MMNNTrain
