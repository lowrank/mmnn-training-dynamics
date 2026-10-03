import MMNNTrain.Initialization.Fields.FrozenTaylor.InitializationFrozenHiddenTaylorCosineL2Continuity
import MMNNTrain.Initialization.Fields.FrozenTaylor.InitializationFrozenHiddenTaylorKernelAdaptedPointChartMargin
import MMNNTrain.Initialization.Fields.FrozenTaylor.InitializationFrozenHiddenTaylorPhaseContinuity
import MMNNTrain.Initialization.Fields.FrozenTaylor.InitializationFrozenHiddenTaylorSineL2Continuity
import MMNNTrain.Model.Analysis.ParametricL2Icc

/-!
# Measurability of the literal point-kernel adapted Gram determinant

The point section depends on the non-amplitude environment.  Its joint
continuity on the compact source interval gives continuity of the corresponding
frozen sine sections in normalized `L²`; finite matrix operations then make
the point-adapted Gram determinant measurable.
-/

namespace MMNNTrain

open MeasureTheory Set

noncomputable section

private theorem continuous_uncurry_uniformFixedBlock_pointKernel
    {n r : ℕ} (x : ℝ) :
    Continuous (fun ut : UniformFixedBlock n × Set.Icc (-1 : ℝ) 1 ↦
      innerKernel (fixedParametersOfUniformFixedBlock (r := r) ut.1) x ut.2) := by
  have hfrequency (j : Fin n) :
      Continuous (fun ut : UniformFixedBlock n × Set.Icc (-1 : ℝ) 1 ↦ ut.1.1 j) :=
    (continuous_apply j).comp continuous_fst.fst
  have hphase (j : Fin n) :
      Continuous (fun ut : UniformFixedBlock n × Set.Icc (-1 : ℝ) 1 ↦ ut.1.2.1 j) :=
    (continuous_apply j).comp continuous_fst.snd.fst
  have hfeature (j : Fin n) :
      Continuous (fun ut : UniformFixedBlock n × Set.Icc (-1 : ℝ) 1 ↦
        innerFeature (fixedParametersOfUniformFixedBlock (r := r) ut.1) j x) := by
    change Continuous (fun ut : UniformFixedBlock n × Set.Icc (-1 : ℝ) 1 ↦
      Real.sin (ut.1.1 j * x + ut.1.2.1 j))
    exact Real.continuous_sin.comp
      ((hfrequency j).mul continuous_const |>.add (hphase j))
  have hfeatureVar (j : Fin n) :
      Continuous (fun ut : UniformFixedBlock n × Set.Icc (-1 : ℝ) 1 ↦
        innerFeature (fixedParametersOfUniformFixedBlock (r := r) ut.1) j ut.2) := by
    change Continuous (fun ut : UniformFixedBlock n × Set.Icc (-1 : ℝ) 1 ↦
      Real.sin (ut.1.1 j * (ut.2 : ℝ) + ut.1.2.1 j))
    exact Real.continuous_sin.comp
      ((hfrequency j).mul (continuous_subtype_val.comp continuous_snd) |>.add
        (hphase j))
  unfold innerKernel innerKernelNumerator
  apply continuous_const.mul
  apply continuous_const.add
  apply continuous_finsetSum
  intro j _
  exact (hfeature j).mul (hfeatureVar j)

private theorem continuous_uncurry_nonAmplitudeEnvironmentPointKernel
    {n r : ℕ} (x : ℝ) :
    Continuous (fun et : NonAmplitudeEnvironment n r × Set.Icc (-1 : ℝ) 1 ↦
      innerKernel (nonAmplitudeEnvironmentZeroAmplitudeFixed et.1) x et.2) := by
  let g : NonAmplitudeEnvironment n r × Set.Icc (-1 : ℝ) 1 →
      UniformFixedBlock n × Set.Icc (-1 : ℝ) 1 := fun et ↦
    (uniformFixedBlockFromOuterWeightMatrixEnvironment n r
      (outerWeightMatrixEnvironmentTuple n r (nonAmplitudeEnvironmentLift n r et.1)), et.2)
  have hfixed : Continuous (fun et : NonAmplitudeEnvironment n r × Set.Icc (-1 : ℝ) 1 ↦
      uniformFixedBlockFromOuterWeightMatrixEnvironment n r
        (outerWeightMatrixEnvironmentTuple n r (nonAmplitudeEnvironmentLift n r et.1))) :=
    (continuous_uniformFixedBlockFromOuterWeightMatrixEnvironment n r).comp
      (((continuous_outerWeightMatrixEnvironmentTuple n r).comp
        (continuous_nonAmplitudeEnvironmentLift n r)).comp continuous_fst)
  have hg : Continuous g := hfixed.prodMk continuous_snd
  have hEq : (fun et : NonAmplitudeEnvironment n r × Set.Icc (-1 : ℝ) 1 ↦
      innerKernel (nonAmplitudeEnvironmentZeroAmplitudeFixed et.1) x et.2) =
      (fun ut : UniformFixedBlock n × Set.Icc (-1 : ℝ) 1 ↦
        innerKernel (fixedParametersOfUniformFixedBlock (r := r) ut.1) x ut.2) ∘ g := by
    funext et
    by_cases hn : n = 0
    · simp [g, innerKernel, hn]
    · simp [g, innerKernel, innerKernelNumerator, innerFeature,
        outerWeightMatrixEnvironmentTuple, initializationOutputAmplitudeCoordinates,
        nonAmplitudeEnvironmentZeroAmplitudeFixed,
        nonAmplitudeEnvironmentAmplitudeLift, nonAmplitudeEnvironmentLift,
        decodeInitialization, uniformFixedBlockFromOuterWeightMatrixEnvironment,
        fixedParametersOfUniformFixedBlock]
  rw [hEq]
  exact (continuous_uncurry_uniformFixedBlock_pointKernel (n := n) (r := r) x).comp hg

private theorem continuous_uncurry_frozenHiddenTaylorConditionalPointKernelSineSection
    {n r M : ℕ} (x : ℝ) (k : Fin n) :
    Continuous (fun et : NonAmplitudeEnvironment n r × Set.Icc (-1 : ℝ) 1 ↦
      frozenHiddenTaylorConditionalSineSection n r M et.1
        (uniformSineFeatureCompactDensityExtension
          (nonAmplitudeEnvironmentPointKernelCompactSection n r x et.1)) k et.2) := by
  unfold frozenHiddenTaylorConditionalSineSection
  let data := fun e : NonAmplitudeEnvironment n r ↦
    (outerWeightMatrixEnvironmentTuple n r (nonAmplitudeEnvironmentLift n r e),
      initializationOuterWeightMatrix n r (nonAmplitudeEnvironmentLift n r e))
  have hdata : Continuous data := continuous_nonAmplitudeEnvironmentOuterWeightData n r
  have hsine : Continuous
      (fun et : NonAmplitudeEnvironment n r × Set.Icc (-1 : ℝ) 1 ↦
        outerWeightMatrixEnvironmentFrozenHiddenTaylorSineFeature n r M
          (data et.1).1 (data et.1).2 k et.2) := by
    change Continuous ((fun eat :
      (OuterWeightMatrixEnvironment n r × (Fin n → Fin r → ℝ)) × ℝ ↦
      outerWeightMatrixEnvironmentFrozenHiddenTaylorSineFeature n r M
        eat.1.1 eat.1.2 k eat.2) ∘
      fun et : NonAmplitudeEnvironment n r × Set.Icc (-1 : ℝ) 1 ↦
        (data et.1, (et.2 : ℝ)))
    exact (continuous_uncurry_outerWeightMatrixEnvironmentFrozenHiddenTaylorSineFeature
      n r M k).comp
      ((hdata.comp continuous_fst).prodMk
        (continuous_subtype_val.comp continuous_snd))
  have hpoint : Continuous
      (fun et : NonAmplitudeEnvironment n r × Set.Icc (-1 : ℝ) 1 ↦
        uniformSineFeatureCompactDensityExtension
          (nonAmplitudeEnvironmentPointKernelCompactSection n r x et.1) et.2) := by
    have hEq : (fun et : NonAmplitudeEnvironment n r × Set.Icc (-1 : ℝ) 1 ↦
        uniformSineFeatureCompactDensityExtension
          (nonAmplitudeEnvironmentPointKernelCompactSection n r x et.1) et.2) =
        (fun et ↦ nonAmplitudeEnvironmentPointKernelCompactSection n r x et.1 et.2) := by
      funext et
      exact uniformSineFeatureCompactDensityExtension_of_mem
        (nonAmplitudeEnvironmentPointKernelCompactSection n r x et.1)
        (et.2 : ℝ) et.2.property
    rw [hEq]
    exact continuous_uncurry_nonAmplitudeEnvironmentPointKernel (n := n) (r := r) x
  exact hsine.mul hpoint

private theorem frozenHiddenTaylorConditionalPointKernelSineSectionL2_eq_parametricL2Icc
    {n r M : ℕ} (x : ℝ) (e : NonAmplitudeEnvironment n r) (k : Fin n) :
    frozenHiddenTaylorConditionalSineSectionL2 n r M e
      (uniformSineFeatureCompactDensityExtension
        (nonAmplitudeEnvironmentPointKernelCompactSection n r x e))
      (continuous_uniformSineFeatureCompactDensityExtension
        (nonAmplitudeEnvironmentPointKernelCompactSection n r x e)) k =
    parametricL2Icc
      (fun et : NonAmplitudeEnvironment n r × Set.Icc (-1 : ℝ) 1 ↦
        frozenHiddenTaylorConditionalSineSection n r M et.1
          (uniformSineFeatureCompactDensityExtension
            (nonAmplitudeEnvironmentPointKernelCompactSection n r x et.1)) k et.2)
      (continuous_uncurry_frozenHiddenTaylorConditionalPointKernelSineSection x k) e := by
  rw [Lp.ext_iff]
  filter_upwards [
    frozenHiddenTaylorConditionalSineSectionL2_coeFn_ae n r M e
      (uniformSineFeatureCompactDensityExtension
        (nonAmplitudeEnvironmentPointKernelCompactSection n r x e))
      (continuous_uniformSineFeatureCompactDensityExtension
        (nonAmplitudeEnvironmentPointKernelCompactSection n r x e)) k,
    parametricL2Icc_coeFn_ae_eq_of_eq_on_sourceIcc
      (fun et : NonAmplitudeEnvironment n r × Set.Icc (-1 : ℝ) 1 ↦
        frozenHiddenTaylorConditionalSineSection n r M et.1
          (uniformSineFeatureCompactDensityExtension
            (nonAmplitudeEnvironmentPointKernelCompactSection n r x et.1)) k et.2)
      (continuous_uncurry_frozenHiddenTaylorConditionalPointKernelSineSection x k)
      (fun e t ↦ frozenHiddenTaylorConditionalSineSection n r M e
        (uniformSineFeatureCompactDensityExtension
          (nonAmplitudeEnvironmentPointKernelCompactSection n r x e)) k t)
      (by intro p t ht; rfl) e] with t hsection hlift
  rw [hsection, hlift]

/-- The point-kernel frozen sine section varies continuously in its complete
non-amplitude environment as a normalized-source `L²` vector. -/
theorem continuous_frozenHiddenTaylorConditionalPointKernelSineSectionL2
    {n r M : ℕ} (x : ℝ) (k : Fin n) :
    Continuous (fun e : NonAmplitudeEnvironment n r ↦
      frozenHiddenTaylorConditionalSineSectionL2 n r M e
        (uniformSineFeatureCompactDensityExtension
          (nonAmplitudeEnvironmentPointKernelCompactSection n r x e))
        (continuous_uniformSineFeatureCompactDensityExtension
          (nonAmplitudeEnvironmentPointKernelCompactSection n r x e)) k) := by
  have hEq : (fun e : NonAmplitudeEnvironment n r ↦
      frozenHiddenTaylorConditionalSineSectionL2 n r M e
        (uniformSineFeatureCompactDensityExtension
          (nonAmplitudeEnvironmentPointKernelCompactSection n r x e))
        (continuous_uniformSineFeatureCompactDensityExtension
          (nonAmplitudeEnvironmentPointKernelCompactSection n r x e)) k) =
      parametricL2Icc
        (fun et : NonAmplitudeEnvironment n r × Set.Icc (-1 : ℝ) 1 ↦
          frozenHiddenTaylorConditionalSineSection n r M et.1
            (uniformSineFeatureCompactDensityExtension
              (nonAmplitudeEnvironmentPointKernelCompactSection n r x et.1)) k et.2)
        (continuous_uncurry_frozenHiddenTaylorConditionalPointKernelSineSection x k) := by
    funext e
    exact frozenHiddenTaylorConditionalPointKernelSineSectionL2_eq_parametricL2Icc x e k
  rw [hEq]
  exact continuous_parametricL2Icc _
    (continuous_uncurry_frozenHiddenTaylorConditionalPointKernelSineSection x k)

/-- Every coefficient of the literal point-kernel adapted analysis matrix is
continuous in the non-amplitude environment. -/
theorem continuous_initializationFrozenHiddenTaylorPointKernelAdaptedAnalysisMatrix_apply
    {n r M : ℕ} (x : ℝ) (i : Fin 5) (k : Fin n) :
    Continuous (fun e : NonAmplitudeEnvironment n r ↦
      frozenHiddenTaylorConditionalCosineKernelAdaptedAnalysisMatrix
        (n := n) (r := r) (M := M) e
        (uniformSineFeatureCompactDensityExtension
          (nonAmplitudeEnvironmentPointKernelCompactSection n r x e))
        (continuous_uniformSineFeatureCompactDensityExtension
          (nonAmplitudeEnvironmentPointKernelCompactSection n r x e))
        trigonometricFiveTests i k) := by
  unfold frozenHiddenTaylorConditionalCosineKernelAdaptedAnalysisMatrix
  apply continuous_const.mul
  simp_rw [inner_frozenHiddenTaylorConditionalCosineCovariance_apply_bilinear]
  apply continuous_const.mul
  apply continuous_finsetSum
  intro l _
  have hcos : Continuous (fun e : NonAmplitudeEnvironment n r ↦
      outerWeightMatrixEnvironmentFrozenHiddenTaylorCosineFeatureL2 n r M
        (outerWeightMatrixEnvironmentTuple n r (nonAmplitudeEnvironmentLift n r e))
        (initializationOuterWeightMatrix n r (nonAmplitudeEnvironmentLift n r e)) l) :=
    continuous_frozenHiddenTaylorConditionalCosineFeatureL2 l
  exact (hcos.inner continuous_const).mul
    (hcos.inner (continuous_frozenHiddenTaylorConditionalPointKernelSineSectionL2 x k))

/-- Every entry of the literal point-kernel adapted Gram is continuous in the
non-amplitude environment. -/
theorem continuous_initializationFrozenHiddenTaylorPointKernelAdaptedAnalysisGram_apply
    {n r M : ℕ} (x : ℝ) (i j : Fin 5) :
    Continuous (fun e : NonAmplitudeEnvironment n r ↦
      initializationFrozenHiddenTaylorPointKernelAdaptedAnalysisGram n r M e x i j) := by
  change Continuous (fun e : NonAmplitudeEnvironment n r ↦
    (frozenHiddenTaylorConditionalCosineKernelAdaptedAnalysisMatrix
        (n := n) (r := r) (M := M) e
        (uniformSineFeatureCompactDensityExtension
          (nonAmplitudeEnvironmentPointKernelCompactSection n r x e))
        (continuous_uniformSineFeatureCompactDensityExtension
          (nonAmplitudeEnvironmentPointKernelCompactSection n r x e))
        trigonometricFiveTests *
      (frozenHiddenTaylorConditionalCosineKernelAdaptedAnalysisMatrix
        (n := n) (r := r) (M := M) e
        (uniformSineFeatureCompactDensityExtension
          (nonAmplitudeEnvironmentPointKernelCompactSection n r x e))
        (continuous_uniformSineFeatureCompactDensityExtension
          (nonAmplitudeEnvironmentPointKernelCompactSection n r x e))
        trigonometricFiveTests).transpose) i j)
  simp only [Matrix.mul_apply, Matrix.transpose_apply]
  exact continuous_finsetSum _ fun k _ ↦
    (continuous_initializationFrozenHiddenTaylorPointKernelAdaptedAnalysisMatrix_apply
      x i k).mul
      (continuous_initializationFrozenHiddenTaylorPointKernelAdaptedAnalysisMatrix_apply
        x j k)

/-- The literal point-kernel adapted Gram determinant is measurable in the
non-amplitude environment. -/
theorem measurable_initializationFrozenHiddenTaylorPointKernelAdaptedAnalysisGram_det
    {n r M : ℕ} (x : ℝ) :
    Measurable (fun e : NonAmplitudeEnvironment n r ↦
      (initializationFrozenHiddenTaylorPointKernelAdaptedAnalysisGram n r M e x).det) := by
  simp_rw [Matrix.det_apply']
  apply Finset.measurable_sum
  intro sigma _
  exact measurable_const.mul <|
    Finset.measurable_prod _ fun i _ ↦
      (continuous_initializationFrozenHiddenTaylorPointKernelAdaptedAnalysisGram_apply
        (n := n) (r := r) (M := M) x (sigma i) i).measurable

/-- The determinant lower-threshold event for the literal point kernel is
measurable. -/
theorem measurableSet_initializationFrozenHiddenTaylorPointKernelAdaptedAnalysisGram_det_ge
    {n r M : ℕ} (x delta : ℝ) :
    MeasurableSet {e : NonAmplitudeEnvironment n r |
      delta ≤ (initializationFrozenHiddenTaylorPointKernelAdaptedAnalysisGram n r M e x).det} :=
  measurableSet_le measurable_const
    (measurable_initializationFrozenHiddenTaylorPointKernelAdaptedAnalysisGram_det x)

end

end MMNNTrain
