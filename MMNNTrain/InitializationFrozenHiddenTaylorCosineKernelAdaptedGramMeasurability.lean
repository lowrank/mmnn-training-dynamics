import MMNNTrain.InitializationFrozenHiddenTaylorConditionalCosineKernelAdaptedGram
import MMNNTrain.InitializationFrozenHiddenTaylorCosineL2Continuity
import MMNNTrain.InitializationFrozenHiddenTaylorSineL2Continuity

/-!
# Measurability of the cosine-kernel-adapted Gram determinant

For a fixed continuous source section, every adapted analysis coefficient is
continuous in the non-amplitude environment.  Finite matrix multiplication
and the Leibniz formula then give measurability of the Gram determinant and
its lower-threshold event.
-/

namespace MMNNTrain

open MeasureTheory Set

noncomputable section

/-- Every coefficient of the cosine-kernel-adapted analysis matrix varies
continuously with the complete non-amplitude environment. -/
theorem continuous_frozenHiddenTaylorConditionalCosineKernelAdaptedAnalysisMatrix_apply
    {n r M : ℕ} (v : ℝ → ℝ) (hv : Continuous v)
    (phi : Fin 5 → Lp ℝ 2 normalizedIntervalMeasure) (i : Fin 5) (k : Fin n) :
    Continuous (fun e : NonAmplitudeEnvironment n r ↦
      frozenHiddenTaylorConditionalCosineKernelAdaptedAnalysisMatrix
        (n := n) (r := r) (M := M) e v hv phi i k) := by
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
    (hcos.inner (continuous_frozenHiddenTaylorConditionalSineSectionL2 v hv k))

/-- Every entry of the cosine-kernel-adapted row Gram is measurable in the
non-amplitude environment. -/
theorem measurable_frozenHiddenTaylorConditionalCosineKernelAdaptedAnalysisGram_apply
    {n r M : ℕ} (v : ℝ → ℝ) (hv : Continuous v)
    (phi : Fin 5 → Lp ℝ 2 normalizedIntervalMeasure) (i j : Fin 5) :
    Measurable (fun e : NonAmplitudeEnvironment n r ↦
      frozenHiddenTaylorConditionalCosineKernelAdaptedAnalysisGram
        (n := n) (r := r) (M := M) e v hv phi i j) := by
  unfold frozenHiddenTaylorConditionalCosineKernelAdaptedAnalysisGram
  simp only [Matrix.mul_apply, Matrix.transpose_apply]
  exact Finset.measurable_sum _ fun k _ ↦
    (continuous_frozenHiddenTaylorConditionalCosineKernelAdaptedAnalysisMatrix_apply
      v hv phi i k).measurable.mul
      (continuous_frozenHiddenTaylorConditionalCosineKernelAdaptedAnalysisMatrix_apply
        v hv phi j k).measurable

/-- The cosine-kernel-adapted five-by-five Gram determinant is measurable in
the non-amplitude environment. -/
theorem measurable_frozenHiddenTaylorConditionalCosineKernelAdaptedAnalysisGram_det
    {n r M : ℕ} (v : ℝ → ℝ) (hv : Continuous v)
    (phi : Fin 5 → Lp ℝ 2 normalizedIntervalMeasure) :
    Measurable (fun e : NonAmplitudeEnvironment n r ↦
      (frozenHiddenTaylorConditionalCosineKernelAdaptedAnalysisGram
        (n := n) (r := r) (M := M) e v hv phi).det) := by
  simp_rw [Matrix.det_apply']
  apply Finset.measurable_sum
  intro sigma _
  exact measurable_const.mul <|
    Finset.measurable_prod _ fun i _ ↦
      measurable_frozenHiddenTaylorConditionalCosineKernelAdaptedAnalysisGram_apply
        v hv phi (sigma i) i

/-- A fixed lower-threshold event for the adapted Gram determinant is
measurable. -/
theorem measurableSet_frozenHiddenTaylorConditionalCosineKernelAdaptedAnalysisGram_det_ge
    {n r M : ℕ} (v : ℝ → ℝ) (hv : Continuous v)
    (phi : Fin 5 → Lp ℝ 2 normalizedIntervalMeasure) (delta : ℝ) :
    MeasurableSet {e : NonAmplitudeEnvironment n r | delta ≤
      (frozenHiddenTaylorConditionalCosineKernelAdaptedAnalysisGram
        (n := n) (r := r) (M := M) e v hv phi).det} := by
  exact measurableSet_le measurable_const
    (measurable_frozenHiddenTaylorConditionalCosineKernelAdaptedAnalysisGram_det v hv phi)

end

end MMNNTrain
