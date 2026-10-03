import MMNNTrain.Initialization.Fields.FrozenTaylor.InitializationFrozenHiddenTaylorConditionalCosineKernelAdaptedGram
import MMNNTrain.Initialization.Fields.FrozenTaylor.InitializationFrozenHiddenTaylorChordSineL2Continuity
import MMNNTrain.Initialization.Fields.FrozenTaylor.InitializationFrozenHiddenTaylorCosineL2Continuity

/-!
# Measurability of the compactified kernel-adapted Gram determinant

The source section in this module is the compactified chord selected by the
same non-amplitude environment that supplies the frozen feature rows.  Joint
`L²` continuity of that chord-weighted sine section makes each adapted
coefficient continuous.  The finite Gram and determinant are consequently
measurable.
-/

namespace MMNNTrain

open MeasureTheory Set

noncomputable section

/-- Every compactified kernel-adapted analysis coefficient is continuous in
the complete non-amplitude environment. -/
theorem
    continuous_frozenHiddenTaylorConditionalCosineKernelAdaptedAnalysisMatrix_compactified_apply
    {n r M : ℕ} (x y : ℝ)
    (phi : Fin 5 → Lp ℝ 2 normalizedIntervalMeasure) (i : Fin 5) (k : Fin n) :
    Continuous (fun e : NonAmplitudeEnvironment n r ↦
      frozenHiddenTaylorConditionalCosineKernelAdaptedAnalysisMatrix
        (n := n) (r := r) (M := M) e
        (nonAmplitudeEnvironmentCompactifiedChordSection n r x y e)
        (continuous_nonAmplitudeEnvironmentCompactifiedChordSection n r x y e) phi i k) := by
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
    (hcos.inner (continuous_frozenHiddenTaylorConditionalChordSineSectionL2 x y k))

/-- Every entry of the compactified kernel-adapted row Gram is measurable. -/
theorem measurable_frozenHiddenTaylorConditionalCosineKernelAdaptedAnalysisGram_compactified_apply
    {n r M : ℕ} (x y : ℝ)
    (phi : Fin 5 → Lp ℝ 2 normalizedIntervalMeasure) (i j : Fin 5) :
    Measurable (fun e : NonAmplitudeEnvironment n r ↦
      frozenHiddenTaylorConditionalCosineKernelAdaptedAnalysisGram
        (n := n) (r := r) (M := M) e
        (nonAmplitudeEnvironmentCompactifiedChordSection n r x y e)
        (continuous_nonAmplitudeEnvironmentCompactifiedChordSection n r x y e) phi i j) := by
  unfold frozenHiddenTaylorConditionalCosineKernelAdaptedAnalysisGram
  simp only [Matrix.mul_apply, Matrix.transpose_apply]
  exact Finset.measurable_sum _ fun k _ ↦
    (continuous_frozenHiddenTaylorConditionalCosineKernelAdaptedAnalysisMatrix_compactified_apply
      x y phi i k).measurable.mul
      (continuous_frozenHiddenTaylorConditionalCosineKernelAdaptedAnalysisMatrix_compactified_apply
        x y phi j k).measurable

/-- The compactified kernel-adapted five-by-five Gram determinant is
measurable in the complete non-amplitude environment. -/
theorem measurable_frozenHiddenTaylorConditionalCosineKernelAdaptedAnalysisGram_compactified_det
    {n r M : ℕ} (x y : ℝ)
    (phi : Fin 5 → Lp ℝ 2 normalizedIntervalMeasure) :
    Measurable (fun e : NonAmplitudeEnvironment n r ↦
      (frozenHiddenTaylorConditionalCosineKernelAdaptedAnalysisGram
        (n := n) (r := r) (M := M) e
        (nonAmplitudeEnvironmentCompactifiedChordSection n r x y e)
        (continuous_nonAmplitudeEnvironmentCompactifiedChordSection n r x y e) phi).det) := by
  simp_rw [Matrix.det_apply']
  apply Finset.measurable_sum
  intro sigma _
  exact measurable_const.mul <|
    Finset.measurable_prod _ fun i _ ↦
      measurable_frozenHiddenTaylorConditionalCosineKernelAdaptedAnalysisGram_compactified_apply
        x y phi (sigma i) i

/-- The lower-threshold event for the compactified kernel-adapted determinant. -/
def frozenHiddenTaylorConditionalCosineKernelAdaptedAnalysisGramCompactifiedDetEvent
    {n r M : ℕ} (x y delta : ℝ)
    (phi : Fin 5 → Lp ℝ 2 normalizedIntervalMeasure) :
    Set (NonAmplitudeEnvironment n r) :=
  {e | delta ≤
    (frozenHiddenTaylorConditionalCosineKernelAdaptedAnalysisGram
      (n := n) (r := r) (M := M) e
      (nonAmplitudeEnvironmentCompactifiedChordSection n r x y e)
      (continuous_nonAmplitudeEnvironmentCompactifiedChordSection n r x y e) phi).det}

/-- Every fixed compactified kernel-adapted determinant lower-threshold event
is measurable. -/
theorem
    measurableSet_frozenHiddenTaylorConditionalCosineKernelAdaptedAnalysisGramCompactifiedDetEvent
    {n r M : ℕ} (x y delta : ℝ)
    (phi : Fin 5 → Lp ℝ 2 normalizedIntervalMeasure) :
    MeasurableSet
      (frozenHiddenTaylorConditionalCosineKernelAdaptedAnalysisGramCompactifiedDetEvent
        (n := n) (r := r) (M := M) x y delta phi) := by
  unfold frozenHiddenTaylorConditionalCosineKernelAdaptedAnalysisGramCompactifiedDetEvent
  exact measurableSet_le measurable_const
    (measurable_frozenHiddenTaylorConditionalCosineKernelAdaptedAnalysisGram_compactified_det
      x y phi)

end

end MMNNTrain
