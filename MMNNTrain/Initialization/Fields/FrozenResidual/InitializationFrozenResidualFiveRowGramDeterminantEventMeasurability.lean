import MMNNTrain.Initialization.Fields.FrozenTaylor.InitializationFrozenHiddenTaylorConditionalReferenceCosineFiveRowMinorMeasurability
import MMNNTrain.Initialization.Fields.FrozenResidual.InitializationFrozenResidualFiveRowGramFiniteReferenceDeterminantTransfer
import MMNNTrain.Initialization.Fields.FrozenResidual.InitializationFrozenResidualFiveRowGramWeightedCovariance

/-!
Measurability of the compactified frozen-residual five-row Gram event.

Each analysis-matrix entry is rewritten as a literal source integral.  Joint
measurability of the frozen sine feature and compactified chord then passes
through the finite Gram, determinant, and threshold operations.
-/

namespace MMNNTrain

open MeasureTheory Set

noncomputable section

/-- The literal integral representing one compactified frozen-residual
analysis-matrix entry. -/
def frozenResidualFiveCompactifiedCoefficient
    {n r M : ℕ} (x y : ℝ) (e : NonAmplitudeEnvironment n r)
    (j : Fin 5) (k : Fin n) : ℝ :=
  (Real.sqrt (n : ℝ))⁻¹ *
    ∫ t, trigonometricFiveTest j t *
      outerWeightMatrixEnvironmentFrozenHiddenTaylorSineFeature n r M
        (outerWeightMatrixEnvironmentTuple n r (nonAmplitudeEnvironmentLift n r e))
        (initializationOuterWeightMatrix n r (nonAmplitudeEnvironmentLift n r e)) k t *
      nonAmplitudeEnvironmentCompactifiedChordSection n r x y e t
    ∂normalizedIntervalMeasure

/-- The literal coefficient agrees with the corresponding analysis-matrix
entry. -/
theorem frozenResidualFiveAnalysisMatrix_compactified_apply_eq_coefficient
    {n r M : ℕ} (x y : ℝ) (e : NonAmplitudeEnvironment n r)
    (j : Fin 5) (k : Fin n) :
    frozenResidualFiveAnalysisMatrix (M := M) e
        (nonAmplitudeEnvironmentCompactifiedChordSection n r x y e)
        (continuous_nonAmplitudeEnvironmentCompactifiedChordSection n r x y e) j k =
      frozenResidualFiveCompactifiedCoefficient (M := M) x y e j k := by
  rw [frozenResidualFiveAnalysisMatrix_apply_eq_weightedSineCoordinate, L2.inner_def]
  unfold frozenResidualFiveCompactifiedCoefficient
  congr 1
  apply integral_congr_ae
  filter_upwards [
    frozenHiddenTaylorConditionalSineFeatureL2_coeFn_ae n r M e k,
    weightedTrigonometricFiveTestL2_coeFn_ae
      (nonAmplitudeEnvironmentCompactifiedChordSection n r x y e)
      (continuous_nonAmplitudeEnvironmentCompactifiedChordSection n r x y e) j] with t hsine htest
  rw [hsine, htest, Real.inner_apply]
  unfold weightedTrigonometricFiveTest
  ring

private theorem measurable_nonAmplitudeEnvironment_outerWeightMatrixTuple' {n r : ℕ} :
    Measurable (fun e : NonAmplitudeEnvironment n r ↦
      outerWeightMatrixEnvironmentTuple n r (nonAmplitudeEnvironmentLift n r e)) :=
  (measurable_outerWeightMatrixEnvironmentTuple n r).comp
    (measurable_nonAmplitudeEnvironmentLift n r)

private theorem measurable_nonAmplitudeEnvironment_initializationOuterWeightMatrix' {n r : ℕ} :
    Measurable (fun e : NonAmplitudeEnvironment n r ↦
      initializationOuterWeightMatrix n r (nonAmplitudeEnvironmentLift n r e)) :=
  (measurable_initializationOuterWeightMatrix n r).comp
    (measurable_nonAmplitudeEnvironmentLift n r)

private theorem measurable_uncurry_nonAmplitudeEnvironment_outerWeightMatrixData' {n r : ℕ} :
    Measurable (fun et : NonAmplitudeEnvironment n r × ℝ ↦
      ((outerWeightMatrixEnvironmentTuple n r (nonAmplitudeEnvironmentLift n r et.1),
        initializationOuterWeightMatrix n r (nonAmplitudeEnvironmentLift n r et.1)), et.2)) :=
  Measurable.prodMk
    ((measurable_nonAmplitudeEnvironment_outerWeightMatrixTuple'.prodMk
      measurable_nonAmplitudeEnvironment_initializationOuterWeightMatrix').comp measurable_fst)
    measurable_snd

private theorem measurable_uncurry_nonAmplitudeEnvironmentCompactifiedChordSection'
    {n r : ℕ} (x y : ℝ) :
    Measurable (fun et : NonAmplitudeEnvironment n r × ℝ ↦
      nonAmplitudeEnvironmentCompactifiedChordSection n r x y et.1 et.2) := by
  simpa only [Function.comp_def, nonAmplitudeEnvironmentCompactifiedChordSection] using
    (measurable_uncurry_outerWeightMatrixEnvironmentCompactifiedChordSection n r x y).comp
      ((measurable_nonAmplitudeEnvironment_outerWeightMatrixTuple'.comp measurable_fst).prodMk
        measurable_snd)

private theorem measurable_uncurry_nonAmplitudeEnvironmentFrozenHiddenTaylorSineFeature'
    {n r M : ℕ} (k : Fin n) :
    Measurable (fun et : NonAmplitudeEnvironment n r × ℝ ↦
      outerWeightMatrixEnvironmentFrozenHiddenTaylorSineFeature n r M
        (outerWeightMatrixEnvironmentTuple n r (nonAmplitudeEnvironmentLift n r et.1))
        (initializationOuterWeightMatrix n r (nonAmplitudeEnvironmentLift n r et.1)) k et.2) := by
  simpa only [Function.comp_def] using
    (measurable_uncurry_outerWeightMatrixEnvironmentFrozenHiddenTaylorSineFeature n r M k).comp
      measurable_uncurry_nonAmplitudeEnvironment_outerWeightMatrixData'

/-- Every compactified frozen-residual analysis-matrix entry is measurable in
the non-amplitude environment. -/
theorem measurable_frozenResidualFiveAnalysisMatrix_compactified_apply
    {n r M : ℕ} (x y : ℝ) (j : Fin 5) (k : Fin n) :
    Measurable (fun e : NonAmplitudeEnvironment n r ↦
      frozenResidualFiveAnalysisMatrix (M := M) e
        (nonAmplitudeEnvironmentCompactifiedChordSection n r x y e)
        (continuous_nonAmplitudeEnvironmentCompactifiedChordSection n r x y e) j k) := by
  rw [show (fun e : NonAmplitudeEnvironment n r ↦
      frozenResidualFiveAnalysisMatrix (M := M) e
        (nonAmplitudeEnvironmentCompactifiedChordSection n r x y e)
        (continuous_nonAmplitudeEnvironmentCompactifiedChordSection n r x y e) j k) =
      fun e ↦ frozenResidualFiveCompactifiedCoefficient (M := M) x y e j k by
    funext e
    exact frozenResidualFiveAnalysisMatrix_compactified_apply_eq_coefficient x y e j k]
  unfold frozenResidualFiveCompactifiedCoefficient
  let _ : IsFiniteMeasure normalizedIntervalMeasure := ⟨by
    rw [normalizedIntervalMeasure_univ]
    norm_num⟩
  apply measurable_const.mul
  exact (((continuous_trigonometricFiveTest j).measurable.comp measurable_snd).mul
    (measurable_uncurry_nonAmplitudeEnvironmentFrozenHiddenTaylorSineFeature' k) |>.mul
      (measurable_uncurry_nonAmplitudeEnvironmentCompactifiedChordSection' x y)).stronglyMeasurable
        |>.integral_prod_right'.measurable

/-- Every entry of the compactified frozen-residual five-row Gram is
measurable. -/
theorem measurable_frozenResidualFiveRowGram_compactified_apply
    {n r M : ℕ} (x y : ℝ) (i j : Fin 5) :
    Measurable (fun e : NonAmplitudeEnvironment n r ↦
      frozenResidualFiveRowGram (M := M) e
        (nonAmplitudeEnvironmentCompactifiedChordSection n r x y e)
        (continuous_nonAmplitudeEnvironmentCompactifiedChordSection n r x y e) i j) := by
  unfold frozenResidualFiveRowGram
  simp only [Matrix.mul_apply, Matrix.transpose_apply]
  apply Finset.measurable_sum
  intro k _
  exact (measurable_frozenResidualFiveAnalysisMatrix_compactified_apply x y i k).mul
    (measurable_frozenResidualFiveAnalysisMatrix_compactified_apply x y j k)

/-- The compactified frozen-residual five-row Gram determinant is measurable. -/
theorem measurable_frozenResidualFiveRowGram_compactified_det
    {n r M : ℕ} (x y : ℝ) :
    Measurable (fun e : NonAmplitudeEnvironment n r ↦
      (frozenResidualFiveRowGram (M := M) e
        (nonAmplitudeEnvironmentCompactifiedChordSection n r x y e)
        (continuous_nonAmplitudeEnvironmentCompactifiedChordSection n r x y e)).det) := by
  simp_rw [Matrix.det_apply']
  apply Finset.measurable_sum
  intro sigma _
  exact measurable_const.mul <|
    Finset.measurable_prod _ fun i _ ↦
      measurable_frozenResidualFiveRowGram_compactified_apply x y (sigma i) i

/-- The determinant-threshold event for the literal compactified frozen
residual five-row Gram is measurable. -/
theorem measurableSet_frozenResidualFiveRowGramDeterminantEvent
    (n r M : ℕ) (x y delta : ℝ) :
    MeasurableSet (frozenResidualFiveRowGramDeterminantEvent n r M x y delta) := by
  unfold frozenResidualFiveRowGramDeterminantEvent
  exact measurableSet_le measurable_const
    (measurable_frozenResidualFiveRowGram_compactified_det x y)

end

end MMNNTrain
