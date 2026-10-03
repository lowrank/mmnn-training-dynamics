import MMNNTrain.Initialization.Fields.FrozenTaylor.InitializationFrozenHiddenTaylorConditionalReferenceCosineFiveRowMinor

/-!
Measurability of the fixed reference-cosine five-row minor.

The selected Gram determinant is written as a finite tuple of literal source
integrals.  This makes its threshold event measurable before any determinant
lower tail is attempted.
-/

namespace MMNNTrain

open MeasureTheory Set

noncomputable section

/-- A literal integral expression for a compactified all-cosine matrix entry.
Unlike an `Lp` inner product, this expression is directly suited to proving
measurability in the non-amplitude environment. -/
def frozenHiddenTaylorConditionalReferenceCosineCompactifiedCoefficient
    {n r M : ℕ} (x y : ℝ) (e : NonAmplitudeEnvironment n r) (i k : Fin n) : ℝ :=
  Real.sqrt (1 / 3 : ℝ) * (Real.sqrt (n : ℝ))⁻¹ * (Real.sqrt (n : ℝ))⁻¹ *
    ∫ t,
      outerWeightMatrixEnvironmentFrozenHiddenTaylorCosineFeature n r M
        (outerWeightMatrixEnvironmentTuple n r (nonAmplitudeEnvironmentLift n r e))
        (initializationOuterWeightMatrix n r (nonAmplitudeEnvironmentLift n r e)) i t *
          outerWeightMatrixEnvironmentFrozenHiddenTaylorSineFeature n r M
            (outerWeightMatrixEnvironmentTuple n r (nonAmplitudeEnvironmentLift n r e))
            (initializationOuterWeightMatrix n r (nonAmplitudeEnvironmentLift n r e)) k t *
              nonAmplitudeEnvironmentCompactifiedChordSection n r x y e t
      ∂normalizedIntervalMeasure

/-- The literal compactified integral is the corresponding all-cosine matrix
entry. -/
theorem
    frozenHiddenTaylorConditionalAllCosineResidualAnalysisMatrix_apply_eq_compactifiedCoefficient
    {n r M : ℕ} (x y : ℝ) (e : NonAmplitudeEnvironment n r) (i k : Fin n) :
    frozenHiddenTaylorConditionalAllCosineResidualAnalysisMatrix
      (n := n) (r := r) (M := M) e
      (nonAmplitudeEnvironmentCompactifiedChordSection n r x y e)
      (continuous_nonAmplitudeEnvironmentCompactifiedChordSection n r x y e) i k =
      frozenHiddenTaylorConditionalReferenceCosineCompactifiedCoefficient
        (n := n) (r := r) (M := M) x y e i k := by
  unfold frozenHiddenTaylorConditionalAllCosineResidualAnalysisMatrix
    frozenHiddenTaylorConditionalReferenceCosineCompactifiedCoefficient
  rw [L2.inner_def]
  congr 1
  apply integral_congr_ae
  filter_upwards [
    outerWeightMatrixEnvironmentFrozenHiddenTaylorCosineFeatureL2_coeFn_ae n r M
      (outerWeightMatrixEnvironmentTuple n r (nonAmplitudeEnvironmentLift n r e))
      (initializationOuterWeightMatrix n r (nonAmplitudeEnvironmentLift n r e)) i,
    frozenHiddenTaylorConditionalSineSectionL2_coeFn_ae n r M e
      (nonAmplitudeEnvironmentCompactifiedChordSection n r x y e)
      (continuous_nonAmplitudeEnvironmentCompactifiedChordSection n r x y e) k] with t hcos hsine
  rw [hcos, hsine, Real.inner_apply]
  unfold frozenHiddenTaylorConditionalSineSection
  ring

private theorem measurable_nonAmplitudeEnvironment_outerWeightMatrixTuple {n r : ℕ} :
    Measurable (fun e : NonAmplitudeEnvironment n r ↦
      outerWeightMatrixEnvironmentTuple n r (nonAmplitudeEnvironmentLift n r e)) :=
  (measurable_outerWeightMatrixEnvironmentTuple n r).comp
    (measurable_nonAmplitudeEnvironmentLift n r)

private theorem measurable_nonAmplitudeEnvironment_initializationOuterWeightMatrix {n r : ℕ} :
    Measurable (fun e : NonAmplitudeEnvironment n r ↦
      initializationOuterWeightMatrix n r (nonAmplitudeEnvironmentLift n r e)) :=
  (measurable_initializationOuterWeightMatrix n r).comp
    (measurable_nonAmplitudeEnvironmentLift n r)

private theorem measurable_uncurry_nonAmplitudeEnvironment_outerWeightMatrixData {n r : ℕ} :
    Measurable (fun et : NonAmplitudeEnvironment n r × ℝ ↦
      ((outerWeightMatrixEnvironmentTuple n r (nonAmplitudeEnvironmentLift n r et.1),
        initializationOuterWeightMatrix n r (nonAmplitudeEnvironmentLift n r et.1)), et.2)) :=
  Measurable.prodMk
    ((measurable_nonAmplitudeEnvironment_outerWeightMatrixTuple.prodMk
      measurable_nonAmplitudeEnvironment_initializationOuterWeightMatrix).comp measurable_fst)
    measurable_snd

private theorem measurable_uncurry_nonAmplitudeEnvironmentCompactifiedChordSection
    {n r : ℕ} (x y : ℝ) :
    Measurable (fun et : NonAmplitudeEnvironment n r × ℝ ↦
      nonAmplitudeEnvironmentCompactifiedChordSection n r x y et.1 et.2) := by
  simpa only [Function.comp_def, nonAmplitudeEnvironmentCompactifiedChordSection] using
    (measurable_uncurry_outerWeightMatrixEnvironmentCompactifiedChordSection n r x y).comp
      ((measurable_nonAmplitudeEnvironment_outerWeightMatrixTuple.comp measurable_fst).prodMk
        measurable_snd)

private theorem measurable_uncurry_nonAmplitudeEnvironmentFrozenHiddenTaylorCosineFeature
    {n r M : ℕ} (i : Fin n) :
    Measurable (fun et : NonAmplitudeEnvironment n r × ℝ ↦
      outerWeightMatrixEnvironmentFrozenHiddenTaylorCosineFeature n r M
        (outerWeightMatrixEnvironmentTuple n r (nonAmplitudeEnvironmentLift n r et.1))
        (initializationOuterWeightMatrix n r (nonAmplitudeEnvironmentLift n r et.1)) i et.2) := by
  simpa only [Function.comp_def] using
    (measurable_uncurry_outerWeightMatrixEnvironmentFrozenHiddenTaylorCosineFeature n r M i).comp
      measurable_uncurry_nonAmplitudeEnvironment_outerWeightMatrixData

private theorem measurable_uncurry_nonAmplitudeEnvironmentFrozenHiddenTaylorSineFeature
    {n r M : ℕ} (k : Fin n) :
    Measurable (fun et : NonAmplitudeEnvironment n r × ℝ ↦
      outerWeightMatrixEnvironmentFrozenHiddenTaylorSineFeature n r M
        (outerWeightMatrixEnvironmentTuple n r (nonAmplitudeEnvironmentLift n r et.1))
        (initializationOuterWeightMatrix n r (nonAmplitudeEnvironmentLift n r et.1)) k et.2) := by
  simpa only [Function.comp_def] using
    (measurable_uncurry_outerWeightMatrixEnvironmentFrozenHiddenTaylorSineFeature n r M k).comp
      measurable_uncurry_nonAmplitudeEnvironment_outerWeightMatrixData

private theorem measurable_uncurry_nonAmplitudeEnvironmentFrozenHiddenTaylorCosineSineIntegrand
    {n r M : ℕ} (x y : ℝ) (i k : Fin n) :
    Measurable (fun et : NonAmplitudeEnvironment n r × ℝ ↦
      outerWeightMatrixEnvironmentFrozenHiddenTaylorCosineFeature n r M
        (outerWeightMatrixEnvironmentTuple n r (nonAmplitudeEnvironmentLift n r et.1))
        (initializationOuterWeightMatrix n r (nonAmplitudeEnvironmentLift n r et.1)) i et.2 *
          outerWeightMatrixEnvironmentFrozenHiddenTaylorSineFeature n r M
            (outerWeightMatrixEnvironmentTuple n r (nonAmplitudeEnvironmentLift n r et.1))
            (initializationOuterWeightMatrix n r (nonAmplitudeEnvironmentLift n r et.1)) k et.2 *
              nonAmplitudeEnvironmentCompactifiedChordSection n r x y et.1 et.2) :=
  ((measurable_uncurry_nonAmplitudeEnvironmentFrozenHiddenTaylorCosineFeature i).mul
    (measurable_uncurry_nonAmplitudeEnvironmentFrozenHiddenTaylorSineFeature k)).mul
      (measurable_uncurry_nonAmplitudeEnvironmentCompactifiedChordSection x y)

private theorem measurable_nonAmplitudeEnvironmentFrozenHiddenTaylorCosineSineIntegral
    {n r M : ℕ} (x y : ℝ) (i k : Fin n) :
    Measurable (fun e : NonAmplitudeEnvironment n r ↦
      ∫ t,
        outerWeightMatrixEnvironmentFrozenHiddenTaylorCosineFeature n r M
          (outerWeightMatrixEnvironmentTuple n r (nonAmplitudeEnvironmentLift n r e))
          (initializationOuterWeightMatrix n r (nonAmplitudeEnvironmentLift n r e)) i t *
            outerWeightMatrixEnvironmentFrozenHiddenTaylorSineFeature n r M
              (outerWeightMatrixEnvironmentTuple n r (nonAmplitudeEnvironmentLift n r e))
              (initializationOuterWeightMatrix n r (nonAmplitudeEnvironmentLift n r e)) k t *
                nonAmplitudeEnvironmentCompactifiedChordSection n r x y e t
        ∂normalizedIntervalMeasure) := by
  let _ : IsFiniteMeasure normalizedIntervalMeasure := ⟨by
    rw [normalizedIntervalMeasure_univ]
    norm_num⟩
  have hintegrand :=
    measurable_uncurry_nonAmplitudeEnvironmentFrozenHiddenTaylorCosineSineIntegrand
      (n := n) (r := r) (M := M) x y i k
  exact hintegrand.stronglyMeasurable.integral_prod_right'.measurable

/-- The literal compactified all-cosine coefficient is measurable in the
complete non-amplitude environment. -/
theorem measurable_frozenHiddenTaylorConditionalReferenceCosineCompactifiedCoefficient
    {n r M : ℕ} (x y : ℝ) (i k : Fin n) :
    Measurable (fun e : NonAmplitudeEnvironment n r ↦
      frozenHiddenTaylorConditionalReferenceCosineCompactifiedCoefficient
        (n := n) (r := r) (M := M) x y e i k) := by
  unfold frozenHiddenTaylorConditionalReferenceCosineCompactifiedCoefficient
  exact ((measurable_const.mul measurable_const).mul measurable_const).mul
    (measurable_nonAmplitudeEnvironmentFrozenHiddenTaylorCosineSineIntegral x y i k)

/-- Every entry of the compactified all-cosine analysis matrix is measurable. -/
theorem measurable_frozenHiddenTaylorConditionalAllCosineResidualAnalysisMatrix_compactified_apply
    {n r M : ℕ} (x y : ℝ) (i k : Fin n) :
    Measurable (fun e : NonAmplitudeEnvironment n r ↦
      frozenHiddenTaylorConditionalAllCosineResidualAnalysisMatrix
        (n := n) (r := r) (M := M) e
        (nonAmplitudeEnvironmentCompactifiedChordSection n r x y e)
        (continuous_nonAmplitudeEnvironmentCompactifiedChordSection n r x y e) i k) := by
  have hformula :
      (fun e : NonAmplitudeEnvironment n r ↦
        frozenHiddenTaylorConditionalAllCosineResidualAnalysisMatrix
          (n := n) (r := r) (M := M) e
          (nonAmplitudeEnvironmentCompactifiedChordSection n r x y e)
          (continuous_nonAmplitudeEnvironmentCompactifiedChordSection n r x y e) i k) =
        fun e ↦
          frozenHiddenTaylorConditionalReferenceCosineCompactifiedCoefficient
            (n := n) (r := r) (M := M) x y e i k := by
    funext e
    exact
      frozenHiddenTaylorConditionalAllCosineResidualAnalysisMatrix_apply_eq_compactifiedCoefficient
        x y e i k
  rw [hformula]
  exact
    measurable_frozenHiddenTaylorConditionalReferenceCosineCompactifiedCoefficient x y i k

/-- Each selected-five-row minor entry is measurable for the compactified
section. -/
theorem measurable_frozenHiddenTaylorConditionalReferenceCosineFiveRowMinorMatrix_compactified_apply
    {n r M : ℕ} (x y : ℝ) (s : Fin 5 → Fin n) (i : Fin 5) (k : Fin n) :
    Measurable (fun e : NonAmplitudeEnvironment n r ↦
      frozenHiddenTaylorConditionalReferenceCosineFiveRowMinorMatrix
        (n := n) (r := r) (M := M) e
        (nonAmplitudeEnvironmentCompactifiedChordSection n r x y e)
        (continuous_nonAmplitudeEnvironmentCompactifiedChordSection n r x y e) s i k) := by
  unfold frozenHiddenTaylorConditionalReferenceCosineFiveRowMinorMatrix
  simpa only [Matrix.submatrix_apply, id_eq] using
    measurable_frozenHiddenTaylorConditionalAllCosineResidualAnalysisMatrix_compactified_apply
      x y (s i) k

/-- Each entry of the compactified selected-five-row Gram is measurable. -/
theorem measurable_frozenHiddenTaylorConditionalReferenceCosineFiveRowMinorGram_compactified_apply
    {n r M : ℕ} (x y : ℝ) (s : Fin 5 → Fin n) (i j : Fin 5) :
    Measurable (fun e : NonAmplitudeEnvironment n r ↦
      frozenHiddenTaylorConditionalReferenceCosineFiveRowMinorGram
        (n := n) (r := r) (M := M) e
        (nonAmplitudeEnvironmentCompactifiedChordSection n r x y e)
        (continuous_nonAmplitudeEnvironmentCompactifiedChordSection n r x y e) s i j) := by
  unfold frozenHiddenTaylorConditionalReferenceCosineFiveRowMinorGram
  simp only [Matrix.mul_apply, Matrix.transpose_apply]
  apply Finset.measurable_sum
  intro k _
  exact
    (measurable_frozenHiddenTaylorConditionalReferenceCosineFiveRowMinorMatrix_compactified_apply
      x y s i k).mul
      (measurable_frozenHiddenTaylorConditionalReferenceCosineFiveRowMinorMatrix_compactified_apply
        x y s j k)

/-- The selected compactified row-Gram determinant is measurable. -/
theorem measurable_frozenHiddenTaylorConditionalReferenceCosineFiveRowMinorGram_compactified_det
    {n r M : ℕ} (x y : ℝ) (s : Fin 5 → Fin n) :
    Measurable (fun e : NonAmplitudeEnvironment n r ↦
      (frozenHiddenTaylorConditionalReferenceCosineFiveRowMinorGram
        (n := n) (r := r) (M := M) e
        (nonAmplitudeEnvironmentCompactifiedChordSection n r x y e)
        (continuous_nonAmplitudeEnvironmentCompactifiedChordSection n r x y e) s).det) := by
  simp_rw [Matrix.det_apply']
  apply Finset.measurable_sum
  intro sigma _
  exact measurable_const.mul <|
    Finset.measurable_prod _ fun i _ ↦
      measurable_frozenHiddenTaylorConditionalReferenceCosineFiveRowMinorGram_compactified_apply
        x y s (sigma i) i

/-- The determinant-threshold event for one fixed compactified five-row minor. -/
def frozenHiddenTaylorConditionalReferenceCosineFiveRowMinorGramDetEvent
    {n r M : ℕ} (x y delta : ℝ) (s : Fin 5 → Fin n) : Set (NonAmplitudeEnvironment n r) :=
  {e | delta ≤
    (frozenHiddenTaylorConditionalReferenceCosineFiveRowMinorGram
      (n := n) (r := r) (M := M) e
      (nonAmplitudeEnvironmentCompactifiedChordSection n r x y e)
      (continuous_nonAmplitudeEnvironmentCompactifiedChordSection n r x y e) s).det}

/-- Every fixed selected-minor determinant threshold event is measurable. -/
theorem measurableSet_frozenHiddenTaylorConditionalReferenceCosineFiveRowMinorGramDetEvent
    {n r M : ℕ} (x y delta : ℝ) (s : Fin 5 → Fin n) :
    MeasurableSet
      (frozenHiddenTaylorConditionalReferenceCosineFiveRowMinorGramDetEvent
        (n := n) (r := r) (M := M) x y delta s) := by
  unfold frozenHiddenTaylorConditionalReferenceCosineFiveRowMinorGramDetEvent
  exact measurableSet_le measurable_const
    (measurable_frozenHiddenTaylorConditionalReferenceCosineFiveRowMinorGram_compactified_det x y s)

/-- A positive determinant threshold gives pointwise fifth-singular-value
positivity on its measurable selected-minor event. -/
theorem
    frozenHiddenTaylorConditionalReferenceCosineFiveRowMinorMap_singularValue_four_pos_on_detEvent
    {n r M : ℕ} (x y delta : ℝ) (s : Fin 5 → Fin n) (hdelta : 0 < delta)
    (e : NonAmplitudeEnvironment n r)
    (he : e ∈ frozenHiddenTaylorConditionalReferenceCosineFiveRowMinorGramDetEvent
      (n := n) (r := r) (M := M) x y delta s) :
    0 < LinearMap.singularValues
      (frozenHiddenTaylorConditionalReferenceCosineFiveRowMinorMap
        (n := n) (r := r) (M := M) e
        (nonAmplitudeEnvironmentCompactifiedChordSection n r x y e)
        (continuous_nonAmplitudeEnvironmentCompactifiedChordSection n r x y e) s) 4 := by
  apply
    frozenHiddenTaylorConditionalReferenceCosineFiveRowMinorMap_singularValue_four_pos_of_det_pos
  exact lt_of_lt_of_le hdelta he

end

end MMNNTrain
