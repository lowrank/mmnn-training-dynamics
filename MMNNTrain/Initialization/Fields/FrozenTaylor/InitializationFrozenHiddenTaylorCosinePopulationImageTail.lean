import MMNNTrain.Scaffold.Probability.Gaussian.IndependentHilbertSampleMeanSecondMoment
import MMNNTrain.Initialization.Fields.FrozenTaylor.InitializationFrozenHiddenTaylorCosinePopulationImage

/-!
# Strong concentration of the frozen cosine covariance image

On a fixed common-environment fibre, the literal cosine covariance applied
to a fixed source test is an average of independent Hilbert-valued rank-one
row images.  This module identifies that average exactly and applies the
dimension-free second-moment bound for independent Hilbert-valued means.
-/

namespace MMNNTrain

open MeasureTheory ProbabilityTheory

noncomputable section

private instance : MeasurableSpace (Lp ℝ 2 normalizedIntervalMeasure) :=
  borel (Lp ℝ 2 normalizedIntervalMeasure)

private instance : BorelSpace (Lp ℝ 2 normalizedIntervalMeasure) := ⟨rfl⟩

/-- Reassembly identifies the literal frozen cosine covariance image with
the average of the row-local rank-one images. -/
theorem frozenHiddenTaylorConditionalCosineCovariance_apply_outerFeatureMatrixReassembly
    {n r M : ℕ}
    (e : (Finset.univ \ initializationOuterFeatureCoordinates n r :
      Finset (InitializationCoordinate n r)) → ℝ)
    (rows : Fin n → ℝ × (Fin r → ℝ))
    (f : Lp ℝ 2 normalizedIntervalMeasure) :
    frozenHiddenTaylorConditionalCosineCovariance n r M
        (nonAmplitudeEnvironmentTuple n r (outerFeatureMatrixReassembly n r e rows)) f =
      (n : ℝ)⁻¹ • ∑ k,
        outerFeatureMatrixFiberFrozenHiddenTaylorCosinePopulationImageIntegrand
          M e k f (rows k) := by
  unfold frozenHiddenTaylorConditionalCosineCovariance finiteRankL2EnergyOperator
  simp only [smul_apply, sum_apply, InnerProductSpace.rankOne_apply]
  apply congrArg ((n : ℝ)⁻¹ • ·)
  apply Finset.sum_congr rfl
  intro k _
  rw [frozenHiddenTaylorConditionalCosineFeatureL2_outerFeatureMatrixReassembly_eq_rowFeature
    e rows k]
  rfl

/-- A row-local rank-one image integrated against the complete product-row
law has its one-row population value. -/
theorem integral_outerFeatureMatrixFiberFrozenHiddenTaylorCosinePopulationImageIntegrand_comp_eval
    {n r M : ℕ}
    (e : (Finset.univ \ initializationOuterFeatureCoordinates n r :
      Finset (InitializationCoordinate n r)) → ℝ)
    (k : Fin n) (f : Lp ℝ 2 normalizedIntervalMeasure) :
    ∫ rows,
        outerFeatureMatrixFiberFrozenHiddenTaylorCosinePopulationImageIntegrand
          M e k f (rows k)
      ∂outerFeatureMatrixFiberRowMeasure n r =
      outerFeatureMatrixFiberFrozenHiddenTaylorCosinePopulationImage M e k f := by
  let _ : ∀ l : Fin n, IsProbabilityMeasure
      ((initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).map
        (initializationOuterFeatureRowPair n r l)) := fun l ↦
    Measure.isProbabilityMeasure_map
      ((measurable_pi_apply _).prodMk
        (measurable_pi_lambda _ fun _ ↦ measurable_pi_apply _)).aemeasurable
  unfold outerFeatureMatrixFiberRowMeasure
  rw [integral_comp_eval
    (continuous_outerFeatureMatrixFiberFrozenHiddenTaylorCosinePopulationImageIntegrand
      (M := M) e k f).aestronglyMeasurable]
  rfl

/-- The row image centered by its exact one-row population mean. -/
def outerFeatureMatrixFiberFrozenHiddenTaylorCosineCenteredPopulationImage
    {n r : ℕ} (M : ℕ)
    (e : (Finset.univ \ initializationOuterFeatureCoordinates n r :
      Finset (InitializationCoordinate n r)) → ℝ)
    (f : Lp ℝ 2 normalizedIntervalMeasure) (k : Fin n)
    (rows : Fin n → ℝ × (Fin r → ℝ)) : Lp ℝ 2 normalizedIntervalMeasure :=
  outerFeatureMatrixFiberFrozenHiddenTaylorCosinePopulationImageIntegrand
      M e k f (rows k) -
    outerFeatureMatrixFiberFrozenHiddenTaylorCosinePopulationImage M e k f

/-- Every centered row image has norm at most twice the norm of the tested
source direction. -/
theorem norm_outerFeatureMatrixFiberFrozenHiddenTaylorCosineCenteredPopulationImage_le
    {n r M : ℕ}
    (e : (Finset.univ \ initializationOuterFeatureCoordinates n r :
      Finset (InitializationCoordinate n r)) → ℝ)
    (f : Lp ℝ 2 normalizedIntervalMeasure) (k : Fin n)
    (rows : Fin n → ℝ × (Fin r → ℝ)) :
    ‖outerFeatureMatrixFiberFrozenHiddenTaylorCosineCenteredPopulationImage
        M e f k rows‖ ≤ 2 * ‖f‖ := by
  unfold outerFeatureMatrixFiberFrozenHiddenTaylorCosineCenteredPopulationImage
  calc
    ‖outerFeatureMatrixFiberFrozenHiddenTaylorCosinePopulationImageIntegrand
        M e k f (rows k) -
      outerFeatureMatrixFiberFrozenHiddenTaylorCosinePopulationImage M e k f‖ ≤
        ‖outerFeatureMatrixFiberFrozenHiddenTaylorCosinePopulationImageIntegrand
          M e k f (rows k)‖ +
        ‖outerFeatureMatrixFiberFrozenHiddenTaylorCosinePopulationImage M e k f‖ :=
      norm_sub_le _ _
    _ ≤ ‖f‖ + ‖f‖ := add_le_add
      (norm_outerFeatureMatrixFiberFrozenHiddenTaylorCosinePopulationImageIntegrand_le
        (M := M) e k f (rows k))
      (norm_outerFeatureMatrixFiberFrozenHiddenTaylorCosinePopulationImage_le
        (M := M) e k f)
    _ = 2 * ‖f‖ := by ring

/-- The centered row images are mutually independent under the complete
product-row law. -/
theorem iIndepFun_outerFeatureMatrixFiberFrozenHiddenTaylorCosineCenteredPopulationImage
    {n r M : ℕ}
    (e : (Finset.univ \ initializationOuterFeatureCoordinates n r :
      Finset (InitializationCoordinate n r)) → ℝ)
    (f : Lp ℝ 2 normalizedIntervalMeasure) :
    iIndepFun
      (outerFeatureMatrixFiberFrozenHiddenTaylorCosineCenteredPopulationImage M e f)
      (outerFeatureMatrixFiberRowMeasure n r) := by
  let _ : ∀ k : Fin n, IsProbabilityMeasure
      ((initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).map
        (initializationOuterFeatureRowPair n r k)) := fun k ↦
    Measure.isProbabilityMeasure_map
      ((measurable_pi_apply _).prodMk
        (measurable_pi_lambda _ fun _ ↦ measurable_pi_apply _)).aemeasurable
  unfold outerFeatureMatrixFiberRowMeasure
    outerFeatureMatrixFiberFrozenHiddenTaylorCosineCenteredPopulationImage
  exact iIndepFun_pi fun k ↦
    ((continuous_outerFeatureMatrixFiberFrozenHiddenTaylorCosinePopulationImageIntegrand
      (M := M) e k f).sub continuous_const).aemeasurable

/-- Each centered row image is Bochner integrable under the complete
product-row law. -/
theorem integrable_outerFeatureMatrixFiberFrozenHiddenTaylorCosineCenteredPopulationImage
    {n r M : ℕ}
    (e : (Finset.univ \ initializationOuterFeatureCoordinates n r :
      Finset (InitializationCoordinate n r)) → ℝ)
    (f : Lp ℝ 2 normalizedIntervalMeasure) (k : Fin n) :
    Integrable
      (outerFeatureMatrixFiberFrozenHiddenTaylorCosineCenteredPopulationImage M e f k)
      (outerFeatureMatrixFiberRowMeasure n r) := by
  let _ : ∀ l : Fin n, IsProbabilityMeasure
      ((initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).map
        (initializationOuterFeatureRowPair n r l)) := fun l ↦
    Measure.isProbabilityMeasure_map
      ((measurable_pi_apply _).prodMk
        (measurable_pi_lambda _ fun _ ↦ measurable_pi_apply _)).aemeasurable
  let _ : IsProbabilityMeasure (outerFeatureMatrixFiberRowMeasure n r) := by
    unfold outerFeatureMatrixFiberRowMeasure
    infer_instance
  apply Integrable.of_bound
    (((continuous_outerFeatureMatrixFiberFrozenHiddenTaylorCosinePopulationImageIntegrand
      (M := M) e k f).sub continuous_const).comp (continuous_apply k)).aestronglyMeasurable
    (2 * ‖f‖)
  exact Filter.Eventually.of_forall fun rows ↦
    norm_outerFeatureMatrixFiberFrozenHiddenTaylorCosineCenteredPopulationImage_le e f k rows

/-- The squared norm of each centered row image is integrable. -/
theorem integrable_norm_sq_outerFeatureMatrixFiberFrozenHiddenTaylorCosineCenteredPopulationImage
    {n r M : ℕ}
    (e : (Finset.univ \ initializationOuterFeatureCoordinates n r :
      Finset (InitializationCoordinate n r)) → ℝ)
    (f : Lp ℝ 2 normalizedIntervalMeasure) (k : Fin n) :
    Integrable (fun rows ↦
      ‖outerFeatureMatrixFiberFrozenHiddenTaylorCosineCenteredPopulationImage
        M e f k rows‖ ^ 2) (outerFeatureMatrixFiberRowMeasure n r) := by
  let _ : ∀ l : Fin n, IsProbabilityMeasure
      ((initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).map
        (initializationOuterFeatureRowPair n r l)) := fun l ↦
    Measure.isProbabilityMeasure_map
      ((measurable_pi_apply _).prodMk
        (measurable_pi_lambda _ fun _ ↦ measurable_pi_apply _)).aemeasurable
  let _ : IsProbabilityMeasure (outerFeatureMatrixFiberRowMeasure n r) := by
    unfold outerFeatureMatrixFiberRowMeasure
    infer_instance
  apply Integrable.of_bound
    ((((continuous_outerFeatureMatrixFiberFrozenHiddenTaylorCosinePopulationImageIntegrand
      (M := M) e k f).sub continuous_const).comp (continuous_apply k)).norm.pow 2
      |>.aestronglyMeasurable) ((2 * ‖f‖) ^ 2)
  filter_upwards with rows
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (by norm_num) (norm_nonneg _))).mpr
    (norm_outerFeatureMatrixFiberFrozenHiddenTaylorCosineCenteredPopulationImage_le e f k rows)

/-- Each centered row image has Bochner mean zero. -/
theorem integral_outerFeatureMatrixFiberFrozenHiddenTaylorCosineCenteredPopulationImage_eq_zero
    {n r M : ℕ}
    (e : (Finset.univ \ initializationOuterFeatureCoordinates n r :
      Finset (InitializationCoordinate n r)) → ℝ)
    (f : Lp ℝ 2 normalizedIntervalMeasure) (k : Fin n) :
    ∫ rows,
      outerFeatureMatrixFiberFrozenHiddenTaylorCosineCenteredPopulationImage M e f k rows
      ∂outerFeatureMatrixFiberRowMeasure n r = 0 := by
  let _ : ∀ l : Fin n, IsProbabilityMeasure
      ((initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).map
        (initializationOuterFeatureRowPair n r l)) := fun l ↦
    Measure.isProbabilityMeasure_map
      ((measurable_pi_apply _).prodMk
        (measurable_pi_lambda _ fun _ ↦ measurable_pi_apply _)).aemeasurable
  let _ : IsProbabilityMeasure (outerFeatureMatrixFiberRowMeasure n r) := by
    unfold outerFeatureMatrixFiberRowMeasure
    infer_instance
  unfold outerFeatureMatrixFiberFrozenHiddenTaylorCosineCenteredPopulationImage
  rw [integral_sub]
  · rw [integral_outerFeatureMatrixFiberFrozenHiddenTaylorCosinePopulationImageIntegrand_comp_eval]
    simp
  · apply Integrable.of_bound
      ((continuous_outerFeatureMatrixFiberFrozenHiddenTaylorCosinePopulationImageIntegrand
        (M := M) e k f).comp (continuous_apply k) |>.aestronglyMeasurable) ‖f‖
    exact Filter.Eventually.of_forall fun rows ↦
      norm_outerFeatureMatrixFiberFrozenHiddenTaylorCosinePopulationImageIntegrand_le
        (M := M) e k f (rows k)
  · exact integrable_const _

/-- The centered row-image second moment is bounded by four times the squared
norm of the tested source direction. -/
theorem integral_norm_sq_outerFeatureMatrixFiberFrozenHiddenTaylorCosineCenteredPopulationImage_le
    {n r M : ℕ}
    (e : (Finset.univ \ initializationOuterFeatureCoordinates n r :
      Finset (InitializationCoordinate n r)) → ℝ)
    (f : Lp ℝ 2 normalizedIntervalMeasure) (k : Fin n) :
    ∫ rows,
        ‖outerFeatureMatrixFiberFrozenHiddenTaylorCosineCenteredPopulationImage
          M e f k rows‖ ^ 2
      ∂outerFeatureMatrixFiberRowMeasure n r ≤ 4 * ‖f‖ ^ 2 := by
  let _ : ∀ l : Fin n, IsProbabilityMeasure
      ((initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).map
        (initializationOuterFeatureRowPair n r l)) := fun l ↦
    Measure.isProbabilityMeasure_map
      ((measurable_pi_apply _).prodMk
        (measurable_pi_lambda _ fun _ ↦ measurable_pi_apply _)).aemeasurable
  let _ : IsProbabilityMeasure (outerFeatureMatrixFiberRowMeasure n r) := by
    unfold outerFeatureMatrixFiberRowMeasure
    infer_instance
  calc
    ∫ rows,
        ‖outerFeatureMatrixFiberFrozenHiddenTaylorCosineCenteredPopulationImage
          M e f k rows‖ ^ 2
        ∂outerFeatureMatrixFiberRowMeasure n r ≤
      ∫ _rows, (2 * ‖f‖) ^ 2 ∂outerFeatureMatrixFiberRowMeasure n r := by
        apply integral_mono_ae
        · exact
            integrable_norm_sq_outerFeatureMatrixFiberFrozenHiddenTaylorCosineCenteredPopulationImage
              e f k
        · exact integrable_const _
        · exact Filter.Eventually.of_forall fun rows ↦
            (sq_le_sq₀ (norm_nonneg _)
              (mul_nonneg (by norm_num) (norm_nonneg _))).mpr
              (norm_outerFeatureMatrixFiberFrozenHiddenTaylorCosineCenteredPopulationImage_le
                e f k rows)
    _ = 4 * ‖f‖ ^ 2 := by norm_num [mul_pow]

/-- The centered empirical row-image average is exactly the literal
covariance image minus the average population image. -/
theorem frozenHiddenTaylorConditionalCosineCovariance_apply_sub_populationImageAverage_eq
    {n r M : ℕ}
    (e : (Finset.univ \ initializationOuterFeatureCoordinates n r :
      Finset (InitializationCoordinate n r)) → ℝ)
    (rows : Fin n → ℝ × (Fin r → ℝ))
    (f : Lp ℝ 2 normalizedIntervalMeasure) :
    frozenHiddenTaylorConditionalCosineCovariance n r M
          (nonAmplitudeEnvironmentTuple n r (outerFeatureMatrixReassembly n r e rows)) f -
        (n : ℝ)⁻¹ • ∑ k,
          outerFeatureMatrixFiberFrozenHiddenTaylorCosinePopulationImage M e k f =
      (n : ℝ)⁻¹ • ∑ k,
        outerFeatureMatrixFiberFrozenHiddenTaylorCosineCenteredPopulationImage M e f k rows := by
  rw [frozenHiddenTaylorConditionalCosineCovariance_apply_outerFeatureMatrixReassembly]
  unfold outerFeatureMatrixFiberFrozenHiddenTaylorCosineCenteredPopulationImage
  rw [Finset.sum_sub_distrib, smul_sub]

/-- Dimension-free strong-image concentration for the literal frozen cosine
covariance on every fixed common-environment fibre. -/
theorem measureReal_norm_frozenHiddenTaylorConditionalCosineCovariance_apply_sub_populationImageAverage_ge_le
    {n r M : ℕ} (hn : n ≠ 0)
    (e : (Finset.univ \ initializationOuterFeatureCoordinates n r :
      Finset (InitializationCoordinate n r)) → ℝ)
    (f : Lp ℝ 2 normalizedIntervalMeasure)
    {ε : ℝ} (hε : 0 < ε) :
    (outerFeatureMatrixFiberRowMeasure n r).real
      {rows | ε ≤ ‖
        frozenHiddenTaylorConditionalCosineCovariance n r M
            (nonAmplitudeEnvironmentTuple n r (outerFeatureMatrixReassembly n r e rows)) f -
          (n : ℝ)⁻¹ • ∑ k,
            outerFeatureMatrixFiberFrozenHiddenTaylorCosinePopulationImage M e k f‖} ≤
      4 * ‖f‖ ^ 2 / ((n : ℝ) * ε ^ 2) := by
  let _ : ∀ k : Fin n, IsProbabilityMeasure
      ((initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).map
        (initializationOuterFeatureRowPair n r k)) := fun k ↦
    Measure.isProbabilityMeasure_map
      ((measurable_pi_apply _).prodMk
        (measurable_pi_lambda _ fun _ ↦ measurable_pi_apply _)).aemeasurable
  let _ : IsProbabilityMeasure (outerFeatureMatrixFiberRowMeasure n r) := by
    unfold outerFeatureMatrixFiberRowMeasure
    infer_instance
  rw [show {rows | ε ≤ ‖
      frozenHiddenTaylorConditionalCosineCovariance n r M
          (nonAmplitudeEnvironmentTuple n r (outerFeatureMatrixReassembly n r e rows)) f -
        (n : ℝ)⁻¹ • ∑ k,
          outerFeatureMatrixFiberFrozenHiddenTaylorCosinePopulationImage M e k f‖} =
      {rows | ε ≤ ‖(((Finset.univ : Finset (Fin n)).card : ℝ)⁻¹) • ∑ k : Fin n,
        outerFeatureMatrixFiberFrozenHiddenTaylorCosineCenteredPopulationImage
          M e f k rows‖} by
    ext rows
    simp only [Set.mem_ofPred_eq, Finset.card_univ, Fintype.card_fin]
    rw [frozenHiddenTaylorConditionalCosineCovariance_apply_sub_populationImageAverage_eq]]
  refine (measureReal_norm_finsetAverage_ge_le
    (μ := outerFeatureMatrixFiberRowMeasure n r)
    (X := outerFeatureMatrixFiberFrozenHiddenTaylorCosineCenteredPopulationImage M e f)
    Finset.univ
    (fun k ↦ integrable_outerFeatureMatrixFiberFrozenHiddenTaylorCosineCenteredPopulationImage
      e f k)
    (fun k ↦
      integrable_norm_sq_outerFeatureMatrixFiberFrozenHiddenTaylorCosineCenteredPopulationImage
        e f k)
    (iIndepFun_outerFeatureMatrixFiberFrozenHiddenTaylorCosineCenteredPopulationImage e f)
    (fun k ↦
      integral_outerFeatureMatrixFiberFrozenHiddenTaylorCosineCenteredPopulationImage_eq_zero
        e f k)
    hε).trans ?_
  have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast hn
  have hsum :
      (∑ k : Fin n,
        ∫ rows,
          ‖outerFeatureMatrixFiberFrozenHiddenTaylorCosineCenteredPopulationImage
            M e f k rows‖ ^ 2
          ∂outerFeatureMatrixFiberRowMeasure n r) ≤
        ∑ _k : Fin n, 4 * ‖f‖ ^ 2 := by
    exact Finset.sum_le_sum fun k _ ↦
      integral_norm_sq_outerFeatureMatrixFiberFrozenHiddenTaylorCosineCenteredPopulationImage_le
        e f k
  calc
    ((Finset.univ.card : ℝ)⁻¹) ^ 2 *
          (∑ k ∈ Finset.univ,
            ∫ rows,
              ‖outerFeatureMatrixFiberFrozenHiddenTaylorCosineCenteredPopulationImage
                M e f k rows‖ ^ 2
              ∂outerFeatureMatrixFiberRowMeasure n r) /
        ε ^ 2 ≤
      ((n : ℝ)⁻¹) ^ 2 * (∑ _k : Fin n, 4 * ‖f‖ ^ 2) / ε ^ 2 := by
        simp only [Finset.card_univ, Fintype.card_fin]
        gcongr
    _ = 4 * ‖f‖ ^ 2 / ((n : ℝ) * ε ^ 2) := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      field_simp [hnR, ne_of_gt hε]

end

end MMNNTrain
