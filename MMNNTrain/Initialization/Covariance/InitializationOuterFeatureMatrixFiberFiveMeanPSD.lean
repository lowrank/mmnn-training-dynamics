import MMNNTrain.Initialization.Covariance.InitializationOuterFeatureMatrixFiberFiveInitializedGramMargin

/-!
Positive semidefiniteness of the complete-row product population Gram matrix.

This is a deterministic integral fact.  It does not provide the strictly
positive population margin or its high-probability environment event.
-/

namespace MMNNTrain

open MeasureTheory ProbabilityTheory

noncomputable section

private theorem integrable_outerFeatureMatrixFiberTrigonometricFiveNormalizedRowSum
    {n r : ℕ} (hn : n ≠ 0)
    (e : (Finset.univ \ initializationOuterFeatureCoordinates n r :
      Finset (InitializationCoordinate n r)) → ℝ)
    (i j : Fin 5) :
    Integrable (fun rows ↦
      outerFeatureMatrixFiberTrigonometricFiveNormalizedRowSum e rows i j)
      (outerFeatureMatrixFiberRowMeasure n r) := by
  let _ : ∀ k : Fin n, IsProbabilityMeasure
      ((initializationProbabilitySpace n r :
        Measure (InitializationCoordinate n r → ℝ)).map
          (initializationOuterFeatureRowPair n r k)) := fun k ↦
    Measure.isProbabilityMeasure_map
      ((measurable_pi_apply _).prodMk
        (measurable_pi_lambda _ fun _ ↦ measurable_pi_apply _)).aemeasurable
  let _ : IsFiniteMeasure (outerFeatureMatrixFiberRowMeasure n r) := by
    unfold outerFeatureMatrixFiberRowMeasure
    infer_instance
  unfold outerFeatureMatrixFiberTrigonometricFiveNormalizedRowSum
  apply integrable_finsetSum Finset.univ
  intro k _
  have hmeas := measurable_outerFeatureMatrixFiberTrigonometricFiveNormalizedRowProduct
    e i j k
  refine Integrable.of_bound hmeas.aestronglyMeasurable 1 ?_
  filter_upwards with rows
  rw [Real.norm_eq_abs]
  exact abs_outerFeatureMatrixFiberTrigonometricFiveNormalizedRowProduct_le_one
    hn e i j k (rows k)

private theorem dotProduct_mulVec_outerFeatureMatrixFiberFiveMeanMatrix_eq_integral
    {n r : ℕ} (hn : n ≠ 0)
    (e : (Finset.univ \ initializationOuterFeatureCoordinates n r :
      Finset (InitializationCoordinate n r)) → ℝ) (x : Fin 5 → ℝ) :
    dotProduct x (Matrix.mulVec
      (fun i j ↦ outerFeatureMatrixFiberTrigonometricFiveNormalizedRowMean e i j) x) =
      ∫ rows, dotProduct x (Matrix.mulVec
        (fun i j ↦ outerFeatureMatrixFiberTrigonometricFiveNormalizedRowSum e rows i j) x)
          ∂outerFeatureMatrixFiberRowMeasure n r := by
  let _ : ∀ k : Fin n, IsProbabilityMeasure
      ((initializationProbabilitySpace n r :
        Measure (InitializationCoordinate n r → ℝ)).map
          (initializationOuterFeatureRowPair n r k)) := fun k ↦
    Measure.isProbabilityMeasure_map
      ((measurable_pi_apply _).prodMk
        (measurable_pi_lambda _ fun _ ↦ measurable_pi_apply _)).aemeasurable
  let _ : IsFiniteMeasure (outerFeatureMatrixFiberRowMeasure n r) := by
    unfold outerFeatureMatrixFiberRowMeasure
    infer_instance
  have hintegrable (i j : Fin 5) :
      Integrable (fun rows ↦
        outerFeatureMatrixFiberTrigonometricFiveNormalizedRowSum e rows i j)
        (outerFeatureMatrixFiberRowMeasure n r) :=
    integrable_outerFeatureMatrixFiberTrigonometricFiveNormalizedRowSum hn e i j
  change (∑ i, x i * ∑ j,
      (∫ rows, outerFeatureMatrixFiberTrigonometricFiveNormalizedRowSum e rows i j
        ∂outerFeatureMatrixFiberRowMeasure n r) * x j) = _
  calc
    ∑ i, x i * ∑ j,
        (∫ rows, outerFeatureMatrixFiberTrigonometricFiveNormalizedRowSum e rows i j
          ∂outerFeatureMatrixFiberRowMeasure n r) * x j =
        ∑ i, ∑ j, x i *
          ((∫ rows, outerFeatureMatrixFiberTrigonometricFiveNormalizedRowSum e rows i j
            ∂outerFeatureMatrixFiberRowMeasure n r) * x j) := by
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.mul_sum]
    _ = ∑ i, ∑ j, ∫ rows,
        x i * outerFeatureMatrixFiberTrigonometricFiveNormalizedRowSum e rows i j * x j
          ∂outerFeatureMatrixFiberRowMeasure n r := by
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      simp only [← integral_mul_const, ← integral_const_mul, mul_assoc]
    _ = ∫ rows, ∑ i, ∑ j,
        x i * outerFeatureMatrixFiberTrigonometricFiveNormalizedRowSum e rows i j * x j
          ∂outerFeatureMatrixFiberRowMeasure n r := by
      symm
      calc
        ∫ rows, ∑ i, ∑ j,
            x i * outerFeatureMatrixFiberTrigonometricFiveNormalizedRowSum e rows i j * x j
              ∂outerFeatureMatrixFiberRowMeasure n r =
            ∑ i, ∫ rows, ∑ j,
              x i * outerFeatureMatrixFiberTrigonometricFiveNormalizedRowSum e rows i j * x j
                ∂outerFeatureMatrixFiberRowMeasure n r :=
          integral_finsetSum Finset.univ fun i _ ↦
            integrable_finsetSum Finset.univ fun j _ ↦
              ((hintegrable i j).const_mul (x i)).mul_const (x j)
        _ = ∑ i, ∑ j, ∫ rows,
            x i * outerFeatureMatrixFiberTrigonometricFiveNormalizedRowSum e rows i j * x j
              ∂outerFeatureMatrixFiberRowMeasure n r := by
          apply Finset.sum_congr rfl
          intro i _
          exact integral_finsetSum Finset.univ fun j _ ↦
            ((hintegrable i j).const_mul (x i)).mul_const (x j)
    _ = ∫ rows, dotProduct x (Matrix.mulVec
        (fun i j ↦ outerFeatureMatrixFiberTrigonometricFiveNormalizedRowSum e rows i j) x)
          ∂outerFeatureMatrixFiberRowMeasure n r := by
      apply integral_congr_ae
      filter_upwards with rows
      simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      ring

/-- The exact product-row population matrix on every common-environment fiber
is positive semidefinite. -/
theorem posSemidef_outerFeatureMatrixFiberFiveMeanMatrix
    {n r : ℕ} (hn : n ≠ 0)
    (e : (Finset.univ \ initializationOuterFeatureCoordinates n r :
      Finset (InitializationCoordinate n r)) → ℝ) :
    Matrix.PosSemidef
      (fun i j ↦ outerFeatureMatrixFiberTrigonometricFiveNormalizedRowMean e i j) := by
  let _ : ∀ k : Fin n, IsProbabilityMeasure
      ((initializationProbabilitySpace n r :
        Measure (InitializationCoordinate n r → ℝ)).map
          (initializationOuterFeatureRowPair n r k)) := fun k ↦
    Measure.isProbabilityMeasure_map
      ((measurable_pi_apply _).prodMk
        (measurable_pi_lambda _ fun _ ↦ measurable_pi_apply _)).aemeasurable
  let _ : IsFiniteMeasure (outerFeatureMatrixFiberRowMeasure n r) := by
    unfold outerFeatureMatrixFiberRowMeasure
    infer_instance
  apply Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
  · apply Matrix.IsHermitian.ext
    intro i j
    simp only [star_trivial]
    unfold outerFeatureMatrixFiberTrigonometricFiveNormalizedRowMean
      outerFeatureMatrixFiberTrigonometricFiveNormalizedRowSum
    apply integral_congr_ae
    filter_upwards with rows
    apply Finset.sum_congr rfl
    intro k _
    unfold outerFeatureMatrixFiberTrigonometricFiveNormalizedRowProduct
    ring
  · intro x
    simp only [star_trivial]
    rw [dotProduct_mulVec_outerFeatureMatrixFiberFiveMeanMatrix_eq_integral hn e x]
    apply integral_nonneg
    intro rows
    have hrow : Matrix.PosSemidef
        (fun i j ↦ outerFeatureMatrixFiberTrigonometricFiveNormalizedRowSum e rows i j) := by
      have heq :
          (fun i j ↦ outerFeatureMatrixFiberTrigonometricFiveNormalizedRowSum e rows i j) =
            (n : ℝ) • RealTrigPolynomial.sourceTrigonometricFiveOutputAnalysisRowGram
              (nonAmplitudeEnvironmentTuple n r
                (outerFeatureMatrixReassembly n r e rows)) := by
        ext i j
        simpa only [Matrix.smul_apply, smul_eq_mul] using
          outerFeatureMatrixFiberTrigonometricFiveNormalizedRowSum_eq_width_mul_rowGram e rows i j
      rw [heq]
      exact (RealTrigPolynomial.posSemidef_sourceTrigonometricFiveOutputAnalysisRowGram _).smul
        (Nat.cast_nonneg n)
    exact hrow.dotProduct_mulVec_nonneg x

/-- The initialized complete-row product population matrix is positive
semidefinite. -/
theorem posSemidef_initializationOuterFeatureMatrixFiberFiveMeanMatrix
    {n r : ℕ} (hn : n ≠ 0) (z : InitializationCoordinate n r → ℝ) :
    (initializationOuterFeatureMatrixFiberFiveMeanMatrix z).PosSemidef := by
  change Matrix.PosSemidef (fun i j ↦
    outerFeatureMatrixFiberTrigonometricFiveNormalizedRowMean
      (outerFeatureMatrixEnvironmentTuple n r z) i j)
  exact posSemidef_outerFeatureMatrixFiberFiveMeanMatrix hn
    (outerFeatureMatrixEnvironmentTuple n r z)

/-- The trace of every complete-row product population matrix is at most
five times the width. -/
theorem trace_outerFeatureMatrixFiberFiveMeanMatrix_le_five_mul_width
    {n r : ℕ} (hn : n ≠ 0)
    (e : (Finset.univ \ initializationOuterFeatureCoordinates n r :
      Finset (InitializationCoordinate n r)) → ℝ) :
    Matrix.trace (fun i j ↦ outerFeatureMatrixFiberTrigonometricFiveNormalizedRowMean e i j) ≤
      5 * (n : ℝ) := by
  let _ : ∀ k : Fin n, IsProbabilityMeasure
      ((initializationProbabilitySpace n r :
        Measure (InitializationCoordinate n r → ℝ)).map
          (initializationOuterFeatureRowPair n r k)) := fun k ↦
    Measure.isProbabilityMeasure_map
      ((measurable_pi_apply _).prodMk
        (measurable_pi_lambda _ fun _ ↦ measurable_pi_apply _)).aemeasurable
  let _ : IsProbabilityMeasure (outerFeatureMatrixFiberRowMeasure n r) := by
    unfold outerFeatureMatrixFiberRowMeasure
    infer_instance
  have hdiagonal (i : Fin 5) :
      (∫ rows, outerFeatureMatrixFiberTrigonometricFiveNormalizedRowSum e rows i i
        ∂outerFeatureMatrixFiberRowMeasure n r) ≤ (n : ℝ) := by
    calc
      (∫ rows, outerFeatureMatrixFiberTrigonometricFiveNormalizedRowSum e rows i i
          ∂outerFeatureMatrixFiberRowMeasure n r) ≤
          ∫ _rows, (n : ℝ) ∂outerFeatureMatrixFiberRowMeasure n r := by
        apply integral_mono_ae
        · exact integrable_outerFeatureMatrixFiberTrigonometricFiveNormalizedRowSum hn e i i
        · exact integrable_const _
        · filter_upwards with rows
          unfold outerFeatureMatrixFiberTrigonometricFiveNormalizedRowSum
          calc
            ∑ k, outerFeatureMatrixFiberTrigonometricFiveNormalizedRowProduct e i i k (rows k) ≤
                ∑ _k : Fin n, (1 : ℝ) :=
              Finset.sum_le_sum fun k _ ↦
                (le_abs_self _).trans
                  (abs_outerFeatureMatrixFiberTrigonometricFiveNormalizedRowProduct_le_one
                    hn e i i k (rows k))
            _ = (n : ℝ) := by simp
      _ = (n : ℝ) := by simp
  change (∑ i : Fin 5, ∫ rows,
    outerFeatureMatrixFiberTrigonometricFiveNormalizedRowSum e rows i i
      ∂outerFeatureMatrixFiberRowMeasure n r) ≤ 5 * (n : ℝ)
  calc
    ∑ i : Fin 5, ∫ rows,
        outerFeatureMatrixFiberTrigonometricFiveNormalizedRowSum e rows i i
          ∂outerFeatureMatrixFiberRowMeasure n r ≤ ∑ _i : Fin 5, (n : ℝ) :=
      Finset.sum_le_sum fun i _ ↦ hdiagonal i
    _ = 5 * (n : ℝ) := by norm_num

/-- The initialized complete-row product population matrix has trace at most
five times the width. -/
theorem trace_initializationOuterFeatureMatrixFiberFiveMeanMatrix_le_five_mul_width
    {n r : ℕ} (hn : n ≠ 0) (z : InitializationCoordinate n r → ℝ) :
    Matrix.trace (initializationOuterFeatureMatrixFiberFiveMeanMatrix z) ≤ 5 * (n : ℝ) := by
  change Matrix.trace (fun i j ↦
    outerFeatureMatrixFiberTrigonometricFiveNormalizedRowMean
      (outerFeatureMatrixEnvironmentTuple n r z) i j) ≤ 5 * (n : ℝ)
  exact trace_outerFeatureMatrixFiberFiveMeanMatrix_le_five_mul_width hn
    (outerFeatureMatrixEnvironmentTuple n r z)

end

end MMNNTrain
