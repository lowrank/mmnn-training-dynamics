import MMNNTrain.InitializationPointKernelSelectedMeanDeterminantEventTail

/-!
# Positive semidefiniteness of the truncated point-score mean

Outer-weight truncation masks whole columns of the point-score linearization.
The retained row sum is therefore still an exact Gram matrix, and its fiber
mean is positive semidefinite.
-/

namespace MMNNTrain

open MeasureTheory ProbabilityTheory

noncomputable section

/-- The linearization with complete outer rows masked by the retained-row
outer-weight condition. -/
def outerFeatureMatrixFiberPointScoreMaskedLinearizationMatrix
    {n r : ℕ}
    (e : (Finset.univ \ initializationOuterFeatureCoordinates n r :
      Finset (InitializationCoordinate n r)) → ℝ)
    (target : ℝ → ℝ) (fixed : FixedParameters n r) (x : Fin 5 → ℝ)
    (a : Fin 5 → Fin r) (W : ℝ) (rows : Fin n → ℝ × (Fin r → ℝ)) :
    Matrix (Fin 5) (Fin n) ℝ :=
  fun i k ↦ (outerFeatureMatrixFiberOuterWeightRowGoodSet r W).indicator
    (fun p ↦ outerFeatureMatrixFiberInitialHiddenKickPointScoreLinearizationMatrix
      e target fixed x a (outerFeatureMatrixConstantRows p) i k) (rows k)

/-- The retained point-score row-sum matrix is the Gram matrix of its
whole-row-masked linearization. -/
theorem outerFeatureMatrixFiberPointScoreTruncatedRowSumMatrix_eq_gram
    {n r : ℕ}
    (e : (Finset.univ \ initializationOuterFeatureCoordinates n r :
      Finset (InitializationCoordinate n r)) → ℝ)
    (target : ℝ → ℝ) (fixed : FixedParameters n r) (x : Fin 5 → ℝ)
    (a : Fin 5 → Fin r) (W : ℝ) (rows : Fin n → ℝ × (Fin r → ℝ)) :
    outerFeatureMatrixFiberPointScoreTruncatedRowSumMatrix e target fixed x a W rows =
      outerFeatureMatrixFiberPointScoreMaskedLinearizationMatrix
          e target fixed x a W rows *
        (outerFeatureMatrixFiberPointScoreMaskedLinearizationMatrix
          e target fixed x a W rows).transpose := by
  ext i j
  simp only [outerFeatureMatrixFiberPointScoreTruncatedRowSumMatrix,
    outerFeatureMatrixFiberPointScoreGramEntryOuterWeightTruncatedRowSum,
    Matrix.mul_apply, Matrix.transpose_apply]
  apply Finset.sum_congr rfl
  intro k _
  by_cases hp : rows k ∈ outerFeatureMatrixFiberOuterWeightRowGoodSet r W
  · simp [outerFeatureMatrixFiberPointScoreMaskedLinearizationMatrix,
      outerFeatureMatrixFiberPointScoreGramEntryOuterWeightTruncatedSummand,
      outerFeatureMatrixFiberPointScoreGramEntrySummand, Set.indicator_of_mem hp]
  · simp [outerFeatureMatrixFiberPointScoreMaskedLinearizationMatrix,
      outerFeatureMatrixFiberPointScoreGramEntryOuterWeightTruncatedSummand,
      Set.indicator_of_notMem hp]

/-- Truncating complete outer rows preserves positive semidefiniteness of
the literal point-score row sum. -/
theorem posSemidef_outerFeatureMatrixFiberPointScoreTruncatedRowSumMatrix
    {n r : ℕ}
    (e : (Finset.univ \ initializationOuterFeatureCoordinates n r :
      Finset (InitializationCoordinate n r)) → ℝ)
    (target : ℝ → ℝ) (fixed : FixedParameters n r) (x : Fin 5 → ℝ)
    (a : Fin 5 → Fin r) (W : ℝ) (rows : Fin n → ℝ × (Fin r → ℝ)) :
    (outerFeatureMatrixFiberPointScoreTruncatedRowSumMatrix
      e target fixed x a W rows).PosSemidef := by
  rw [outerFeatureMatrixFiberPointScoreTruncatedRowSumMatrix_eq_gram]
  simpa using Matrix.posSemidef_self_mul_conjTranspose
    (outerFeatureMatrixFiberPointScoreMaskedLinearizationMatrix
      e target fixed x a W rows)

/-- A finite quadratic form commutes with an entrywise matrix integral. -/
theorem dotProduct_mulVec_finFive_integral
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (A : Ω → Matrix (Fin 5) (Fin 5) ℝ)
    (hint : ∀ i j, Integrable (fun ω ↦ A ω i j) μ) (u : Fin 5 → ℝ) :
    dotProduct u (Matrix.mulVec (fun i j ↦ ∫ ω, A ω i j ∂μ) u) =
      ∫ ω, dotProduct u (Matrix.mulVec (A ω) u) ∂μ := by
  change (∑ i, u i * ∑ j, (∫ ω, A ω i j ∂μ) * u j) = _
  calc
    ∑ i, u i * ∑ j, (∫ ω, A ω i j ∂μ) * u j =
        ∑ i, ∑ j, u i * ((∫ ω, A ω i j ∂μ) * u j) := by
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.mul_sum]
    _ = ∑ i, ∑ j, ∫ ω, u i * A ω i j * u j ∂μ := by
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      simp only [← integral_mul_const, ← integral_const_mul, mul_assoc]
    _ = ∫ ω, ∑ i, ∑ j, u i * A ω i j * u j ∂μ := by
      symm
      rw [integral_finsetSum Finset.univ fun i _ ↦
        integrable_finsetSum Finset.univ fun j _ ↦
          ((hint i j).const_mul (u i)).mul_const (u j)]
      apply Finset.sum_congr rfl
      intro i _
      rw [integral_finsetSum Finset.univ fun j _ ↦
        ((hint i j).const_mul (u i)).mul_const (u j)]
    _ = ∫ ω, dotProduct u (Matrix.mulVec (A ω) u) ∂μ := by
      apply integral_congr_ae
      filter_upwards with ω
      simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      ring

/-- Truncation makes every fixed-fiber point-score row-sum entry integrable. -/
theorem integrable_outerFeatureMatrixFiberPointScoreTruncatedRowSumMatrix_apply
    {n r : ℕ} (hn : n ≠ 0)
    (e : (Finset.univ \ initializationOuterFeatureCoordinates n r :
      Finset (InitializationCoordinate n r)) → ℝ)
    (target : ℝ → ℝ) (htarget : Measurable target)
    (fixed : FixedParameters n r) (x : Fin 5 → ℝ) (a : Fin 5 → Fin r)
    (R W : ℝ)
    (hresidual : ∀ y, |outerFeatureMatrixFiberInitialResidualOffset e target y| ≤ R)
    (hW : 0 ≤ W) (i j : Fin 5) :
    Integrable (fun rows ↦
      outerFeatureMatrixFiberPointScoreTruncatedRowSumMatrix e target fixed x a W rows i j)
      (outerFeatureMatrixFiberRowMeasure n r) := by
  let _ : ∀ k : Fin n, IsProbabilityMeasure
      ((initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).map
        (initializationOuterFeatureRowPair n r k)) := fun k ↦
    Measure.isProbabilityMeasure_map
      ((measurable_pi_apply _).prodMk
        (measurable_pi_lambda _ fun _ ↦ measurable_pi_apply _)).aemeasurable
  let _ : IsProbabilityMeasure (outerFeatureMatrixFiberRowMeasure n r) := by
    unfold outerFeatureMatrixFiberRowMeasure
    infer_instance
  have hmeas : Measurable (fun rows ↦
      outerFeatureMatrixFiberPointScoreTruncatedRowSumMatrix
        e target fixed x a W rows i j) := by
    change Measurable (fun rows ↦
      outerFeatureMatrixFiberPointScoreGramEntryOuterWeightTruncatedRowSum
        e target fixed x a W rows i j)
    unfold outerFeatureMatrixFiberPointScoreGramEntryOuterWeightTruncatedRowSum
    apply Finset.measurable_sum
    intro k _
    exact (measurable_outerFeatureMatrixFiberPointScoreGramEntryOuterWeightTruncated
      e target fixed x a W i j k htarget).comp (measurable_pi_apply k)
  refine Integrable.of_bound hmeas.aestronglyMeasurable
    ((n : ℝ) * outerFeatureMatrixFiberPointScoreGramEntryEnvelope n R W) ?_
  filter_upwards with rows
  rw [Real.norm_eq_abs]
  exact abs_outerFeatureMatrixFiberPointScoreTruncatedRowSum_le
    hn e target fixed x a R W hresidual hW rows i j

/-- The exact retained-row fiber mean is positive semidefinite, with no
separate moment premise because truncation supplies a uniform entry bound. -/
theorem posSemidef_outerFeatureMatrixFiberPointScoreTruncatedMeanMatrix
    {n r : ℕ} (hn : n ≠ 0)
    (e : (Finset.univ \ initializationOuterFeatureCoordinates n r :
      Finset (InitializationCoordinate n r)) → ℝ)
    (target : ℝ → ℝ) (htarget : Measurable target)
    (fixed : FixedParameters n r) (x : Fin 5 → ℝ) (a : Fin 5 → Fin r)
    (R W : ℝ)
    (hresidual : ∀ y, |outerFeatureMatrixFiberInitialResidualOffset e target y| ≤ R)
    (hW : 0 ≤ W) :
    (outerFeatureMatrixFiberPointScoreTruncatedMeanMatrix e target fixed x a W).PosSemidef := by
  let _ : ∀ k : Fin n, IsProbabilityMeasure
      ((initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).map
        (initializationOuterFeatureRowPair n r k)) := fun k ↦
    Measure.isProbabilityMeasure_map
      ((measurable_pi_apply _).prodMk
        (measurable_pi_lambda _ fun _ ↦ measurable_pi_apply _)).aemeasurable
  let _ : IsProbabilityMeasure (outerFeatureMatrixFiberRowMeasure n r) := by
    unfold outerFeatureMatrixFiberRowMeasure
    infer_instance
  let μ : Measure (Fin n → ℝ × (Fin r → ℝ)) := outerFeatureMatrixFiberRowMeasure n r
  let A : (Fin n → ℝ × (Fin r → ℝ)) → Matrix (Fin 5) (Fin 5) ℝ := fun rows ↦
    outerFeatureMatrixFiberPointScoreTruncatedRowSumMatrix e target fixed x a W rows
  have hint (i j : Fin 5) : Integrable (fun rows ↦ A rows i j) μ :=
    integrable_outerFeatureMatrixFiberPointScoreTruncatedRowSumMatrix_apply
      hn e target htarget fixed x a R W hresidual hW i j
  have hherm : (outerFeatureMatrixFiberPointScoreTruncatedMeanMatrix
      e target fixed x a W).IsHermitian := by
    apply Matrix.IsHermitian.ext
    intro i j
    simp only [star_trivial]
    change (∫ rows, A rows j i ∂μ) = ∫ rows, A rows i j ∂μ
    apply integral_congr_ae
    filter_upwards with rows
    have hrow := posSemidef_outerFeatureMatrixFiberPointScoreTruncatedRowSumMatrix
      e target fixed x a W rows
    simpa only [A, star_trivial] using hrow.isHermitian.apply i j
  apply Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hherm
  intro u
  simp only [star_trivial]
  change 0 ≤ dotProduct u (Matrix.mulVec (fun i j ↦ ∫ rows, A rows i j ∂μ) u)
  rw [dotProduct_mulVec_finFive_integral μ A hint u]
  apply integral_nonneg
  intro rows
  exact (posSemidef_outerFeatureMatrixFiberPointScoreTruncatedRowSumMatrix
    e target fixed x a W rows).dotProduct_mulVec_nonneg u

/-- The exact truncated point-score fiber mean never has a negative
determinant. A strictly positive quantitative floor remains separate. -/
theorem det_nonneg_outerFeatureMatrixFiberPointScoreTruncatedMeanMatrix
    {n r : ℕ} (hn : n ≠ 0)
    (e : (Finset.univ \ initializationOuterFeatureCoordinates n r :
      Finset (InitializationCoordinate n r)) → ℝ)
    (target : ℝ → ℝ) (htarget : Measurable target)
    (fixed : FixedParameters n r) (x : Fin 5 → ℝ) (a : Fin 5 → Fin r)
    (R W : ℝ)
    (hresidual : ∀ y, |outerFeatureMatrixFiberInitialResidualOffset e target y| ≤ R)
    (hW : 0 ≤ W) :
    0 ≤ (outerFeatureMatrixFiberPointScoreTruncatedMeanMatrix
      e target fixed x a W).det :=
  (posSemidef_outerFeatureMatrixFiberPointScoreTruncatedMeanMatrix
    hn e target htarget fixed x a R W hresidual hW).det_nonneg

#print axioms posSemidef_outerFeatureMatrixFiberPointScoreTruncatedRowSumMatrix
#print axioms posSemidef_outerFeatureMatrixFiberPointScoreTruncatedMeanMatrix
#print axioms det_nonneg_outerFeatureMatrixFiberPointScoreTruncatedMeanMatrix

end

end MMNNTrain
