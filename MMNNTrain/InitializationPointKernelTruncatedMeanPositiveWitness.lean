import MMNNTrain.InitializationPointKernelTruncatedMeanPSD

/-!
# A positive-measure row witness makes the point-score fiber mean strict

The retained fiber mean is already positive semidefinite. A positive-measure
family of nonsingular retained complete-row Grams makes every nonzero
quadratic direction strictly positive after integration.
-/

namespace MMNNTrain

open MeasureTheory ProbabilityTheory

noncomputable section

/-- A positive-measure family of nonsingular retained row Grams forces the
exact truncated point-score fiber mean to be positive definite. -/
theorem posDef_outerFeatureMatrixFiberPointScoreTruncatedMeanMatrix_of_rowWitness
    {n r : ℕ} (hn : n ≠ 0)
    (e : (Finset.univ \ initializationOuterFeatureCoordinates n r :
      Finset (InitializationCoordinate n r)) → ℝ)
    (target : ℝ → ℝ) (htarget : Measurable target)
    (fixed : FixedParameters n r) (x : Fin 5 → ℝ) (a : Fin 5 → Fin r)
    (R W : ℝ)
    (hresidual : ∀ y, |outerFeatureMatrixFiberInitialResidualOffset e target y| ≤ R)
    (hW : 0 ≤ W) (E : Set (Fin n → ℝ × (Fin r → ℝ)))
    (hE : 0 < (outerFeatureMatrixFiberRowMeasure n r) E)
    (hdet : ∀ rows ∈ E,
      0 < (outerFeatureMatrixFiberPointScoreTruncatedRowSumMatrix
        e target fixed x a W rows).det) :
    (outerFeatureMatrixFiberPointScoreTruncatedMeanMatrix
      e target fixed x a W).PosDef := by
  let μ : Measure (Fin n → ℝ × (Fin r → ℝ)) := outerFeatureMatrixFiberRowMeasure n r
  let A : (Fin n → ℝ × (Fin r → ℝ)) → Matrix (Fin 5) (Fin 5) ℝ := fun rows ↦
    outerFeatureMatrixFiberPointScoreTruncatedRowSumMatrix e target fixed x a W rows
  have hmean := posSemidef_outerFeatureMatrixFiberPointScoreTruncatedMeanMatrix
    hn e target htarget fixed x a R W hresidual hW
  apply Matrix.PosDef.of_dotProduct_mulVec_pos hmean.isHermitian
  intro u hu
  simp only [star_trivial]
  have hint (i j : Fin 5) : Integrable (fun rows ↦ A rows i j) μ :=
    integrable_outerFeatureMatrixFiberPointScoreTruncatedRowSumMatrix_apply
      hn e target htarget fixed x a R W hresidual hW i j
  have hquad : Integrable (fun rows ↦ dotProduct u (Matrix.mulVec (A rows) u)) μ := by
    change Integrable (fun rows ↦ ∑ i, u i * ∑ j, A rows i j * u j) μ
    apply integrable_finsetSum Finset.univ
    intro i _
    exact (integrable_finsetSum Finset.univ fun j _ ↦
      (hint i j).mul_const (u j)).const_mul (u i)
  have hnonneg (rows : Fin n → ℝ × (Fin r → ℝ)) :
      0 ≤ dotProduct u (Matrix.mulVec (A rows) u) :=
    (posSemidef_outerFeatureMatrixFiberPointScoreTruncatedRowSumMatrix
      e target fixed x a W rows).dotProduct_mulVec_nonneg u
  change 0 < dotProduct u (Matrix.mulVec
    (fun i j ↦ ∫ rows, A rows i j ∂μ) u)
  rw [dotProduct_mulVec_finFive_integral μ A hint u]
  apply (integral_pos_iff_support_of_nonneg hnonneg hquad).mpr
  apply lt_of_lt_of_le hE
  apply measure_mono
  intro rows hr
  rw [Function.mem_support]
  have hrow := posSemidef_outerFeatureMatrixFiberPointScoreTruncatedRowSumMatrix
    e target fixed x a W rows
  have hrowPos : (A rows).PosDef :=
    hrow.posDef_iff_det_ne_zero.mpr (ne_of_gt (hdet rows hr))
  exact ne_of_gt (by simpa only [star_trivial] using hrowPos.dotProduct_mulVec_pos hu)

/-- The same positive-measure retained-row witness yields a strictly
positive determinant of the exact truncated fiber mean. -/
theorem det_pos_outerFeatureMatrixFiberPointScoreTruncatedMeanMatrix_of_rowWitness
    {n r : ℕ} (hn : n ≠ 0)
    (e : (Finset.univ \ initializationOuterFeatureCoordinates n r :
      Finset (InitializationCoordinate n r)) → ℝ)
    (target : ℝ → ℝ) (htarget : Measurable target)
    (fixed : FixedParameters n r) (x : Fin 5 → ℝ) (a : Fin 5 → Fin r)
    (R W : ℝ)
    (hresidual : ∀ y, |outerFeatureMatrixFiberInitialResidualOffset e target y| ≤ R)
    (hW : 0 ≤ W) (E : Set (Fin n → ℝ × (Fin r → ℝ)))
    (hE : 0 < (outerFeatureMatrixFiberRowMeasure n r) E)
    (hdet : ∀ rows ∈ E,
      0 < (outerFeatureMatrixFiberPointScoreTruncatedRowSumMatrix
        e target fixed x a W rows).det) :
    0 < (outerFeatureMatrixFiberPointScoreTruncatedMeanMatrix
      e target fixed x a W).det :=
  (posDef_outerFeatureMatrixFiberPointScoreTruncatedMeanMatrix_of_rowWitness
    hn e target htarget fixed x a R W hresidual hW E hE hdet).det_pos

#print axioms det_pos_outerFeatureMatrixFiberPointScoreTruncatedMeanMatrix_of_rowWitness

end

end MMNNTrain
