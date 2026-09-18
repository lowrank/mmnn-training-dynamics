import MMNNTrain.InitializationHiddenQuadraticPointKernelRowFactorization

/-!
The exact complete-outer-row population mean of the literal five point-kernel
hidden-score linear row Gram.

This is only a conditional fiber construction.  It records the exact
product-row expectation and its Gram structure; it does not assert a positive
population margin, an integrability estimate, or a determinant lower tail.
-/

namespace MMNNTrain

open MeasureTheory ProbabilityTheory

noncomputable section

/-- The exact complete-row product-law mean of the literal point-kernel
five-score linear row Gram, conditional on the common outer-feature
environment. -/
def outerFeatureMatrixFiberInitialHiddenKickPointScoreLinearizationRowGramMean
    {n r : ℕ}
    (e : (Finset.univ \ initializationOuterFeatureCoordinates n r :
      Finset (InitializationCoordinate n r)) → ℝ)
    (target : ℝ → ℝ) (fixed : FixedParameters n r) (x : Fin 5 → ℝ)
    (a : Fin 5 → Fin r) : Matrix (Fin 5) (Fin 5) ℝ :=
  fun i j ↦ ∫ rows,
    outerFeatureMatrixFiberInitialHiddenKickPointScoreLinearizationRowGram
      e target fixed x a rows i j ∂outerFeatureMatrixFiberRowMeasure n r

/-- Entrywise, the point-kernel fiber mean is precisely the integral of the
complete-row row Gram under `outerFeatureMatrixFiberRowMeasure`. -/
theorem outerFeatureMatrixFiberInitialHiddenKickPointScoreLinearizationRowGramMean_apply
    {n r : ℕ}
    (e : (Finset.univ \ initializationOuterFeatureCoordinates n r :
      Finset (InitializationCoordinate n r)) → ℝ)
    (target : ℝ → ℝ) (fixed : FixedParameters n r) (x : Fin 5 → ℝ)
    (a : Fin 5 → Fin r) (i j : Fin 5) :
    outerFeatureMatrixFiberInitialHiddenKickPointScoreLinearizationRowGramMean
        e target fixed x a i j =
      ∫ rows,
        outerFeatureMatrixFiberInitialHiddenKickPointScoreLinearizationRowGram
          e target fixed x a rows i j ∂outerFeatureMatrixFiberRowMeasure n r := by
  rfl

/-- At a fixed common environment, the complete-row point-kernel row Gram is
a Borel matrix-valued observable whenever the target is Borel. -/
theorem measurable_outerFeatureMatrixFiberInitialHiddenKickPointScoreLinearizationRowGram
    {n r : ℕ}
    (e : (Finset.univ \ initializationOuterFeatureCoordinates n r :
      Finset (InitializationCoordinate n r)) → ℝ)
    (target : ℝ → ℝ) (fixed : FixedParameters n r) (x : Fin 5 → ℝ)
    (a : Fin 5 → Fin r) (htarget : Measurable target) :
    Measurable (fun rows ↦
      outerFeatureMatrixFiberInitialHiddenKickPointScoreLinearizationRowGram
        e target fixed x a rows) := by
  exact
    (measurable_outerFeatureMatrixFiberInitialHiddenKickPointScoreLinearizationRowGramUncurry
      target fixed x a htarget).comp (measurable_const.prodMk measurable_id)

/-- Every complete-row point-kernel linear row Gram is positive semidefinite. -/
theorem posSemidef_outerFeatureMatrixFiberInitialHiddenKickPointScoreLinearizationRowGram
    {n r : ℕ}
    (e : (Finset.univ \ initializationOuterFeatureCoordinates n r :
      Finset (InitializationCoordinate n r)) → ℝ)
    (target : ℝ → ℝ) (fixed : FixedParameters n r) (x : Fin 5 → ℝ)
    (a : Fin 5 → Fin r) (rows : Fin n → ℝ × (Fin r → ℝ)) :
    (outerFeatureMatrixFiberInitialHiddenKickPointScoreLinearizationRowGram
      e target fixed x a rows).PosSemidef := by
  unfold outerFeatureMatrixFiberInitialHiddenKickPointScoreLinearizationRowGram
  simpa using Matrix.posSemidef_self_mul_conjTranspose
    (outerFeatureMatrixFiberInitialHiddenKickPointScoreLinearizationMatrix e target fixed x a rows)

/-- The exact fiber mean is symmetric.  This uses only the pointwise Gram
identity and no moment estimate. -/
theorem isHermitian_outerFeatureMatrixFiberInitialHiddenKickPointScoreLinearizationRowGramMean
    {n r : ℕ}
    (e : (Finset.univ \ initializationOuterFeatureCoordinates n r :
      Finset (InitializationCoordinate n r)) → ℝ)
    (target : ℝ → ℝ) (fixed : FixedParameters n r) (x : Fin 5 → ℝ)
    (a : Fin 5 → Fin r) :
    (outerFeatureMatrixFiberInitialHiddenKickPointScoreLinearizationRowGramMean
      e target fixed x a).IsHermitian := by
  apply Matrix.IsHermitian.ext
  intro i j
  simp only [star_trivial]
  unfold outerFeatureMatrixFiberInitialHiddenKickPointScoreLinearizationRowGramMean
  apply integral_congr_ae
  filter_upwards with rows
  rw [outerFeatureMatrixFiberInitialHiddenKickPointScoreLinearizationRowGram_apply_eq_sum,
    outerFeatureMatrixFiberInitialHiddenKickPointScoreLinearizationRowGram_apply_eq_sum]
  apply Finset.sum_congr rfl
  intro k _
  ring

private theorem dotProduct_mulVec_outerFeatureMatrixFiberInitialHiddenKickPointScore
    {n r : ℕ}
    (e : (Finset.univ \ initializationOuterFeatureCoordinates n r :
      Finset (InitializationCoordinate n r)) → ℝ)
    (target : ℝ → ℝ) (fixed : FixedParameters n r) (x : Fin 5 → ℝ)
    (a : Fin 5 → Fin r)
    (hintegrable : ∀ i j, Integrable (fun rows ↦
      outerFeatureMatrixFiberInitialHiddenKickPointScoreLinearizationRowGram
        e target fixed x a rows i j) (outerFeatureMatrixFiberRowMeasure n r))
    (u : Fin 5 → ℝ) :
    dotProduct u (Matrix.mulVec
      (outerFeatureMatrixFiberInitialHiddenKickPointScoreLinearizationRowGramMean
        e target fixed x a) u) =
      ∫ rows, dotProduct u (Matrix.mulVec
        (outerFeatureMatrixFiberInitialHiddenKickPointScoreLinearizationRowGram
          e target fixed x a rows) u) ∂outerFeatureMatrixFiberRowMeasure n r := by
  change (∑ i, u i * ∑ j,
      (∫ rows,
        outerFeatureMatrixFiberInitialHiddenKickPointScoreLinearizationRowGram
          e target fixed x a rows i j ∂outerFeatureMatrixFiberRowMeasure n r) * u j) = _
  calc
    ∑ i, u i * ∑ j,
        (∫ rows,
          outerFeatureMatrixFiberInitialHiddenKickPointScoreLinearizationRowGram
            e target fixed x a rows i j ∂outerFeatureMatrixFiberRowMeasure n r) * u j =
        ∑ i, ∑ j, u i *
          ((∫ rows,
            outerFeatureMatrixFiberInitialHiddenKickPointScoreLinearizationRowGram
              e target fixed x a rows i j ∂outerFeatureMatrixFiberRowMeasure n r) * u j) := by
          apply Finset.sum_congr rfl
          intro i _
          rw [Finset.mul_sum]
    _ = ∑ i, ∑ j, ∫ rows,
        u i * outerFeatureMatrixFiberInitialHiddenKickPointScoreLinearizationRowGram
          e target fixed x a rows i j * u j ∂outerFeatureMatrixFiberRowMeasure n r := by
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      simp only [← integral_mul_const, ← integral_const_mul, mul_assoc]
    _ = ∫ rows, ∑ i, ∑ j,
        u i * outerFeatureMatrixFiberInitialHiddenKickPointScoreLinearizationRowGram
          e target fixed x a rows i j * u j ∂outerFeatureMatrixFiberRowMeasure n r := by
      symm
      calc
        ∫ rows, ∑ i, ∑ j,
            u i * outerFeatureMatrixFiberInitialHiddenKickPointScoreLinearizationRowGram
              e target fixed x a rows i j * u j ∂outerFeatureMatrixFiberRowMeasure n r =
            ∑ i, ∫ rows, ∑ j,
              u i * outerFeatureMatrixFiberInitialHiddenKickPointScoreLinearizationRowGram
                e target fixed x a rows i j * u j ∂outerFeatureMatrixFiberRowMeasure n r :=
          integral_finsetSum Finset.univ fun i _ ↦
            integrable_finsetSum Finset.univ fun j _ ↦
              ((hintegrable i j).const_mul (u i)).mul_const (u j)
        _ = ∑ i, ∑ j, ∫ rows,
            u i * outerFeatureMatrixFiberInitialHiddenKickPointScoreLinearizationRowGram
              e target fixed x a rows i j * u j ∂outerFeatureMatrixFiberRowMeasure n r := by
          apply Finset.sum_congr rfl
          intro i _
          exact integral_finsetSum Finset.univ fun j _ ↦
            ((hintegrable i j).const_mul (u i)).mul_const (u j)
    _ = ∫ rows, dotProduct u (Matrix.mulVec
        (outerFeatureMatrixFiberInitialHiddenKickPointScoreLinearizationRowGram
          e target fixed x a rows) u) ∂outerFeatureMatrixFiberRowMeasure n r := by
      apply integral_congr_ae
      filter_upwards with rows
      simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      ring

/-- If the literal row-Gram entries are integrable under the exact product
row law, their conditional fiber mean is positive semidefinite.  Establishing
that moment premise with the desired quantitative constants is separate. -/
theorem posSemidef_outerFeatureMatrixFiberInitialHiddenKickPointScoreLinearizationRowGramMean
    {n r : ℕ}
    (e : (Finset.univ \ initializationOuterFeatureCoordinates n r :
      Finset (InitializationCoordinate n r)) → ℝ)
    (target : ℝ → ℝ) (fixed : FixedParameters n r) (x : Fin 5 → ℝ)
    (a : Fin 5 → Fin r)
    (hintegrable : ∀ i j, Integrable (fun rows ↦
      outerFeatureMatrixFiberInitialHiddenKickPointScoreLinearizationRowGram
        e target fixed x a rows i j) (outerFeatureMatrixFiberRowMeasure n r)) :
    (outerFeatureMatrixFiberInitialHiddenKickPointScoreLinearizationRowGramMean
      e target fixed x a).PosSemidef := by
  apply Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
  · exact
      isHermitian_outerFeatureMatrixFiberInitialHiddenKickPointScoreLinearizationRowGramMean
        e target fixed x a
  · intro u
    simp only [star_trivial]
    rw [dotProduct_mulVec_outerFeatureMatrixFiberInitialHiddenKickPointScore
      e target fixed x a hintegrable u]
    apply integral_nonneg
    intro rows
    exact
      (posSemidef_outerFeatureMatrixFiberInitialHiddenKickPointScoreLinearizationRowGram
        e target fixed x a rows).dotProduct_mulVec_nonneg u

end

end MMNNTrain
