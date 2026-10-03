import MMNNTrain.Initialization.Covariance.InitializationOuterFeatureMatrixFiberDirectTaylorActualGramComparison

/-!
The finite-row direct-Taylor versus bounded-test Gram comparison.  It only
sums the deterministic one-row errors; no product-measure integration or
truncation is used here.
-/

namespace MMNNTrain

noncomputable section

namespace RealTrigPolynomial

/-- The explicit error budget for one direct-Taylor Gram summand. -/
def outerFeatureMatrixFiberDirectTaylorGramEntrySummandErrorEnvelope {n r : ℕ}
    (e : (Finset.univ \ initializationOuterFeatureCoordinates n r :
      Finset (InitializationCoordinate n r)) → ℝ)
    (target : RealTrigPolynomial) (M : ℕ) (i j : Fin 2) (k : Fin n)
    (p : ℝ × (Fin r → ℝ)) : ℝ :=
  (|(Real.sqrt (n : ℝ))⁻¹| *
    target.outerFeatureMatrixFiberDirectTaylorCorrelationErrorEnvelope e M i k p) *
    (|(Real.sqrt (n : ℝ))⁻¹| * target.centeredTargetL2BasisRepresentativeEnvelope +
      |(Real.sqrt (n : ℝ))⁻¹| *
        target.outerFeatureMatrixFiberDirectTaylorCorrelationErrorEnvelope e M j k p) +
  (|(Real.sqrt (n : ℝ))⁻¹| * target.centeredTargetL2BasisRepresentativeEnvelope) *
    (|(Real.sqrt (n : ℝ))⁻¹| *
      target.outerFeatureMatrixFiberDirectTaylorCorrelationErrorEnvelope e M j k p)

/-- The one-summand direct-Taylor comparison has its named error bound. -/
theorem abs_outerFeatureMatrixFiberDirectTaylorGramEntrySummand_sub_targetBasisTest_le_error
    {n r : ℕ}
    (e : (Finset.univ \ initializationOuterFeatureCoordinates n r :
      Finset (InitializationCoordinate n r)) → ℝ)
    (target : RealTrigPolynomial) (M : ℕ) (i j : Fin 2) (k : Fin n)
    (p : ℝ × (Fin r → ℝ)) :
    |target.outerFeatureMatrixFiberDirectTaylorGramEntrySummand e M i j k p -
        target.outerFeatureMatrixFiberTargetBasisTestGramEntrySummand e i j k p| ≤
      target.outerFeatureMatrixFiberDirectTaylorGramEntrySummandErrorEnvelope e M i j k p := by
  simpa only [outerFeatureMatrixFiberDirectTaylorGramEntrySummandErrorEnvelope] using
    target.abs_outerFeatureMatrixFiberDirectTaylorGramEntrySummand_sub_targetBasisTest_le
      e M i j k p

/-- The finite-row bounded source-test Gram entry. -/
def outerFeatureMatrixFiberTargetBasisTestGramEntryRowSum {n r : ℕ}
    (e : (Finset.univ \ initializationOuterFeatureCoordinates n r :
      Finset (InitializationCoordinate n r)) → ℝ)
    (target : RealTrigPolynomial) (rows : Fin n → ℝ × (Fin r → ℝ))
    (i j : Fin 2) : ℝ :=
  ∑ k, target.outerFeatureMatrixFiberTargetBasisTestGramEntrySummand e i j k (rows k)

/-- The complete direct-Taylor row sum differs from the bounded-test row sum
by at most the finite sum of the named one-row error budgets. -/
theorem abs_outerFeatureMatrixFiberDirectTaylorGramEntryRowSum_sub_targetBasisTest_le
    {n r : ℕ}
    (e : (Finset.univ \ initializationOuterFeatureCoordinates n r :
      Finset (InitializationCoordinate n r)) → ℝ)
    (target : RealTrigPolynomial) (M : ℕ) (rows : Fin n → ℝ × (Fin r → ℝ))
    (i j : Fin 2) :
    |target.outerFeatureMatrixFiberDirectTaylorGramEntryRowSum e M rows i j -
        target.outerFeatureMatrixFiberTargetBasisTestGramEntryRowSum e rows i j| ≤
      ∑ k, target.outerFeatureMatrixFiberDirectTaylorGramEntrySummandErrorEnvelope
        e M i j k (rows k) := by
  unfold outerFeatureMatrixFiberDirectTaylorGramEntryRowSum
    outerFeatureMatrixFiberTargetBasisTestGramEntryRowSum
  rw [← Finset.sum_sub_distrib]
  calc
    |∑ k, (target.outerFeatureMatrixFiberDirectTaylorGramEntrySummand e M i j k (rows k) -
        target.outerFeatureMatrixFiberTargetBasisTestGramEntrySummand e i j k (rows k))| ≤
        ∑ k, |target.outerFeatureMatrixFiberDirectTaylorGramEntrySummand e M i j k (rows k) -
          target.outerFeatureMatrixFiberTargetBasisTestGramEntrySummand e i j k (rows k)| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ k, target.outerFeatureMatrixFiberDirectTaylorGramEntrySummandErrorEnvelope
        e M i j k (rows k) := by
      apply Finset.sum_le_sum
      intro k _
      exact abs_outerFeatureMatrixFiberDirectTaylorGramEntrySummand_sub_targetBasisTest_le_error
        e target M i j k (rows k)

end RealTrigPolynomial

end

end MMNNTrain
