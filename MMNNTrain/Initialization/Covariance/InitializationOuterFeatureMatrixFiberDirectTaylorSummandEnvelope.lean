import MMNNTrain.Initialization.Covariance.InitializationOuterFeatureMatrixFiberDirectTaylorCorrelationEnvelope
import MMNNTrain.Initialization.Covariance.InitializationOuterFeatureMatrixFiberDirectTaylorHoeffding

/-!
The direct-Taylor complete-row Gram-summand envelope.

This packages the two already proved correlation envelopes with the exact
source normalization.  A future common-environment estimate need only cap
this one nonnegative quantity on retained outer-weight rows.
-/

namespace MMNNTrain

open MeasureTheory

noncomputable section

namespace RealTrigPolynomial

/-- The explicit nonnegative envelope for one literal direct-Taylor Gram
summand on the complete outer-row fiber. -/
def outerFeatureMatrixFiberDirectTaylorGramEntrySummandEnvelope {n r : ℕ}
    (e : (Finset.univ \ initializationOuterFeatureCoordinates n r :
      Finset (InitializationCoordinate n r)) → ℝ)
    (target : RealTrigPolynomial) (M : ℕ) (i j : Fin 2) (k : Fin n)
    (p : ℝ × (Fin r → ℝ)) : ℝ :=
  (|(Real.sqrt (n : ℝ))⁻¹| *
      target.outerFeatureMatrixFiberDirectTaylorCorrelationEnvelope e M i k p) *
    (|(Real.sqrt (n : ℝ))⁻¹| *
      target.outerFeatureMatrixFiberDirectTaylorCorrelationEnvelope e M j k p)

/-- A direct-Taylor correlation envelope is nonnegative. -/
theorem outerFeatureMatrixFiberDirectTaylorCorrelationEnvelope_nonneg
    {n r : ℕ}
    (e : (Finset.univ \ initializationOuterFeatureCoordinates n r :
      Finset (InitializationCoordinate n r)) → ℝ)
    (target : RealTrigPolynomial) (M : ℕ) (i : Fin 2) (k : Fin n)
    (p : ℝ × (Fin r → ℝ)) :
    0 ≤ target.outerFeatureMatrixFiberDirectTaylorCorrelationEnvelope e M i k p := by
  unfold outerFeatureMatrixFiberDirectTaylorCorrelationEnvelope
  apply mul_nonneg
  · apply add_nonneg
    · exact zero_le_one
    · exact div_nonneg
        (outerFeatureDerivativeEnvelope_nonneg _ _ _ _) (by positivity)
  · exact norm_nonneg _

/-- The literal direct-Taylor Gram summand is bounded in absolute value by
the product of its two correlation envelopes. -/
theorem abs_outerFeatureMatrixFiberDirectTaylorGramEntrySummand_le_envelope
    {n r : ℕ}
    (e : (Finset.univ \ initializationOuterFeatureCoordinates n r :
      Finset (InitializationCoordinate n r)) → ℝ)
    (target : RealTrigPolynomial) (M : ℕ) (i j : Fin 2) (k : Fin n)
    (p : ℝ × (Fin r → ℝ)) :
    |target.outerFeatureMatrixFiberDirectTaylorGramEntrySummand e M i j k p| ≤
      target.outerFeatureMatrixFiberDirectTaylorGramEntrySummandEnvelope e M i j k p := by
  unfold outerFeatureMatrixFiberDirectTaylorGramEntrySummand
  unfold outerFeatureMatrixFiberDirectTaylorGramEntrySummandEnvelope
  rw [abs_mul, abs_mul, abs_mul]
  apply mul_le_mul
  · exact mul_le_mul_of_nonneg_left
      (abs_outerFeatureMatrixFiberDirectTaylorCorrelation_le_envelope e target M i k p)
      (abs_nonneg _)
  · exact mul_le_mul_of_nonneg_left
      (abs_outerFeatureMatrixFiberDirectTaylorCorrelation_le_envelope e target M j k p)
      (abs_nonneg _)
  · exact mul_nonneg (abs_nonneg _) (abs_nonneg _)
  · exact mul_nonneg (abs_nonneg _)
      (outerFeatureMatrixFiberDirectTaylorCorrelationEnvelope_nonneg e target M i k p)

/-- Any cap on the named summand envelope gives the exact symmetric interval
needed by the row-truncated Hoeffding theorem. -/
theorem outerFeatureMatrixFiberDirectTaylorGramEntrySummand_mem_Icc_neg_of_envelope_le
    {n r : ℕ}
    (e : (Finset.univ \ initializationOuterFeatureCoordinates n r :
      Finset (InitializationCoordinate n r)) → ℝ)
    (target : RealTrigPolynomial) (M : ℕ) (i j : Fin 2) (k : Fin n)
    (p : ℝ × (Fin r → ℝ)) {D : ℝ}
    (hD : target.outerFeatureMatrixFiberDirectTaylorGramEntrySummandEnvelope
      e M i j k p ≤ D) :
    target.outerFeatureMatrixFiberDirectTaylorGramEntrySummand e M i j k p ∈
      Set.Icc (-D) D := by
  exact abs_le.mp
    ((abs_outerFeatureMatrixFiberDirectTaylorGramEntrySummand_le_envelope
      e target M i j k p).trans hD)

end RealTrigPolynomial

end

end MMNNTrain
