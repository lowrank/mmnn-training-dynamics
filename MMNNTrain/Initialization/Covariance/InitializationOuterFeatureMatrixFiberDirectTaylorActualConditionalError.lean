import MMNNTrain.Initialization.Covariance.InitializationOuterFeatureMatrixFiberDirectTaylorActualRowComparison

/-!
Conditional retained-row caps for the Taylor-to-bounded-test comparison.
These are deterministic statements under the existing environment and row
hypotheses; no event probability or mean interchange is asserted.
-/

namespace MMNNTrain

noncomputable section

namespace RealTrigPolynomial

/-- The retained-row deterministic cap for one direct-Taylor correlation
error. -/
def outerFeatureMatrixFiberDirectTaylorCorrelationConditionalErrorCap {n r : ℕ}
    (target : RealTrigPolynomial) (M : ℕ) (W H : ℝ) (i : Fin 2) : ℝ :=
  (entryOuterFeatureDerivativeEnvelope n r W H (M + 1) / M.factorial) *
    ‖target.centeredTargetL2Basis i‖

/-- The retained-row deterministic cap for one direct-Taylor Gram-summand
comparison error. -/
def outerFeatureMatrixFiberDirectTaylorGramEntrySummandConditionalErrorCap
    {n r : ℕ} (target : RealTrigPolynomial) (M : ℕ) (W H : ℝ)
    (i j : Fin 2) : ℝ :=
  (|(Real.sqrt (n : ℝ))⁻¹| *
    target.outerFeatureMatrixFiberDirectTaylorCorrelationConditionalErrorCap
      (n := n) (r := r) M W H i) *
    (|(Real.sqrt (n : ℝ))⁻¹| * target.centeredTargetL2BasisRepresentativeEnvelope +
      |(Real.sqrt (n : ℝ))⁻¹| *
        target.outerFeatureMatrixFiberDirectTaylorCorrelationConditionalErrorCap
          (n := n) (r := r) M W H j) +
  (|(Real.sqrt (n : ℝ))⁻¹| * target.centeredTargetL2BasisRepresentativeEnvelope) *
    (|(Real.sqrt (n : ℝ))⁻¹| *
      target.outerFeatureMatrixFiberDirectTaylorCorrelationConditionalErrorCap
        (n := n) (r := r) M W H j)

/-- The named one-row Taylor comparison error is bounded by its deterministic
retained-row cap. -/
theorem outerFeatureMatrixFiberDirectTaylorGramEntrySummandErrorEnvelope_le_of_environment_row_cap
    {n r : ℕ}
    (e : (Finset.univ \ initializationOuterFeatureCoordinates n r :
      Finset (InitializationCoordinate n r)) → ℝ)
    (target : RealTrigPolynomial) (M : ℕ) {W H : ℝ}
    (hW : 0 ≤ W) (hH : 0 ≤ H)
    (hfrequency : ∀ a : Fin n,
      |e ⟨.innerFrequency a, by
        simp [initializationOuterFeatureCoordinates, initializationOuterBiasCoordinates,
          initializationOuterWeightCoordinates]⟩| ≤ 1)
    (hhidden : ∀ a : Fin r, ∀ b : Fin n,
      |e ⟨.hiddenWeight a b, by
        simp [initializationOuterFeatureCoordinates, initializationOuterBiasCoordinates,
          initializationOuterWeightCoordinates]⟩| ≤ H)
    (i j : Fin 2) (k : Fin n) (p : ℝ × (Fin r → ℝ))
    (hp : p ∈ outerFeatureMatrixFiberOuterWeightRowGoodSet r W) :
    target.outerFeatureMatrixFiberDirectTaylorGramEntrySummandErrorEnvelope e M i j k p ≤
      target.outerFeatureMatrixFiberDirectTaylorGramEntrySummandConditionalErrorCap
        (n := n) (r := r) M W H i j := by
  have hi : target.outerFeatureMatrixFiberDirectTaylorCorrelationErrorEnvelope e M i k p ≤
      target.outerFeatureMatrixFiberDirectTaylorCorrelationConditionalErrorCap
        (n := n) (r := r) M W H i := by
    simpa only [outerFeatureMatrixFiberDirectTaylorCorrelationConditionalErrorCap] using
      target.outerFeatureMatrixFiberDirectTaylorCorrelationErrorEnvelope_le_of_environment_row_cap
        e M hW hH hfrequency hhidden i k p hp
  have hj : target.outerFeatureMatrixFiberDirectTaylorCorrelationErrorEnvelope e M j k p ≤
      target.outerFeatureMatrixFiberDirectTaylorCorrelationConditionalErrorCap
        (n := n) (r := r) M W H j := by
    simpa only [outerFeatureMatrixFiberDirectTaylorCorrelationConditionalErrorCap] using
      target.outerFeatureMatrixFiberDirectTaylorCorrelationErrorEnvelope_le_of_environment_row_cap
        e M hW hH hfrequency hhidden j k p hp
  have hcapI : 0 ≤ target.outerFeatureMatrixFiberDirectTaylorCorrelationConditionalErrorCap
      (n := n) (r := r) M W H i := by
    unfold outerFeatureMatrixFiberDirectTaylorCorrelationConditionalErrorCap
    exact mul_nonneg
      (div_nonneg (entryOuterFeatureDerivativeEnvelope_nonneg n r hW hH (M + 1))
        (by positivity)) (norm_nonneg _)
  have herrorJ : 0 ≤ target.outerFeatureMatrixFiberDirectTaylorCorrelationErrorEnvelope
      e M j k p :=
    target.outerFeatureMatrixFiberDirectTaylorCorrelationErrorEnvelope_nonneg e M j k p
  unfold outerFeatureMatrixFiberDirectTaylorGramEntrySummandErrorEnvelope
    outerFeatureMatrixFiberDirectTaylorGramEntrySummandConditionalErrorCap
  apply add_le_add
  · apply mul_le_mul
    · exact mul_le_mul_of_nonneg_left hi (abs_nonneg _)
    · apply add_le_add_right
      exact mul_le_mul_of_nonneg_left hj (abs_nonneg _)
    · exact add_nonneg
        (mul_nonneg (abs_nonneg _) target.centeredTargetL2BasisRepresentativeEnvelope_nonneg)
        (mul_nonneg (abs_nonneg _) herrorJ)
    · exact mul_nonneg (abs_nonneg _) hcapI
  · apply mul_le_mul_of_nonneg_left
    · exact mul_le_mul_of_nonneg_left hj (abs_nonneg _)
    · exact mul_nonneg (abs_nonneg _) target.centeredTargetL2BasisRepresentativeEnvelope_nonneg

/-- If every complete outer row is retained, the finite Taylor-to-bounded-test
row-sum error is bounded by the finite sum of deterministic row caps. -/
theorem abs_outerFeatureMatrixFiberDirectTaylorGramEntryRowSum_sub_targetBasisTest_le_of_rows_good
    {n r : ℕ}
    (e : (Finset.univ \ initializationOuterFeatureCoordinates n r :
      Finset (InitializationCoordinate n r)) → ℝ)
    (target : RealTrigPolynomial) (M : ℕ) {W H : ℝ}
    (hW : 0 ≤ W) (hH : 0 ≤ H)
    (hfrequency : ∀ a : Fin n,
      |e ⟨.innerFrequency a, by
        simp [initializationOuterFeatureCoordinates, initializationOuterBiasCoordinates,
          initializationOuterWeightCoordinates]⟩| ≤ 1)
    (hhidden : ∀ a : Fin r, ∀ b : Fin n,
      |e ⟨.hiddenWeight a b, by
        simp [initializationOuterFeatureCoordinates, initializationOuterBiasCoordinates,
          initializationOuterWeightCoordinates]⟩| ≤ H)
    (rows : Fin n → ℝ × (Fin r → ℝ)) (i j : Fin 2)
    (hrows : ∀ k, rows k ∈ outerFeatureMatrixFiberOuterWeightRowGoodSet r W) :
    |target.outerFeatureMatrixFiberDirectTaylorGramEntryRowSum e M rows i j -
        target.outerFeatureMatrixFiberTargetBasisTestGramEntryRowSum e rows i j| ≤
      ∑ _k : Fin n,
        target.outerFeatureMatrixFiberDirectTaylorGramEntrySummandConditionalErrorCap
          (n := n) (r := r) M W H i j := by
  calc
    |target.outerFeatureMatrixFiberDirectTaylorGramEntryRowSum e M rows i j -
        target.outerFeatureMatrixFiberTargetBasisTestGramEntryRowSum e rows i j| ≤
        ∑ k, target.outerFeatureMatrixFiberDirectTaylorGramEntrySummandErrorEnvelope
          e M i j k (rows k) :=
      abs_outerFeatureMatrixFiberDirectTaylorGramEntryRowSum_sub_targetBasisTest_le
        e target M rows i j
    _ ≤ ∑ _k : Fin n,
        target.outerFeatureMatrixFiberDirectTaylorGramEntrySummandConditionalErrorCap
          (n := n) (r := r) M W H i j := by
      apply Finset.sum_le_sum
      intro k _
      exact
        outerFeatureMatrixFiberDirectTaylorGramEntrySummandErrorEnvelope_le_of_environment_row_cap
          e target M hW hH hfrequency hhidden i j k (rows k) (hrows k)

end RealTrigPolynomial

end

end MMNNTrain
