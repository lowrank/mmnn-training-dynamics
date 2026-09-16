import MMNNTrain.InitializationOuterFeatureMatrixFiberDirectTaylorActualTruncatedBridge

/-!
The row-local truncation of the bounded target-test Gram, matched to the
existing direct-Taylor truncation.  This is a deterministic comparison layer.
-/

namespace MMNNTrain

noncomputable section

namespace RealTrigPolynomial

/-- The bounded-test summand with the same row-local indicator used for the
direct-Taylor summand. -/
def outerFeatureMatrixFiberTargetBasisTestGramEntryTruncatedSummand {n r : ℕ}
    (e : (Finset.univ \ initializationOuterFeatureCoordinates n r :
      Finset (InitializationCoordinate n r)) → ℝ)
    (target : RealTrigPolynomial) (i j : Fin 2) (k : Fin n)
    (good : Set (ℝ × (Fin r → ℝ))) (p : ℝ × (Fin r → ℝ)) : ℝ :=
  good.indicator (target.outerFeatureMatrixFiberTargetBasisTestGramEntrySummand e i j k) p

/-- The complete-row sum of the bounded-test summands with a common
row-local truncation. -/
def outerFeatureMatrixFiberTargetBasisTestGramEntryTruncatedRowSum {n r : ℕ}
    (e : (Finset.univ \ initializationOuterFeatureCoordinates n r :
      Finset (InitializationCoordinate n r)) → ℝ)
    (target : RealTrigPolynomial) (good : Set (ℝ × (Fin r → ℝ)))
    (rows : Fin n → ℝ × (Fin r → ℝ)) (i j : Fin 2) : ℝ :=
  ∑ k, target.outerFeatureMatrixFiberTargetBasisTestGramEntryTruncatedSummand
    e i j k good (rows k)

private theorem outerFeatureMatrixFiberDirectTaylorGramEntrySummandConditionalErrorCap_nonneg
    {n r : ℕ} (target : RealTrigPolynomial) (M : ℕ) {W H : ℝ}
    (hW : 0 ≤ W) (hH : 0 ≤ H) (i j : Fin 2) :
    0 ≤ target.outerFeatureMatrixFiberDirectTaylorGramEntrySummandConditionalErrorCap
      (n := n) (r := r) M W H i j := by
  have hcap (q : Fin 2) :
      0 ≤ target.outerFeatureMatrixFiberDirectTaylorCorrelationConditionalErrorCap
        (n := n) (r := r) M W H q := by
    unfold outerFeatureMatrixFiberDirectTaylorCorrelationConditionalErrorCap
    exact mul_nonneg
      (div_nonneg (entryOuterFeatureDerivativeEnvelope_nonneg n r hW hH (M + 1))
        (by positivity)) (norm_nonneg _)
  unfold outerFeatureMatrixFiberDirectTaylorGramEntrySummandConditionalErrorCap
  apply add_nonneg
  · apply mul_nonneg
    · exact mul_nonneg (abs_nonneg _) (hcap i)
    · exact add_nonneg
        (mul_nonneg (abs_nonneg _) target.centeredTargetL2BasisRepresentativeEnvelope_nonneg)
        (mul_nonneg (abs_nonneg _) (hcap j))
  · exact mul_nonneg
      (mul_nonneg (abs_nonneg _) target.centeredTargetL2BasisRepresentativeEnvelope_nonneg)
      (mul_nonneg (abs_nonneg _) (hcap j))

/-- The two matched truncated summands differ by the deterministic retained-row
cap, including on discarded rows where both summands vanish. -/
theorem abs_outerFeatureMatrixFiberDirectTaylorTruncatedSummand_sub_targetBasisTestTruncated_le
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
    (i j : Fin 2) (k : Fin n) (p : ℝ × (Fin r → ℝ)) :
    |target.outerFeatureMatrixFiberDirectTaylorGramEntryTruncatedSummand e M i j k
        (outerFeatureMatrixFiberOuterWeightRowGoodSet r W) p -
        target.outerFeatureMatrixFiberTargetBasisTestGramEntryTruncatedSummand e i j k
          (outerFeatureMatrixFiberOuterWeightRowGoodSet r W) p| ≤
      target.outerFeatureMatrixFiberDirectTaylorGramEntrySummandConditionalErrorCap
        (n := n) (r := r) M W H i j := by
  by_cases hp : p ∈ outerFeatureMatrixFiberOuterWeightRowGoodSet r W
  · rw [outerFeatureMatrixFiberDirectTaylorGramEntryTruncatedSummand,
      outerFeatureMatrixFiberTargetBasisTestGramEntryTruncatedSummand,
      Set.indicator_of_mem hp, Set.indicator_of_mem hp]
    have herror :=
      target.abs_outerFeatureMatrixFiberDirectTaylorGramEntrySummand_sub_targetBasisTest_le_error
        e M i j k p
    have hcap :=
      outerFeatureMatrixFiberDirectTaylorGramEntrySummandErrorEnvelope_le_of_environment_row_cap
        e target M hW hH hfrequency hhidden i j k p hp
    exact herror.trans hcap
  · rw [outerFeatureMatrixFiberDirectTaylorGramEntryTruncatedSummand,
      outerFeatureMatrixFiberTargetBasisTestGramEntryTruncatedSummand,
      Set.indicator_of_notMem hp, Set.indicator_of_notMem hp]
    simpa using
      outerFeatureMatrixFiberDirectTaylorGramEntrySummandConditionalErrorCap_nonneg
        target M hW hH i j

/-- The two matched truncated complete-row sums differ by the finite sum of
their deterministic retained-row comparison caps. -/
theorem abs_outerFeatureMatrixFiberDirectTaylorTruncatedRowSum_sub_targetBasisTestTruncated_le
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
    (rows : Fin n → ℝ × (Fin r → ℝ)) (i j : Fin 2) :
    |target.outerFeatureMatrixFiberDirectTaylorGramEntryTruncatedRowSum e M
        (outerFeatureMatrixFiberOuterWeightRowGoodSet r W) rows i j -
        target.outerFeatureMatrixFiberTargetBasisTestGramEntryTruncatedRowSum e
          (outerFeatureMatrixFiberOuterWeightRowGoodSet r W) rows i j| ≤
      ∑ _k : Fin n,
        target.outerFeatureMatrixFiberDirectTaylorGramEntrySummandConditionalErrorCap
          (n := n) (r := r) M W H i j := by
  unfold outerFeatureMatrixFiberDirectTaylorGramEntryTruncatedRowSum
    outerFeatureMatrixFiberTargetBasisTestGramEntryTruncatedRowSum
  rw [← Finset.sum_sub_distrib]
  calc
    |∑ k, (target.outerFeatureMatrixFiberDirectTaylorGramEntryTruncatedSummand e M i j k
        (outerFeatureMatrixFiberOuterWeightRowGoodSet r W) (rows k) -
        target.outerFeatureMatrixFiberTargetBasisTestGramEntryTruncatedSummand e i j k
          (outerFeatureMatrixFiberOuterWeightRowGoodSet r W) (rows k))| ≤
        ∑ k, |target.outerFeatureMatrixFiberDirectTaylorGramEntryTruncatedSummand e M i j k
          (outerFeatureMatrixFiberOuterWeightRowGoodSet r W) (rows k) -
          target.outerFeatureMatrixFiberTargetBasisTestGramEntryTruncatedSummand e i j k
            (outerFeatureMatrixFiberOuterWeightRowGoodSet r W) (rows k)| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _k : Fin n,
        target.outerFeatureMatrixFiberDirectTaylorGramEntrySummandConditionalErrorCap
          (n := n) (r := r) M W H i j := by
      apply Finset.sum_le_sum
      intro k _
      have hrow :=
        abs_outerFeatureMatrixFiberDirectTaylorTruncatedSummand_sub_targetBasisTestTruncated_le
          e target M hW hH hfrequency hhidden i j k (rows k)
      exact hrow

end RealTrigPolynomial

end

end MMNNTrain
