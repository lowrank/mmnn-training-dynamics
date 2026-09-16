import MMNNTrain.InitializationOuterFeatureMatrixFiberDirectTaylorOuterWeightEnvelopeTail

/-!
Two-sided absolute direct-Taylor entry tails after outer-weight truncation.

This is only the two-sided union of the preceding one-sided result.  Its
purpose is to expose the exact scalar charge required by the existing
two-by-two entrywise union theorem.
-/

namespace MMNNTrain

open MeasureTheory ProbabilityTheory

noncomputable section

namespace RealTrigPolynomial

/-- The one-sided charge for a row-cap-truncated direct-Taylor entry. -/
def outerFeatureMatrixFiberDirectTaylorOuterWeightEnvelopeTailCharge
    (n r : ℕ) (W D ε : ℝ) : ℝ :=
  (∑ _k : Fin n, ∑ _l : Fin r,
    2 * Real.exp (-W ^ 2 / (2 * (outerWeightVariance r : ℝ)))) +
  Real.exp (-ε ^ 2 /
    (2 * ∑ _k : Fin n, boundedIntervalSubgaussianVariance (-D) D))

/-- The absolute direct-Taylor entry deviation from its truncated fiber mean
has twice the displayed one-sided charge. -/
theorem measureReal_outerFeatureFiberDirectTaylor_absTail_of_envelope
    {n r : ℕ}
    (e : (Finset.univ \ initializationOuterFeatureCoordinates n r :
      Finset (InitializationCoordinate n r)) → ℝ)
    (target : RealTrigPolynomial) (M : ℕ) (i j : Fin 2) {W D ε : ℝ}
    (hW : 0 ≤ W) (hDnonneg : 0 ≤ D)
    (henvelope : ∀ k p, p ∈ outerFeatureMatrixFiberOuterWeightRowGoodSet r W →
      target.outerFeatureMatrixFiberDirectTaylorGramEntrySummandEnvelope e M i j k p ≤ D)
    (hε : 0 ≤ ε) :
    (outerFeatureMatrixFiberRowMeasure n r).real
      {rows | ε < |target.outerFeatureMatrixFiberDirectTaylorGramEntryRowSum e M rows i j -
        target.outerFeatureMatrixFiberDirectTaylorGramEntryTruncatedMean e M
          (outerFeatureMatrixFiberOuterWeightRowGoodSet r W) i j|} ≤
      2 * outerFeatureMatrixFiberDirectTaylorOuterWeightEnvelopeTailCharge n r W D ε := by
  let good : Set (ℝ × (Fin r → ℝ)) := outerFeatureMatrixFiberOuterWeightRowGoodSet r W
  let q : ℝ := outerFeatureMatrixFiberDirectTaylorOuterWeightEnvelopeTailCharge n r W D ε
  let upper : Set (Fin n → ℝ × (Fin r → ℝ)) := {rows | ε ≤
    target.outerFeatureMatrixFiberDirectTaylorGramEntryRowSum e M rows i j -
      target.outerFeatureMatrixFiberDirectTaylorGramEntryTruncatedMean e M good i j}
  let lower : Set (Fin n → ℝ × (Fin r → ℝ)) := {rows |
    target.outerFeatureMatrixFiberDirectTaylorGramEntryRowSum e M rows i j -
      target.outerFeatureMatrixFiberDirectTaylorGramEntryTruncatedMean e M good i j ≤ -ε}
  let _ : ∀ k : Fin n, IsProbabilityMeasure
      ((initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).map
        (initializationOuterFeatureRowPair n r k)) := fun k ↦
    Measure.isProbabilityMeasure_map
      ((measurable_pi_apply _).prodMk
        (measurable_pi_lambda _ fun _ ↦ measurable_pi_apply _)).aemeasurable
  let _ : IsProbabilityMeasure (outerFeatureMatrixFiberRowMeasure n r) := by
    unfold outerFeatureMatrixFiberRowMeasure
    infer_instance
  have hsubset :
      {rows | ε < |target.outerFeatureMatrixFiberDirectTaylorGramEntryRowSum e M rows i j -
        target.outerFeatureMatrixFiberDirectTaylorGramEntryTruncatedMean e M good i j|} ⊆
        upper ∪ lower := by
    intro rows hrows
    change ε < |target.outerFeatureMatrixFiberDirectTaylorGramEntryRowSum e M rows i j -
      target.outerFeatureMatrixFiberDirectTaylorGramEntryTruncatedMean e M good i j| at hrows
    by_cases hnonneg : 0 ≤ target.outerFeatureMatrixFiberDirectTaylorGramEntryRowSum
        e M rows i j -
        target.outerFeatureMatrixFiberDirectTaylorGramEntryTruncatedMean e M good i j
    · left
      change ε ≤ target.outerFeatureMatrixFiberDirectTaylorGramEntryRowSum e M rows i j -
        target.outerFeatureMatrixFiberDirectTaylorGramEntryTruncatedMean e M good i j
      rw [abs_of_nonneg hnonneg] at hrows
      exact hrows.le
    · right
      change target.outerFeatureMatrixFiberDirectTaylorGramEntryRowSum e M rows i j -
        target.outerFeatureMatrixFiberDirectTaylorGramEntryTruncatedMean e M good i j ≤ -ε
      rw [abs_of_neg (lt_of_not_ge hnonneg)] at hrows
      linarith
  have hupper : (outerFeatureMatrixFiberRowMeasure n r).real upper ≤ q := by
    simpa only [upper, good, q,
      outerFeatureMatrixFiberDirectTaylorOuterWeightEnvelopeTailCharge] using
      measureReal_outerFeatureFiberDirectTaylor_upperTail_of_envelope
        e target M i j hW hDnonneg (by simpa only [good] using henvelope) hε
  have hlower : (outerFeatureMatrixFiberRowMeasure n r).real lower ≤ q := by
    simpa only [lower, good, q,
      outerFeatureMatrixFiberDirectTaylorOuterWeightEnvelopeTailCharge] using
      measureReal_outerFeatureFiberDirectTaylor_lowerTail_of_envelope
        e target M i j hW hDnonneg (by simpa only [good] using henvelope) hε
  calc
    (outerFeatureMatrixFiberRowMeasure n r).real
        {rows | ε < |target.outerFeatureMatrixFiberDirectTaylorGramEntryRowSum e M rows i j -
          target.outerFeatureMatrixFiberDirectTaylorGramEntryTruncatedMean e M good i j|} ≤
        (outerFeatureMatrixFiberRowMeasure n r).real (upper ∪ lower) :=
      measureReal_mono hsubset (measure_ne_top _ _)
    _ ≤ (outerFeatureMatrixFiberRowMeasure n r).real upper +
        (outerFeatureMatrixFiberRowMeasure n r).real lower :=
      measureReal_union_le _ _
    _ ≤ q + q := add_le_add hupper hlower
    _ = 2 * outerFeatureMatrixFiberDirectTaylorOuterWeightEnvelopeTailCharge n r W D ε := by
      simp only [q, two_mul]

end RealTrigPolynomial

end

end MMNNTrain
