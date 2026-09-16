import MMNNTrain.InitializationOuterFeatureMatrixFiberDirectTaylorOuterWeightTruncatedTail
import MMNNTrain.InitializationOuterFeatureMatrixFiberDirectTaylorSummandEnvelope

/-!
The canonical symmetric-envelope form of the direct-Taylor outer-weight tail.

All analytic information is isolated in a cap on the named nonnegative
summand envelope over retained rows.  The conclusion is the exact raw-entry
tail already established from Gaussian row truncation and Hoeffding.
-/

namespace MMNNTrain

open MeasureTheory ProbabilityTheory

noncomputable section

namespace RealTrigPolynomial

/-- A retained-row cap on the named summand envelope gives the upper raw
direct-Taylor entry tail with the canonical interval `[-D,D]`. -/
theorem measureReal_outerFeatureFiberDirectTaylor_upperTail_of_envelope
    {n r : ℕ}
    (e : (Finset.univ \ initializationOuterFeatureCoordinates n r :
      Finset (InitializationCoordinate n r)) → ℝ)
    (target : RealTrigPolynomial) (M : ℕ) (i j : Fin 2) {W D ε : ℝ}
    (hW : 0 ≤ W) (hDnonneg : 0 ≤ D)
    (henvelope : ∀ k p, p ∈ outerFeatureMatrixFiberOuterWeightRowGoodSet r W →
      target.outerFeatureMatrixFiberDirectTaylorGramEntrySummandEnvelope e M i j k p ≤ D)
    (hε : 0 ≤ ε) :
    (outerFeatureMatrixFiberRowMeasure n r).real
      {rows | ε ≤ target.outerFeatureMatrixFiberDirectTaylorGramEntryRowSum e M rows i j -
        target.outerFeatureMatrixFiberDirectTaylorGramEntryTruncatedMean e M
          (outerFeatureMatrixFiberOuterWeightRowGoodSet r W) i j} ≤
      (∑ _k : Fin n, ∑ _l : Fin r,
        2 * Real.exp (-W ^ 2 / (2 * (outerWeightVariance r : ℝ)))) +
      Real.exp (-ε ^ 2 /
        (2 * ∑ _k : Fin n, boundedIntervalSubgaussianVariance (-D) D)) := by
  exact measureReal_outerFeatureMatrixFiberDirectTaylorRowSum_sub_outerWeightTruncatedMean_ge_le
    e target M i j hW ⟨by linarith, hDnonneg⟩
    (fun k p hp ↦
      target.outerFeatureMatrixFiberDirectTaylorGramEntrySummand_mem_Icc_neg_of_envelope_le
        e M i j k p (henvelope k p hp)) hε

/-- The same retained-row cap gives the lower raw direct-Taylor entry tail
with the canonical interval `[-D,D]`. -/
theorem measureReal_outerFeatureFiberDirectTaylor_lowerTail_of_envelope
    {n r : ℕ}
    (e : (Finset.univ \ initializationOuterFeatureCoordinates n r :
      Finset (InitializationCoordinate n r)) → ℝ)
    (target : RealTrigPolynomial) (M : ℕ) (i j : Fin 2) {W D ε : ℝ}
    (hW : 0 ≤ W) (hDnonneg : 0 ≤ D)
    (henvelope : ∀ k p, p ∈ outerFeatureMatrixFiberOuterWeightRowGoodSet r W →
      target.outerFeatureMatrixFiberDirectTaylorGramEntrySummandEnvelope e M i j k p ≤ D)
    (hε : 0 ≤ ε) :
    (outerFeatureMatrixFiberRowMeasure n r).real
      {rows | target.outerFeatureMatrixFiberDirectTaylorGramEntryRowSum e M rows i j -
        target.outerFeatureMatrixFiberDirectTaylorGramEntryTruncatedMean e M
          (outerFeatureMatrixFiberOuterWeightRowGoodSet r W) i j ≤ -ε} ≤
      (∑ _k : Fin n, ∑ _l : Fin r,
        2 * Real.exp (-W ^ 2 / (2 * (outerWeightVariance r : ℝ)))) +
      Real.exp (-ε ^ 2 /
        (2 * ∑ _k : Fin n, boundedIntervalSubgaussianVariance (-D) D)) := by
  exact measureReal_outerFeatureMatrixFiberDirectTaylorRowSum_sub_outerWeightTruncatedMean_le_neg_le
    e target M i j hW ⟨by linarith, hDnonneg⟩
    (fun k p hp ↦
      target.outerFeatureMatrixFiberDirectTaylorGramEntrySummand_mem_Icc_neg_of_envelope_le
        e M i j k p (henvelope k p hp)) hε

end RealTrigPolynomial

end

end MMNNTrain
