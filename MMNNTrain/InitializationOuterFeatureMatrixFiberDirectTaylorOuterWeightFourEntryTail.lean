import MMNNTrain.FiniteTwoGramEntrywiseUnion
import MMNNTrain.InitializationOuterFeatureMatrixFiberDirectTaylorOuterWeightAbsTail

/-!
The simultaneous two-by-two direct-Taylor fiber-Gram tail after row truncation.

This is finite bookkeeping only: it reuses the existing four-entry union bound
on the absolute scalar tail established for each entry.  The matrix center is
the exact truncated fiber mean, not a deterministic reference.
-/

namespace MMNNTrain

open MeasureTheory ProbabilityTheory

noncomputable section

namespace RealTrigPolynomial

/-- The literal two-by-two direct-Taylor complete-row sum matrix. -/
def outerFeatureMatrixFiberDirectTaylorRowSumMatrix {n r : ℕ}
    (e : (Finset.univ \ initializationOuterFeatureCoordinates n r :
      Finset (InitializationCoordinate n r)) → ℝ)
    (target : RealTrigPolynomial) (M : ℕ) (rows : Fin n → ℝ × (Fin r → ℝ)) :
    Matrix (Fin 2) (Fin 2) ℝ :=
  fun i j ↦ target.outerFeatureMatrixFiberDirectTaylorGramEntryRowSum e M rows i j

/-- The exact two-by-two mean matrix of the outer-weight-truncated fiber sum. -/
def outerFeatureMatrixFiberDirectTaylorOuterWeightTruncatedMeanMatrix {n r : ℕ}
    (e : (Finset.univ \ initializationOuterFeatureCoordinates n r :
      Finset (InitializationCoordinate n r)) → ℝ)
    (target : RealTrigPolynomial) (M : ℕ) (W : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  fun i j ↦ target.outerFeatureMatrixFiberDirectTaylorGramEntryTruncatedMean e M
    (outerFeatureMatrixFiberOuterWeightRowGoodSet r W) i j

/-- A uniform retained-row envelope cap gives the simultaneous four-entry
tail around the exact truncated fiber-mean matrix. -/
theorem measureReal_outerFeatureFiberDirectTaylor_fourEntryTail_of_envelope
    {n r : ℕ}
    (e : (Finset.univ \ initializationOuterFeatureCoordinates n r :
      Finset (InitializationCoordinate n r)) → ℝ)
    (target : RealTrigPolynomial) (M : ℕ) {W D ε : ℝ}
    (hW : 0 ≤ W) (hDnonneg : 0 ≤ D)
    (henvelope : ∀ i j k p, p ∈ outerFeatureMatrixFiberOuterWeightRowGoodSet r W →
      target.outerFeatureMatrixFiberDirectTaylorGramEntrySummandEnvelope e M i j k p ≤ D)
    (hε : 0 ≤ ε) :
    (outerFeatureMatrixFiberRowMeasure n r).real
      (finiteTwoGramEntryDeviationBadEvent
        (target.outerFeatureMatrixFiberDirectTaylorRowSumMatrix e M)
        (target.outerFeatureMatrixFiberDirectTaylorOuterWeightTruncatedMeanMatrix e M W) ε) ≤
      8 * outerFeatureMatrixFiberDirectTaylorOuterWeightEnvelopeTailCharge n r W D ε := by
  let q : ℝ := outerFeatureMatrixFiberDirectTaylorOuterWeightEnvelopeTailCharge n r W D ε
  have htail : ∀ i j,
      (outerFeatureMatrixFiberRowMeasure n r).real
        {rows | ε < |target.outerFeatureMatrixFiberDirectTaylorRowSumMatrix e M rows i j -
          target.outerFeatureMatrixFiberDirectTaylorOuterWeightTruncatedMeanMatrix e M W i j|} ≤
        2 * q := by
    intro i j
    simpa only [outerFeatureMatrixFiberDirectTaylorRowSumMatrix,
      outerFeatureMatrixFiberDirectTaylorOuterWeightTruncatedMeanMatrix, q] using
      measureReal_outerFeatureFiberDirectTaylor_absTail_of_envelope
        e target M i j hW hDnonneg (henvelope i j) hε
  calc
    (outerFeatureMatrixFiberRowMeasure n r).real
        (finiteTwoGramEntryDeviationBadEvent
          (target.outerFeatureMatrixFiberDirectTaylorRowSumMatrix e M)
          (target.outerFeatureMatrixFiberDirectTaylorOuterWeightTruncatedMeanMatrix e M W) ε) ≤
        4 * (2 * q) :=
      measureReal_finiteTwoGramEntryDeviationBadEvent_le_four_mul
        (outerFeatureMatrixFiberRowMeasure n r)
        (target.outerFeatureMatrixFiberDirectTaylorRowSumMatrix e M)
        (target.outerFeatureMatrixFiberDirectTaylorOuterWeightTruncatedMeanMatrix e M W)
        ε (2 * q) htail
    _ = 8 * outerFeatureMatrixFiberDirectTaylorOuterWeightEnvelopeTailCharge n r W D ε := by
      simp only [q]
      ring

end RealTrigPolynomial

end

end MMNNTrain
