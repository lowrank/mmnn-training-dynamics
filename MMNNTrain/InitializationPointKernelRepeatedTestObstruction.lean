import MMNNTrain.InitializationPointKernelFiberRowContinuity

/-!
# Repeated tests obstruct a five-direction point-score determinant

The point-score determinant interface permits arbitrary test locations and
output-coordinate selectors. If two tests coincide in both parameters, the
corresponding rows are equal. Thus a positive determinant floor requires at
least five distinct location-coordinate pairs.
-/

namespace MMNNTrain

open MeasureTheory ProbabilityTheory

noncomputable section

/-- Two identical location-coordinate tests force every complete-row point
score Gram determinant to vanish. -/
theorem outerFeatureMatrixFiberPointScoreRowGram_det_eq_zero_of_repeatedTest
    {n r : ℕ}
    (e : (Finset.univ \ initializationOuterFeatureCoordinates n r :
      Finset (InitializationCoordinate n r)) → ℝ)
    (target : ℝ → ℝ) (fixed : FixedParameters n r)
    (x : Fin 5 → ℝ) (a : Fin 5 → Fin r)
    (hx : x 0 = x 1) (ha : a 0 = a 1)
    (rows : Fin n → ℝ × (Fin r → ℝ)) :
    (outerFeatureMatrixFiberInitialHiddenKickPointScoreLinearizationRowGram
      e target fixed x a rows).det = 0 := by
  let M := outerFeatureMatrixFiberInitialHiddenKickPointScoreLinearizationMatrix
    e target fixed x a rows
  have hrow : M 0 = M 1 := by
    funext k
    change (Real.sqrt (n : ℝ))⁻¹ *
      outerFeatureMatrixFiberInitialHiddenKickPointScoreLinearCoefficient
        e target fixed (x 0) (a 0) k (rows k) =
      (Real.sqrt (n : ℝ))⁻¹ *
      outerFeatureMatrixFiberInitialHiddenKickPointScoreLinearCoefficient
        e target fixed (x 1) (a 1) k (rows k)
    rw [hx, ha]
  apply Matrix.det_zero_of_row_eq (show (0 : Fin 5) ≠ 1 by decide)
  funext j
  change (M * M.transpose) 0 j = (M * M.transpose) 1 j
  simp only [Matrix.mul_apply, hrow]

/-- Repeated location-coordinate tests also make the exact truncated fiber
mean singular, regardless of the common environment or truncation level. -/
theorem outerFeatureMatrixFiberPointScoreTruncatedMeanMatrix_det_eq_zero_of_repeatedTest
    {n r : ℕ}
    (e : (Finset.univ \ initializationOuterFeatureCoordinates n r :
      Finset (InitializationCoordinate n r)) → ℝ)
    (target : ℝ → ℝ) (fixed : FixedParameters n r)
    (x : Fin 5 → ℝ) (a : Fin 5 → Fin r) (W : ℝ)
    (hx : x 0 = x 1) (ha : a 0 = a 1) :
    (outerFeatureMatrixFiberPointScoreTruncatedMeanMatrix
      e target fixed x a W).det = 0 := by
  apply Matrix.det_zero_of_row_eq (show (0 : Fin 5) ≠ 1 by decide)
  funext j
  change outerFeatureMatrixFiberPointScoreGramEntryOuterWeightTruncatedMean
      e target fixed x a W 0 j =
    outerFeatureMatrixFiberPointScoreGramEntryOuterWeightTruncatedMean
      e target fixed x a W 1 j
  simp only [outerFeatureMatrixFiberPointScoreGramEntryOuterWeightTruncatedMean]
  congr 1
  funext rows
  simp only [outerFeatureMatrixFiberPointScoreGramEntryOuterWeightTruncatedRowSum]
  apply Finset.sum_congr rfl
  intro k _
  have hfun :
      outerFeatureMatrixFiberPointScoreGramEntrySummand e target fixed x a 0 j k =
        outerFeatureMatrixFiberPointScoreGramEntrySummand e target fixed x a 1 j k := by
    funext p
    unfold outerFeatureMatrixFiberPointScoreGramEntrySummand
      outerFeatureMatrixFiberInitialHiddenKickPointScoreLinearizationMatrix
    rw [hx, ha]
  unfold outerFeatureMatrixFiberPointScoreGramEntryOuterWeightTruncatedSummand
  rw [hfun]

/-- Hence the selected-mean determinant event is empty at every strictly
positive threshold when two point tests are duplicated. -/
theorem selectedPointScoreTruncatedMeanDeterminantEvent_eq_empty_of_repeatedTest
    {n r : ℕ} (target : ℝ → ℝ) (x : Fin 5 → ℝ) (a : Fin 5 → Fin r)
    (W delta : ℝ) (hdelta : 0 < delta)
    (hx : x 0 = x 1) (ha : a 0 = a 1) :
    selectedPointScoreTruncatedMeanDeterminantEvent
      (n := n) (r := r) target x a W delta = ∅ := by
  ext e
  simp only [selectedPointScoreTruncatedMeanDeterminantEvent,
    Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
  rw [outerFeatureMatrixFiberPointScoreTruncatedMeanMatrix_det_eq_zero_of_repeatedTest
    e target (pointKernelExposedFixed e) x a W hx ha]
  exact not_le.mpr hdelta

#print axioms outerFeatureMatrixFiberPointScoreRowGram_det_eq_zero_of_repeatedTest
#print axioms outerFeatureMatrixFiberPointScoreTruncatedMeanMatrix_det_eq_zero_of_repeatedTest
#print axioms selectedPointScoreTruncatedMeanDeterminantEvent_eq_empty_of_repeatedTest

end

end MMNNTrain
