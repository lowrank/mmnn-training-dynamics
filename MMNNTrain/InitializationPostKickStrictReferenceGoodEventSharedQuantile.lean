import MMNNTrain.InitializationFullEntryGaussianBudgetCalibration
import MMNNTrain.InitializationPostKickStrictReferenceGoodEventRate

/-!
Shared-quantile full-entry calibration in the literal strict-reference shell.

The finite full-entry coordinate union is charged by a named budget rather
than by its expanded Gaussian sum.  At zero cutoff the complementary tail
requires only the Taylor-tolerance scale, so no rank/degree estimate enters
this probability statement.
-/

namespace MMNNTrain

open MeasureTheory Set

noncomputable section

/-- The literal strict-reference shell at zero cutoff has a three-charge
lower probability bound with the full-entry Gaussian union replaced by its
shared quantile budget. -/
theorem generalDelta_logDegree_strictReferenceGoodEvent_lower_sharedQuantile_zeroCutoff
    (n r : ℕ) (hn : n ≠ 0) (hr : r ≠ 0)
    {entryδ δ meshD tolerance scaleA sourceD tailD : ℝ}
    (hentryδ : 0 < entryδ)
    (hentryBudget : entryδ ≤ 2 * (fullEntryGaussianCoordinateCount n r : ℝ))
    (hδ : 0 < δ) (hδone : δ ≤ 1) (hmeshD : 0 < meshD)
    (htolerance : 0 < tolerance) (hsourceD : 0 ≤ sourceD) (htailD : 0 ≤ tailD)
    (hlog : 1 < Real.log (n : ℝ))
    (hscale : tolerance ≤ (Real.log (n : ℝ)) ^ scaleA) :
    1 - (entryδ + logarithmicTailTolerance n sourceD +
      (2 * δ + logarithmicTailTolerance n tailD)) ≤
      (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).real
        (initializationPostKickStrictReferenceGoodEvent n r
          (generalDeltaStrictTailDegree n r δ meshD tolerance)
          (fullEntryGaussianTrainableThreshold n r entryδ)
          (fullEntryGaussianTrainableThreshold n r entryδ)
          (fullEntryGaussianOuterThreshold n r entryδ)
          (fullEntryGaussianTrainableThreshold n r entryδ)
          0
          (sourceOutputMarkovRadius n sourceD)
          (strictComplementMarkovRadius n scaleA tailD)) := by
  have hfullBudget := fullEntryGaussianFailureBudget_le_sharedQuantile
    n r hn hr hentryδ hentryBudget
  have hbase := generalDelta_logDegree_strictReferenceGoodEvent_lower
    (B := fullEntryGaussianTrainableThreshold n r entryδ)
    (A := fullEntryGaussianTrainableThreshold n r entryδ)
    (W := fullEntryGaussianOuterThreshold n r entryδ)
    (H := fullEntryGaussianTrainableThreshold n r entryδ) (tau := 0)
    n r hn hr
    (Real.sqrt_nonneg _) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    hδ hδone hmeshD htolerance (by norm_num) hsourceD htailD hlog
    (by simpa using htolerance.le) (by simpa using hscale)
  calc
    1 - (entryδ + logarithmicTailTolerance n sourceD +
        (2 * δ + logarithmicTailTolerance n tailD)) ≤
        1 - (fullEntryGaussianFailureBudget n r
          (fullEntryGaussianTrainableThreshold n r entryδ)
          (fullEntryGaussianTrainableThreshold n r entryδ)
          (fullEntryGaussianOuterThreshold n r entryδ)
          (fullEntryGaussianTrainableThreshold n r entryδ) +
          logarithmicTailTolerance n sourceD +
          (2 * δ + logarithmicTailTolerance n tailD)) := by
          apply sub_le_sub_left
          simpa only [add_assoc] using add_le_add_right hfullBudget
            (logarithmicTailTolerance n sourceD +
              (2 * δ + logarithmicTailTolerance n tailD))
    _ ≤ _ := hbase

end

end MMNNTrain
