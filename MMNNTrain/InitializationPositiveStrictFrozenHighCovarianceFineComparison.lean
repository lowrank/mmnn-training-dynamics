import MMNNTrain.InitializationPositiveStrictLocalizedFineScheduledLedger
import MMNNTrain.InitializationPostKickStrictScoreCovariance

/-!
# Actual versus frozen-high covariance on the positive-cutoff fine event

The fine event controls the strict-high source directly by its finite-rank
Gaussian radius. This avoids the cubic full-source radius in the covariance
comparison. The remaining scalar comparison with a ridge parameter is kept
separate from this deterministic, samplewise estimate.
-/

namespace MMNNTrain

open MeasureTheory Set

noncomputable section

/-- On the literal positive-cutoff scheduled event, the actual/frozen-high
covariance discrepancy uses the finite-rank high-source radius and the
renewal-scale complement radius. -/
theorem positiveStrictLocalizedFineScheduledGoodEvent_actual_sub_frozenHigh_covariance_le
    (target : RealTrigPolynomial) (Dnet : ℕ) (R D : ℝ)
    {n : ℕ} (hn : n ≠ 0)
    {z : InitializationCoordinate n (logarithmicHiddenRank R n) → ℝ}
    (hz : z ∈ positiveStrictLocalizedFineScheduledGoodEvent target Dnet R D n) :
    let r := logarithmicHiddenRank R n
    let q := logarithmicTailTolerance n (D + 5)
    let delta := q / 4
    let M := generalDeltaStrictTailDegree n r delta 1 (1 / (n : ℝ) ^ 20)
    let tau := renewalScalePositiveStrictCutoff n r M
    let expansion := (Real.log (n : ℝ)) ^ (manuscriptLambdaExponent (D + 4) 1 1)
    let B := fullEntryGaussianTrainableThreshold n r q
    let W := fullEntryGaussianOuterThreshold n r q
    let highRadius := initializationStrictHighFiniteRankGaussianSourceRadius r M W delta
    let complementRadius := (n : ℝ) ^ (-(1 : ℝ) / 10)
    ‖initializationPostFirstKickOutputFeatureCovariance target (etaKick n r expansion) z -
      initializationPostFirstKickStrictFrozenHighOutputFeatureCovariance target
        (etaKick n r expansion) (nonAmplitudeEnvironmentTuple n r z)
        (initializationActualStrictEnvironmentHigh (n := n) (r := r) M tau z).2‖ ≤
      2 * (((r : ℝ) * W) * (Real.sqrt (r : ℝ) * |expansion| *
        (2 * complementRadius *
          (B + target.coefficientSum + 2 * highRadius + complementRadius)))) := by
  dsimp only
  let r := logarithmicHiddenRank R n
  let q := logarithmicTailTolerance n (D + 5)
  let delta := q / 4
  let M := generalDeltaStrictTailDegree n r delta 1 (1 / (n : ℝ) ^ 20)
  let tau := renewalScalePositiveStrictCutoff n r M
  let expansion := (Real.log (n : ℝ)) ^ (manuscriptLambdaExponent (D + 4) 1 1)
  let B := fullEntryGaussianTrainableThreshold n r q
  let W := fullEntryGaussianOuterThreshold n r q
  let highRadius := initializationStrictHighFiniteRankGaussianSourceRadius r M W delta
  let complementRadius := (n : ℝ) ^ (-(1 : ℝ) / 10)
  have hparts : z ∈ initializationPostKickStrictProjectionChordDistanceGoodEvent
      n r M B B W B tau highRadius complementRadius := by
    exact hz.1.2.1
  have hentry : z ∈ fullEntryEvent n r B B W B := hparts.1.1
  have hhigh : ‖sourceInitialAmplitudeL2HilbertEuclideanContinuousLinearMap
      (nonAmplitudeEnvironmentTuple n r z)
      (initializationActualStrictEnvironmentHigh (n := n) (r := r) M tau z).2‖ ≤
      highRadius := by
    have h := hparts.1.2
    change ¬ highRadius ≤ _ at h
    exact le_of_lt (lt_of_not_ge h)
  have hcomplement : ‖sourceInitialAmplitudeL2HilbertEuclideanContinuousLinearMap
      (nonAmplitudeEnvironmentTuple n r z)
      (initializationActualStrictComplement (n := n) (r := r) M tau z)‖ ≤
      complementRadius := by
    have h := hparts.2
    change ¬ complementRadius ≤ _ at h
    exact le_of_lt (lt_of_not_ge h)
  have hresidual : ‖initialResidualOffsetL2 (nonAmplitudeEnvironmentTuple n r z)
      target.eval target.continuous_eval‖ ≤ B + target.coefficientSum :=
    target.norm_initialResidualOffsetL2_le_fullEntry B B W B z hentry
  have hrow : ∀ k : Fin n,
      ∑ i, |(decodeInitialization z).1.outerWeight k i| ≤ (r : ℝ) * W :=
    fun k ↦ fullEntryEvent_decoded_outerWeight_row_sum_le B B W B z hentry k
  exact initializationPostKickCovariance_etaKick_sub_frozenHigh_le_of_sourceL2_bounds
    target hn tau expansion z (B + target.coefficientSum) highRadius complementRadius
      ((r : ℝ) * W) hresidual hhigh hcomplement
      (mul_nonneg (Nat.cast_nonneg _) (Real.sqrt_nonneg _)) hrow

#print axioms positiveStrictLocalizedFineScheduledGoodEvent_actual_sub_frozenHigh_covariance_le

end

end MMNNTrain
