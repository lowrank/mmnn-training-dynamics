import MMNNTrain.InitializationPositiveStrictFrozenHighCovarianceFineComparison
import MMNNTrain.InitializationPostKickStrictReferenceCandidateHilbertSchmidtBound

/-!
# Frozen-high reference installed on the fine positive-cutoff event

The fine scheduled event supplies an actual covariance comparison with its
finite-rank high-source radius. Joint measurability and the inverse-ridge
effective-dimension bound are already available for the literal candidate.
-/

namespace MMNNTrain

open MeasureTheory

noncomputable section

/-- The literal frozen-high candidate is a strict reference on the fine
positive-cutoff scheduled event, with a covariance error that uses the
finite-rank high-source radius rather than the full-source cubic cap. -/
noncomputable def positiveStrictLocalizedFineScheduledReferenceCondition
    (target : RealTrigPolynomial) (Dnet : ℕ) (R D : ℝ)
    (n : ℕ) (hn : n ≠ 0) (mu : ℝ) (hmu : 0 < mu) :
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
    InitializationPostFirstKickStrictReferenceCondition target (etaKick n r expansion)
      M tau mu hmu (positiveStrictLocalizedFineScheduledGoodEvent target Dnet R D n)
      mu⁻¹
      (2 * (((r : ℝ) * W) * (Real.sqrt (r : ℝ) * |expansion| *
        (2 * complementRadius *
          (B + target.coefficientSum + 2 * highRadius + complementRadius))))) := by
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
  apply initializationPostFirstKickStrictReferenceConditionOfCandidate
    target hn (etaKick n r expansion) M tau mu hmu
      (positiveStrictLocalizedFineScheduledGoodEvent target Dnet R D n) mu⁻¹
      (2 * (((r : ℝ) * W) * (Real.sqrt (r : ℝ) * |expansion| *
        (2 * complementRadius *
          (B + target.coefficientSum + 2 * highRadius + complementRadius)))))
  · intro u
    exact measurable_initializationPostFirstKickStrictReferenceCandidateFeatureMap_apply
      target (etaKick n r expansion) u
  · intro z hz
    have hmap (A : Matrix (Fin n) (Fin n) ℝ)
        (xi : InitialAmplitudeEuclideanSpace n) :
        Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) A xi = A.toEuclideanLin xi :=
      congrArg (fun T : InitialAmplitudeEuclideanSpace n →ₗ[ℝ]
        InitialAmplitudeEuclideanSpace n ↦ T xi)
        (Matrix.coe_toEuclideanCLM_eq_toEuclideanLin A)
    simpa only [r, q, delta, M, tau, expansion, B, W, highRadius,
      complementRadius, initializationActualStrictEnvironmentHigh,
      sourceActualCompressionStrictProjectedAmplitudePair, ContinuousLinearMap.comp_apply,
      hmap]
      using positiveStrictLocalizedFineScheduledGoodEvent_actual_sub_frozenHigh_covariance_le
        target Dnet R D hn hz
  · intro e high
    exact initializationPostFirstKickStrictReferenceCandidate_effectiveDimension_le_inv
      target hn (etaKick n r expansion) mu hmu e high

/-- The fine-event reference is definitionally the literal frozen-high
candidate, with no abstract feature-map choice. -/
theorem positiveStrictLocalizedFineScheduledReferenceCondition_referenceFeatureMap
    (target : RealTrigPolynomial) (Dnet : ℕ) (R D : ℝ)
    (n : ℕ) (hn : n ≠ 0) (mu : ℝ) (hmu : 0 < mu) :
    (positiveStrictLocalizedFineScheduledReferenceCondition
      target Dnet R D n hn mu hmu).referenceFeatureMap =
      initializationPostFirstKickStrictReferenceCandidateFeatureMap
        target (etaKick n (logarithmicHiddenRank R n)
          ((Real.log (n : ℝ)) ^ (manuscriptLambdaExponent (D + 4) 1 1))) := by
  rfl

#print axioms positiveStrictLocalizedFineScheduledReferenceCondition_referenceFeatureMap

end

end MMNNTrain
