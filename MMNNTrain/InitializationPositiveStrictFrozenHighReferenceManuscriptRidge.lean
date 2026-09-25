import MMNNTrain.InitializationPositiveStrictFrozenHighReferenceCondition
import MMNNTrain.InitializationPositiveStrictFrozenHighCovarianceFineRate

/-!
# Fine-event strict reference at the manuscript ridge

The canonical fine event supports the literal frozen-high feature map with a
covariance comparison smaller than half the manuscript ridge `q / Lambda`.
Its probability bound is the existing positive-cutoff fine-event theorem;
reconstruction and stopped dynamics are separate obligations.
-/

namespace MMNNTrain

open Filter MeasureTheory

noncomputable section

/-- Eventually the manuscript ridge is positive and the literal frozen-high
candidate is a strict reference on the fine event with covariance error at
most half that ridge. -/
theorem eventually_exists_positiveStrictFineReferenceCondition_manuscriptRidge
    (target : RealTrigPolynomial) (Dnet : ℕ)
    {R D : ℝ} (hR : 2 ≤ R) (hD : 0 ≤ D) :
    ∀ᶠ n : ℕ in atTop,
      let r := logarithmicHiddenRank R n
      let q := logarithmicTailTolerance n (D + 5)
      let M := generalDeltaStrictTailDegree n r (q / 4) 1 (1 / (n : ℝ) ^ 20)
      let tau := renewalScalePositiveStrictCutoff n r M
      let expansion := (Real.log (n : ℝ)) ^ (manuscriptLambdaExponent (D + 4) 1 1)
      let B := fullEntryGaussianTrainableThreshold n r q
      let W := fullEntryGaussianOuterThreshold n r q
      let H := initializationStrictHighFiniteRankGaussianSourceRadius r M W (q / 4)
      let E := (n : ℝ) ^ (-(1 : ℝ) / 10)
      let mu := manuscriptRidgeScale n (D + 5)
        (manuscriptLambdaExponent (D + 4) 1 1)
      ∃ hmu : 0 < mu,
        ∃ condition : InitializationPostFirstKickStrictReferenceCondition
            target (etaKick n r expansion) M tau mu hmu
            (positiveStrictLocalizedFineScheduledGoodEvent target Dnet R D n)
            mu⁻¹
            (2 * (((r : ℝ) * W) * (Real.sqrt (r : ℝ) * |expansion| *
              (2 * E * (B + target.coefficientSum + 2 * H + E))))),
          condition.referenceFeatureMap =
              initializationPostFirstKickStrictReferenceCandidateFeatureMap
                target (etaKick n r expansion) ∧
            2 * (((r : ℝ) * W) * (Real.sqrt (r : ℝ) * |expansion| *
              (2 * E * (B + target.coefficientSum + 2 * H + E)))) ≤ mu / 2 := by
  have herror := eventually_positiveStrictFrozenHigh_covarianceError_le_half_manuscriptRidgeScale
    target hR hD
  filter_upwards [herror, eventually_gt_atTop 2] with n herror hn
  dsimp only at herror ⊢
  let r := logarithmicHiddenRank R n
  let q := logarithmicTailTolerance n (D + 5)
  let M := generalDeltaStrictTailDegree n r (q / 4) 1 (1 / (n : ℝ) ^ 20)
  let tau := renewalScalePositiveStrictCutoff n r M
  let expansion := (Real.log (n : ℝ)) ^ (manuscriptLambdaExponent (D + 4) 1 1)
  let B := fullEntryGaussianTrainableThreshold n r q
  let W := fullEntryGaussianOuterThreshold n r q
  let H := initializationStrictHighFiniteRankGaussianSourceRadius r M W (q / 4)
  let E := (n : ℝ) ^ (-(1 : ℝ) / 10)
  let mu := manuscriptRidgeScale n (D + 5)
    (manuscriptLambdaExponent (D + 4) 1 1)
  have hlog : 0 < Real.log (n : ℝ) := Real.log_pos (by
    exact_mod_cast (show 1 < n by omega))
  have hmu : 0 < mu := by
    dsimp only [mu, manuscriptRidgeScale]
    exact div_pos (Real.rpow_pos_of_pos hlog _) (Real.rpow_pos_of_pos hlog _)
  let condition := positiveStrictLocalizedFineScheduledReferenceCondition
    target Dnet R D n (by omega : n ≠ 0) mu hmu
  refine ⟨hmu, condition, ?_, ?_⟩
  · exact positiveStrictLocalizedFineScheduledReferenceCondition_referenceFeatureMap
      target Dnet R D n (by omega : n ≠ 0) mu hmu
  · simpa only [E, H, W, B, expansion, M, r, q, mu] using herror

#print axioms eventually_exists_positiveStrictFineReferenceCondition_manuscriptRidge

end

end MMNNTrain
