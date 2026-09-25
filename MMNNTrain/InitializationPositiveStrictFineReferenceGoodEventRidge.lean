import MMNNTrain.InitializationPositiveStrictFrozenHighReferenceManuscriptRidge
import MMNNTrain.InitializationPositiveStrictLocalizedFineLogTail
import MMNNTrain.MeasureRealIntersectionTailLowerBound

/-!
# Joint fine-event probability and manuscript-ridge reference

The positive-cutoff fine event carries both the literal frozen-high
strict-reference condition and a quantitative probability lower bound.
The remaining entry task is reconstruction of the post-kick residual.
-/

namespace MMNNTrain

open Filter MeasureTheory Set
open scoped ENNReal

noncomputable section

/-- The exact fine shell has a high-probability strict-reference condition
whose covariance error fits the manuscript ridge. -/
theorem eventually_exists_positiveStrictFineReferenceCondition_with_probability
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
              (2 * E * (B + target.coefficientSum + 2 * H + E)))) ≤ mu / 2 ∧
            1 - 10 * logarithmicTailTolerance n D ≤
              (initializationProbabilitySpace n r :
                Measure (InitializationCoordinate n r → ℝ)).real
                (positiveStrictLocalizedFineScheduledGoodEvent target Dnet R D n) := by
  have hreference := eventually_exists_positiveStrictFineReferenceCondition_manuscriptRidge
    target Dnet hR hD
  have htail := eventually_measure_positiveStrictLocalizedFineScheduledGoodEvent_compl_le_tenLogTail
    target Dnet hR hD
  filter_upwards [hreference, htail, eventually_gt_atTop 1] with n hreference htail hn
  dsimp only at hreference ⊢
  rcases hreference with ⟨hmu, condition, href, hsmall⟩
  let r := logarithmicHiddenRank R n
  let F := positiveStrictLocalizedFineScheduledGoodEvent target Dnet R D n
  let μ : Measure (InitializationCoordinate n r → ℝ) := initializationProbabilitySpace n r
  have ht : 0 ≤ 10 * logarithmicTailTolerance n D := by
    exact mul_nonneg (by norm_num) (logarithmicTailTolerance_pos hn D).le
  have htailReal : μ.real Fᶜ ≤ 10 * logarithmicTailTolerance n D := by
    change (μ Fᶜ).toReal ≤ _
    have hbound : (μ Fᶜ).toReal ≤
        (ENNReal.ofReal (10 * logarithmicTailTolerance n D)).toReal :=
      (ENNReal.toReal_le_toReal (measure_ne_top _ _) ENNReal.ofReal_ne_top).2 htail
    simpa only [ENNReal.toReal_ofReal ht] using hbound
  have hgood : 1 - 10 * logarithmicTailTolerance n D ≤ μ.real F := by
    have h := measureReal_inter_compl_lower_of_measure_le
      (a := (1 : ℝ)) (b := 10 * logarithmicTailTolerance n D)
      μ univ Fᶜ (by simp [μ]) htailReal
    simpa only [univ_inter, compl_compl] using h
  exact ⟨hmu, condition, href, hsmall, hgood⟩

#print axioms eventually_exists_positiveStrictFineReferenceCondition_with_probability

end

end MMNNTrain
