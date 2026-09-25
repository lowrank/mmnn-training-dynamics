import MMNNTrain.InitializationAdaptiveCutoffBandCanonicalNullFieldProbability
import MMNNTrain.InitializationPostKickStrictReferenceHilbertGoodEvent

/-!
# Unconditional scheduled tail for the adaptive cutoff-band null summand

The frozen-high reference candidate already has the joint measurability and
inverse-ridge effective-dimension bounds needed by the null-field estimate.
Its covariance-comparison shell is irrelevant to this particular summand.
-/

namespace MMNNTrain

open MeasureTheory Filter

noncomputable section

/-- The literal adaptive cutoff-band null field has the target inverse-log
tail at the canonical positive cutoff schedule. This is one summand of the
first-kick error, not the full first-kick or hitting-time theorem. -/
theorem eventually_measureReal_positiveFineAdaptiveCutoffBandNullTailEvent_le_logTail_unconditional
    (target : RealTrigPolynomial) {R D : ℝ} (hR : 2 ≤ R) (hD : 0 ≤ D)
    (lambda : ℝ) :
    ∀ᶠ n : ℕ in atTop,
      let r := logarithmicHiddenRank R n
      let q := logarithmicTailTolerance n (D + 5)
      let delta := q / 4
      let M := generalDeltaStrictTailDegree n r delta 1 (1 / (n : ℝ) ^ 20)
      let tau := renewalScalePositiveStrictCutoff n r M
      let expansion := (Real.log (n : ℝ)) ^ lambda
      let radius := (n : ℝ) ^ (-(1 : ℝ) / 100)
      (initializationProbabilitySpace n r :
        Measure (InitializationCoordinate n r → ℝ)).real
        (initializationAdaptiveCutoffBandNullTailEvent
          n r M target expansion tau (tau / 2) radius) ≤
        logarithmicTailTolerance n D := by
  have hconditional :=
    eventually_measureReal_positiveFineAdaptiveCutoffBandNullTailEvent_le_logTail
      target hR hD lambda
  filter_upwards [hconditional, eventually_gt_atTop 1] with n hconditional hn
  dsimp only at hconditional ⊢
  let r := logarithmicHiddenRank R n
  let q := logarithmicTailTolerance n (D + 5)
  let delta := q / 4
  let M := generalDeltaStrictTailDegree n r delta 1 (1 / (n : ℝ) ^ 20)
  let tau := renewalScalePositiveStrictCutoff n r M
  let expansion := (Real.log (n : ℝ)) ^ lambda
  have hn0 : n ≠ 0 := by omega
  let condition := initializationPostKickStrictReferenceCondition_of_hilbertGoodEvent_inv
    (r := r) (M := M) target hn0 tau expansion 1 (by norm_num)
      0 0 0 0 (by norm_num) 0 0
  have hreference : condition.referenceFeatureMap =
      initializationPostFirstKickStrictReferenceCandidateFeatureMap
        target (etaKick n r expansion) := rfl
  simpa only [r, q, delta, M, tau, expansion] using
    (hconditional 1 (by norm_num)
      (initializationPostKickStrictReferenceHilbertGoodEvent
        n r M 0 0 0 0 tau 0 0)
      (1 : ℝ)⁻¹ _ condition hreference)

#print axioms
  eventually_measureReal_positiveFineAdaptiveCutoffBandNullTailEvent_le_logTail_unconditional

end

end MMNNTrain
