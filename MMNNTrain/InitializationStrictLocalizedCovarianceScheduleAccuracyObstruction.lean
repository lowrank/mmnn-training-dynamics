import MMNNTrain.InitializationStrictLocalizedCovarianceScheduledUnconditionalTail

/-!
# Accuracy obstruction for the coarse localized covariance schedule

The scheduled event tail uses analytic-net accuracy one. The operator error
contains that accuracy as a nonnegative summand, so this event cannot by
itself meet the `1/128` accuracy premise of the covariance certificate.
-/

namespace MMNNTrain

noncomputable section

/-- The analytic-net accuracy parameter is a lower bound for the resulting
operator error whenever the other explicit envelope factors are nonnegative. -/
theorem postKickAnalyticCurveNet_accuracy_le_operatorError
    {n r d L N : ℕ} {B A W H step epsilon : ℝ}
    (hB : 0 ≤ B) (hA : 0 ≤ A) (hW : 0 ≤ W) (hH : 0 ≤ H)
    (hstep : 0 ≤ step) (target : RealTrigPolynomial) (expansion : ℝ) :
    epsilon ≤ initializationPostKickAnalyticCurveNetOperatorError
      n r d L N B A W H step epsilon target expansion := by
  have hzero := initializationPostKickAnalyticCurveNetOperatorError_nonneg
    (n := n) (r := r) (d := d) (L := L) (N := N)
      (B := B) (A := A) (W := W) (H := H) (step := step) (epsilon := 0)
      hB hA hW hH hstep (le_refl 0) target expansion
  unfold initializationPostKickAnalyticCurveNetOperatorError at hzero ⊢
  linarith

/-- On the existing ten-tolerance event schedule, the analytic-net operator
error is at least one for every width, so it cannot satisfy the Schur
certificate's `1/128` premise. -/
theorem strictLocalizedCovarianceScheduled_operatorError_not_le_one_div_128
    (target : RealTrigPolynomial) (K M N₀ Dnet : ℕ)
    (R D : ℝ) (n : ℕ) :
    let r := logarithmicHiddenRank R n
    let q := logarithmicTailTolerance n (D + 5)
    let B := fullEntryGaussianTrainableThreshold n r q
    let W := fullEntryGaussianOuterThreshold n r q
    let Aproj := Real.sqrt (n : ℝ) * B + 1
    let d := analyticCurveNetTaylorDegree (K + M + N₀ + Dnet + 2) n
    let L := analyticCurveNetPolynomialGridParameter (K + M + 2) n
    let expansion := (Real.log (n : ℝ)) ^
      (manuscriptLambdaExponent (D + 4) 1 1)
    ¬ initializationPostKickAnalyticCurveNetOperatorError
      n r d L (n - 1) B Aproj W B 1 1 target expansion ≤ 1 / 128 := by
  dsimp only
  let r := logarithmicHiddenRank R n
  let q := logarithmicTailTolerance n (D + 5)
  let B := fullEntryGaussianTrainableThreshold n r q
  let W := fullEntryGaussianOuterThreshold n r q
  let Aproj := Real.sqrt (n : ℝ) * B + 1
  let d := analyticCurveNetTaylorDegree (K + M + N₀ + Dnet + 2) n
  let L := analyticCurveNetPolynomialGridParameter (K + M + 2) n
  let expansion := (Real.log (n : ℝ)) ^ (manuscriptLambdaExponent (D + 4) 1 1)
  have hB : 0 ≤ B := Real.sqrt_nonneg _
  have hW : 0 ≤ W := Real.sqrt_nonneg _
  have hAproj : 0 ≤ Aproj := by dsimp [Aproj]; positivity
  have herror : (1 : ℝ) ≤ initializationPostKickAnalyticCurveNetOperatorError
      n r d L (n - 1) B Aproj W B 1 1 target expansion :=
    postKickAnalyticCurveNet_accuracy_le_operatorError hB hAproj hW hB
      (by norm_num) target expansion
  intro hsmall
  linarith

#print axioms postKickAnalyticCurveNet_accuracy_le_operatorError
#print axioms strictLocalizedCovarianceScheduled_operatorError_not_le_one_div_128

end

end MMNNTrain
