import MMNNTrain.InitializationDirectTaylorH10ActualCovarianceStoppedBallPL

/-! Necessary and sufficient scalar barriers for the direct-Taylor covariance margin. -/

namespace MMNNTrain

noncomputable section

namespace RealTrigPolynomial

/-- A nonnegative direct-Taylor covariance margin must dominate both literal
transport penalties by the target-determinant contribution. -/
theorem directTaylorH10ActualCovariance_penalty_le_of_margin_nonneg
    (target : RealTrigPolynomial) (n r : ℕ)
    (B W highRadius complementRadius expansion d : ℝ)
    (hmargin : 0 ≤ initializationDirectTaylorH10ActualCovarianceMargin
      target n r B W highRadius complementRadius expansion d) :
    2 * ((r : ℝ) * W * (Real.sqrt (r : ℝ) * |expansion| *
        (2 * highRadius * (B + target.coefficientSum + highRadius)))) +
      2 * ((r : ℝ) * W * (Real.sqrt (r : ℝ) * |expansion| *
        (2 * complementRadius *
          (B + target.coefficientSum + 2 * highRadius + complementRadius)))) ≤
        d / ((1 + target.centeredTargetL2Energy) * max 1 target.centeredTargetL2Energy) := by
  simp only [initializationDirectTaylorH10ActualCovarianceMargin] at hmargin
  linarith

/-- If the two transport penalties exceed the target-determinant contribution,
the direct-Taylor covariance margin is negative. -/
theorem directTaylorH10ActualCovariance_margin_neg_of_penalty_lt
    (target : RealTrigPolynomial) (n r : ℕ)
    (B W highRadius complementRadius expansion d : ℝ)
    (hpenalty : d / ((1 + target.centeredTargetL2Energy) * max 1 target.centeredTargetL2Energy) <
      2 * ((r : ℝ) * W * (Real.sqrt (r : ℝ) * |expansion| *
        (2 * highRadius * (B + target.coefficientSum + highRadius)))) +
        2 * ((r : ℝ) * W * (Real.sqrt (r : ℝ) * |expansion| *
          (2 * complementRadius *
            (B + target.coefficientSum + 2 * highRadius + complementRadius))))) :
    initializationDirectTaylorH10ActualCovarianceMargin
      target n r B W highRadius complementRadius expansion d < 0 := by
  by_contra hmargin
  exact (not_le_of_gt hpenalty)
    (directTaylorH10ActualCovariance_penalty_le_of_margin_nonneg
      target n r B W highRadius complementRadius expansion d (le_of_not_gt hmargin))

end RealTrigPolynomial

end

end MMNNTrain
