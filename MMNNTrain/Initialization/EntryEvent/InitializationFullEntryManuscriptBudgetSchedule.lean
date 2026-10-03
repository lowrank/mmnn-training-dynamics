import MMNNTrain.Initialization.EntryEvent.InitializationFullEntryManuscriptBudgetPrefix

/-!
One scalar twice-limit stability check supplies the full-entry stopped-ball
curvature schedule at every post-entry time.
-/

namespace MMNNTrain

noncomputable section

/-- The explicit full-entry stopped-ball curvature coefficient is nonnegative. -/
theorem fullEntryManuscriptBudgetCurvature_nonneg
    (target : RealTrigPolynomial) {n r : ℕ} (B A W etaKick etaInfinity rho : ℝ)
    (hB : 0 ≤ B) (hA : 0 ≤ A) (hInfinity : 0 < etaInfinity)
    (hKick : etaInfinity < etaKick) (hrho : 0 ≤ rho) :
    0 ≤ populationLossLineUniformCurvatureQuadraticConstant n
      (B + (etaKick * Real.sqrt (fullEntryGradientNormSqCap target n r B A W) + rho) +
        (n : ℝ) * (A +
          (etaKick * Real.sqrt (fullEntryGradientNormSqCap target n r B A W) + rho)) +
        target.coefficientSum)
      (A + (etaKick * Real.sqrt (fullEntryGradientNormSqCap target n r B A W) + rho))
      ((r : ℝ) * W ^ 2) := by
  let kickRadius := etaKick * Real.sqrt (fullEntryGradientNormSqCap target n r B A W) + rho
  have hKickRadius : 0 ≤ kickRadius := by
    dsimp only [kickRadius]
    exact add_nonneg (mul_nonneg (hInfinity.trans hKick).le (Real.sqrt_nonneg _)) hrho
  have hresidual : 0 ≤ B + kickRadius + (n : ℝ) * (A + kickRadius) +
      target.coefficientSum := by
    exact add_nonneg
      (add_nonneg (add_nonneg hB hKickRadius)
        (mul_nonneg (Nat.cast_nonneg _) (add_nonneg hA hKickRadius)))
      target.coefficientSum_nonneg
  have houtput : 0 ≤ A + kickRadius := add_nonneg hA hKickRadius
  change 0 ≤ populationLossLineUniformCurvatureQuadraticConstant n
    (B + kickRadius + (n : ℝ) * (A + kickRadius) + target.coefficientSum)
    (A + kickRadius) ((r : ℝ) * W ^ 2)
  unfold populationLossLineUniformCurvatureQuadraticConstant
  apply add_nonneg
  · apply add_nonneg <;> positivity
  · apply mul_nonneg (mul_nonneg hresidual (Nat.cast_nonneg _))
    exact add_nonneg (mul_nonneg (by positivity) (Real.sqrt_nonneg _))
      (mul_nonneg houtput (sq_nonneg _))

/-- A single twice-limit scalar stability inequality supplies every
full-entry manuscript-budget post-entry schedule inequality. -/
theorem fullEntryManuscriptBudgetCurvatureSchedule
    (target : RealTrigPolynomial) {n r : ℕ} (B A W etaKick etaInfinity rho : ℝ)
    (hB : 0 ≤ B) (hA : 0 ≤ A) (hInfinity : 0 < etaInfinity)
    (hKick : etaInfinity < etaKick) (hrho : 0 ≤ rho)
    (hstable : 2 * etaInfinity *
      populationLossLineUniformCurvatureQuadraticConstant n
        (B + (etaKick * Real.sqrt (fullEntryGradientNormSqCap target n r B A W) + rho) +
          (n : ℝ) * (A +
            (etaKick * Real.sqrt (fullEntryGradientNormSqCap target n r B A W) + rho)) +
          target.coefficientSum)
        (A + (etaKick * Real.sqrt (fullEntryGradientNormSqCap target n r B A W) + rho))
        ((r : ℝ) * W ^ 2) ≤ 1) :
    ∀ t, learningRate etaKick etaInfinity (t + 1) *
      populationLossLineUniformCurvatureQuadraticConstant n
        (B + (etaKick * Real.sqrt (fullEntryGradientNormSqCap target n r B A W) + rho) +
          (n : ℝ) * (A +
            (etaKick * Real.sqrt (fullEntryGradientNormSqCap target n r B A W) + rho)) +
          target.coefficientSum)
        (A + (etaKick * Real.sqrt (fullEntryGradientNormSqCap target n r B A W) + rho))
        ((r : ℝ) * W ^ 2) ≤ 1 := by
  intro t
  exact learningRate_mul_le_one_of_twiceInfinity_mul_le_one
    (Nat.succ_le_succ (Nat.zero_le t)) hInfinity hKick
    (fullEntryManuscriptBudgetCurvature_nonneg target B A W etaKick etaInfinity rho
      hB hA hInfinity hKick hrho)
    hstable

end

end MMNNTrain
