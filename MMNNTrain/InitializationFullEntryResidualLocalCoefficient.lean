import MMNNTrain.InitializationFullEntryManuscriptBudgetResidualLocalHitting

/-!
The coefficient in the determinant-to-PL reduction is nonnegative whenever
the resulting stopped-ball PL constant is positive.  Thus this sign condition
is not an independent scalar hypothesis in the canonical residual-local route.
-/

namespace MMNNTrain

noncomputable section

namespace RealTrigPolynomial

/-- Positivity of the residual-local PL constant forces nonnegativity of the
determinant coefficient defining `qTail`. -/
theorem fullEntryResidualLocalCoefficient_nonneg_of_plConstant_pos
    (target : RealTrigPolynomial) {n r : ℕ}
    (B A W etaKick rho qTail d delta tau relativeError : ℝ)
    (hn : n ≠ 0) (hW : 0 ≤ W) (hetaKick : 0 ≤ etaKick) (hrho : 0 ≤ rho)
    (hrelativeError_nonneg : 0 ≤ relativeError)
    (hnmu : 0 < fullEntryResidualLocalStoppedBallPLConstant
      target n r B A W etaKick rho qTail)
    (hqTail : qTail =
      (d / ((1 + (delta + tau)) ^ 2 * (1 + target.centeredTargetL2Energy) *
        max 1 target.centeredTargetL2Energy) - (2 * (delta + tau) + (delta + tau) ^ 2)) *
          (1 - relativeError) ^ 2 - 2 * relativeError) :
    0 ≤ d / ((1 + (delta + tau)) ^ 2 * (1 + target.centeredTargetL2Energy) *
      max 1 target.centeredTargetL2Energy) - (2 * (delta + tau) + (delta + tau) ^ 2) := by
  have hnReal : 0 < (n : ℝ) := by
    exact_mod_cast Nat.pos_of_ne_zero hn
  have hmovement : 0 ≤ (r : ℝ) * W * ((n : ℝ) + 1) *
      (etaKick * Real.sqrt (fullEntryGradientNormSqCap target n r B A W) + 3 * rho / 4) := by
    positivity
  have hqGap : 0 < qTail - 2 * ((r : ℝ) * W * ((n : ℝ) + 1) *
      (etaKick * Real.sqrt (fullEntryGradientNormSqCap target n r B A W) + 3 * rho / 4)) := by
    change 0 < (n : ℝ) *
      (2 * (qTail - 2 * ((r : ℝ) * W * ((n : ℝ) + 1) *
        (etaKick * Real.sqrt (fullEntryGradientNormSqCap target n r B A W) + 3 * rho / 4)))) at hnmu
    by_contra h
    have htwice : 2 * (qTail - 2 * ((r : ℝ) * W * ((n : ℝ) + 1) *
        (etaKick * Real.sqrt (fullEntryGradientNormSqCap target n r B A W) + 3 * rho / 4))) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by norm_num) (le_of_not_gt h)
    have hnonpos : (n : ℝ) *
        (2 * (qTail - 2 * ((r : ℝ) * W * ((n : ℝ) + 1) *
          (etaKick * Real.sqrt (fullEntryGradientNormSqCap target n r B A W) +
            3 * rho / 4)))) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hnReal.le htwice
    exact (not_lt_of_ge hnonpos) hnmu
  have hqTail_pos : 0 < qTail := by
    nlinarith
  have hproduct_pos : 0 <
      (d / ((1 + (delta + tau)) ^ 2 * (1 + target.centeredTargetL2Energy) *
        max 1 target.centeredTargetL2Energy) - (2 * (delta + tau) + (delta + tau) ^ 2)) *
        (1 - relativeError) ^ 2 := by
    nlinarith [hqTail]
  by_contra hcoefficient
  have hcoefficient' : d / ((1 + (delta + tau)) ^ 2 *
      (1 + target.centeredTargetL2Energy) * max 1 target.centeredTargetL2Energy) -
        (2 * (delta + tau) + (delta + tau) ^ 2) < 0 := lt_of_not_ge hcoefficient
  have hnonpos :
      (d / ((1 + (delta + tau)) ^ 2 * (1 + target.centeredTargetL2Energy) *
        max 1 target.centeredTargetL2Energy) - (2 * (delta + tau) + (delta + tau) ^ 2)) *
        (1 - relativeError) ^ 2 ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg hcoefficient'.le (sq_nonneg _)
  exact (not_lt_of_ge hnonpos) hproduct_pos

end RealTrigPolynomial

end

end MMNNTrain
