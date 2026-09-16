import MMNNTrain.InitializationCauchyActualReferenceRawPL

/-!
Named scalar budgets for the raw Cauchy determinant-to-PL bridge.
-/

namespace MMNNTrain

noncomputable section

namespace RealTrigPolynomial

/-- The deterministic entrywise loss from actual-reference and Cauchy source
errors in the raw direct-Taylor determinant transfer. -/
def directTaylorActualReferenceDeterminantLoss
    (target : RealTrigPolynomial) (n r : ℕ) (tolerance epsilon : ℝ) : ℝ :=
  |(initializationOuterFeatureMatrixFiberTargetBasisTestPopulationReference
    target n r) 0 0| * target.directTaylorActualCovarianceEntryError tolerance epsilon 1 1 +
    |(initializationOuterFeatureMatrixFiberTargetBasisTestPopulationReference
      target n r) 1 1| * target.directTaylorActualCovarianceEntryError tolerance epsilon 0 0 +
    target.directTaylorActualCovarianceEntryError tolerance epsilon 0 0 *
      target.directTaylorActualCovarianceEntryError tolerance epsilon 1 1 +
    |(initializationOuterFeatureMatrixFiberTargetBasisTestPopulationReference
      target n r) 0 1| * target.directTaylorActualCovarianceEntryError tolerance epsilon 1 0 +
    |(initializationOuterFeatureMatrixFiberTargetBasisTestPopulationReference
      target n r) 1 0| * target.directTaylorActualCovarianceEntryError tolerance epsilon 0 1 +
    target.directTaylorActualCovarianceEntryError tolerance epsilon 0 1 *
      target.directTaylorActualCovarianceEntryError tolerance epsilon 1 0

/-- The normalized raw target-space coefficient before residual-projection
losses are applied. -/
def directTaylorActualReferenceRawPLCoefficient
    (target : RealTrigPolynomial) (n r : ℕ) (d tolerance epsilon : ℝ) : ℝ :=
  target.directTaylorActualReferenceDeterminantThreshold n r d tolerance epsilon /
    ((1 + tolerance) ^ 2 * (1 + target.centeredTargetL2Energy) *
      max 1 target.centeredTargetL2Energy) - (2 * tolerance + tolerance ^ 2)

/-- The determinant threshold is exactly the supplied baseline minus its
named finite entrywise loss. -/
theorem directTaylorActualReferenceDeterminantThreshold_eq_sub_loss
    (target : RealTrigPolynomial) (n r : ℕ) (d tolerance epsilon : ℝ) :
    target.directTaylorActualReferenceDeterminantThreshold n r d tolerance epsilon =
      d - target.directTaylorActualReferenceDeterminantLoss n r tolerance epsilon := rfl

/-- A strict scalar loss budget makes the raw determinant threshold positive. -/
theorem directTaylorActualReferenceDeterminantThreshold_pos_of_loss_lt
    (target : RealTrigPolynomial) (n r : ℕ) (d tolerance epsilon : ℝ)
    (hloss : target.directTaylorActualReferenceDeterminantLoss n r tolerance epsilon < d) :
    0 < target.directTaylorActualReferenceDeterminantThreshold n r d tolerance epsilon := by
  rw [target.directTaylorActualReferenceDeterminantThreshold_eq_sub_loss]
  exact sub_pos.mpr hloss

/-- The displayed scalar budget makes the normalized raw PL coefficient
strictly positive. -/
theorem directTaylorActualReferenceRawPLCoefficient_pos_of_budget
    (target : RealTrigPolynomial) (n r : ℕ) (d tolerance epsilon : ℝ)
    (htolerance : 0 ≤ tolerance)
    (hbudget : (2 * tolerance + tolerance ^ 2) *
      ((1 + tolerance) ^ 2 * (1 + target.centeredTargetL2Energy) *
        max 1 target.centeredTargetL2Energy) <
      target.directTaylorActualReferenceDeterminantThreshold n r d tolerance epsilon) :
    0 < target.directTaylorActualReferenceRawPLCoefficient n r d tolerance epsilon := by
  let denominator := (1 + tolerance) ^ 2 * (1 + target.centeredTargetL2Energy) *
    max 1 target.centeredTargetL2Energy
  have hdenominator : 0 < denominator := by
    dsimp only [denominator]
    have henergy := target.centeredTargetL2Energy_nonneg
    have hsum : 0 < 1 + tolerance := by linarith
    positivity
  unfold directTaylorActualReferenceRawPLCoefficient
  have hquotient : 2 * tolerance + tolerance ^ 2 <
      target.directTaylorActualReferenceDeterminantThreshold n r d tolerance epsilon /
        denominator := by
    apply (lt_div_iff₀ hdenominator).mpr
    simpa only [denominator] using hbudget
  exact sub_pos.mpr hquotient

end RealTrigPolynomial

end

end MMNNTrain
