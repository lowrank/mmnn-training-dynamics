import MMNNTrain.InitializationCauchyActualReferenceRawPLSmallTolerance
import MMNNTrain.InitializationNearIdentityTwoRowTargetBasisTestWitness

/-!
Positive scalar calibration for the two-row raw Cauchy PL route.
-/

namespace MMNNTrain

noncomputable section

namespace RealTrigPolynomial

/-- Positive centered target energy selects a positive Cauchy tolerance at
which the two-row raw determinant threshold and raw-PL coefficient are both
strictly positive, with reference tolerance zero. -/
theorem exists_pos_directTaylorActualReferenceRawPL_calibration_of_centeredTargetL2Energy_pos
    (target : RealTrigPolynomial) (m s : ℕ) (henergy : 0 < target.centeredTargetL2Energy) :
    ∃ tolerance : ℝ, 0 < tolerance ∧
      0 < target.directTaylorActualReferenceDeterminantThreshold (2 + m) (1 + s)
        ((initializationOuterFeatureMatrixFiberTargetBasisTestPopulationReference
          target (2 + m) (1 + s)).det / 2) tolerance 0 ∧
      0 < target.directTaylorActualReferenceRawPLCoefficient (2 + m) (1 + s)
        ((initializationOuterFeatureMatrixFiberTargetBasisTestPopulationReference
          target (2 + m) (1 + s)).det / 2) tolerance 0 := by
  have hreference : 0 <
      (initializationOuterFeatureMatrixFiberTargetBasisTestPopulationReference
        target (2 + m) (1 + s)).det :=
    target.det_targetBasisTestPopulationReference_pos_of_centeredTargetL2Energy_pos m s henergy
  obtain ⟨tolerance, htolerance, hloss, hbudget⟩ :=
    target.exists_pos_directTaylorActualReferenceRawPL_budgets (2 + m) (1 + s)
      ((initializationOuterFeatureMatrixFiberTargetBasisTestPopulationReference
        target (2 + m) (1 + s)).det / 2) (by linarith)
  exact ⟨tolerance, htolerance,
    target.directTaylorActualReferenceDeterminantThreshold_pos_of_loss_lt
      (2 + m) (1 + s)
      ((initializationOuterFeatureMatrixFiberTargetBasisTestPopulationReference
        target (2 + m) (1 + s)).det / 2) tolerance 0 hloss,
    target.directTaylorActualReferenceRawPLCoefficient_pos_of_budget
      (2 + m) (1 + s)
      ((initializationOuterFeatureMatrixFiberTargetBasisTestPopulationReference
        target (2 + m) (1 + s)).det / 2) tolerance 0 htolerance.le hbudget⟩

end RealTrigPolynomial

end

end MMNNTrain
