import MMNNTrain.InitializationCauchyRawPLTwoTolerance
import MMNNTrain.InitializationNearIdentityTwoRowTargetBasisTestWitness

/-!
Positive two-tolerance raw PL calibration at the two-row reference witness.
-/

namespace MMNNTrain

noncomputable section

namespace RealTrigPolynomial

/-- Positive centered target energy selects positive Cauchy and reference
tolerances with strictly positive raw determinant and raw-PL margins. -/
theorem exists_pos_directTaylorActualReferenceRawPL_twoTolerance_calibration
    (target : RealTrigPolynomial) (m s : ℕ) (henergy : 0 < target.centeredTargetL2Energy) :
    ∃ tolerance epsilon : ℝ, 0 < tolerance ∧ 0 < epsilon ∧
      0 < target.directTaylorActualReferenceDeterminantThreshold (2 + m) (1 + s)
        ((initializationOuterFeatureMatrixFiberTargetBasisTestPopulationReference
          target (2 + m) (1 + s)).det / 2) tolerance epsilon ∧
      0 < target.directTaylorActualReferenceRawPLCoefficient (2 + m) (1 + s)
        ((initializationOuterFeatureMatrixFiberTargetBasisTestPopulationReference
          target (2 + m) (1 + s)).det / 2) tolerance epsilon := by
  have hreference : 0 <
      (initializationOuterFeatureMatrixFiberTargetBasisTestPopulationReference
        target (2 + m) (1 + s)).det :=
    target.det_targetBasisTestPopulationReference_pos_of_centeredTargetL2Energy_pos m s henergy
  obtain ⟨tolerance, epsilon, htolerance, hepsilon, hloss, hbudget⟩ :=
    target.exists_pos_directTaylorActualReferenceRawPL_twoTolerance_budgets
      (2 + m) (1 + s)
      ((initializationOuterFeatureMatrixFiberTargetBasisTestPopulationReference
        target (2 + m) (1 + s)).det / 2) (by linarith)
  exact ⟨tolerance, epsilon, htolerance, hepsilon,
    target.directTaylorActualReferenceDeterminantThreshold_pos_of_loss_lt
      (2 + m) (1 + s)
      ((initializationOuterFeatureMatrixFiberTargetBasisTestPopulationReference
        target (2 + m) (1 + s)).det / 2) tolerance epsilon hloss,
    target.directTaylorActualReferenceRawPLCoefficient_pos_of_budget
      (2 + m) (1 + s)
      ((initializationOuterFeatureMatrixFiberTargetBasisTestPopulationReference
        target (2 + m) (1 + s)).det / 2) tolerance epsilon htolerance.le hbudget⟩

end RealTrigPolynomial

end

end MMNNTrain
