import MMNNTrain.InitializationCauchyPositiveReferenceRawPLTwoTolerance

/-!
Tail-compatible splitting of the positive raw-PL reference tolerance.
-/

namespace MMNNTrain

noncomputable section

namespace RealTrigPolynomial

/-- The positive reference tolerance can be split into positive tail
parameters `epsilon` and `rho` while retaining positive raw-PL margins. -/
theorem exists_pos_directTaylorActualReferenceRawPL_tailTolerance_calibration
    (target : RealTrigPolynomial) (m s : ℕ) (henergy : 0 < target.centeredTargetL2Energy) :
    ∃ tolerance epsilon rho : ℝ, 0 < tolerance ∧ 0 < epsilon ∧ 0 < rho ∧
      0 < target.directTaylorActualReferenceDeterminantThreshold (2 + m) (1 + s)
        ((initializationOuterFeatureMatrixFiberTargetBasisTestPopulationReference
          target (2 + m) (1 + s)).det / 2) tolerance (epsilon + rho) ∧
      0 < target.directTaylorActualReferenceRawPLCoefficient (2 + m) (1 + s)
        ((initializationOuterFeatureMatrixFiberTargetBasisTestPopulationReference
          target (2 + m) (1 + s)).det / 2) tolerance (epsilon + rho) := by
  obtain ⟨tolerance, referenceTolerance, htolerance, hreferenceTolerance,
    hthreshold, hcoefficient⟩ :=
    target.exists_pos_directTaylorActualReferenceRawPL_twoTolerance_calibration m s henergy
  have hsplit : referenceTolerance / 2 + referenceTolerance / 2 = referenceTolerance := by
    ring
  refine ⟨tolerance, referenceTolerance / 2, referenceTolerance / 2, htolerance,
    div_pos hreferenceTolerance (by norm_num), div_pos hreferenceTolerance (by norm_num), ?_, ?_⟩
  · simpa only [hsplit] using hthreshold
  · simpa only [hsplit] using hcoefficient

end RealTrigPolynomial

end

end MMNNTrain
