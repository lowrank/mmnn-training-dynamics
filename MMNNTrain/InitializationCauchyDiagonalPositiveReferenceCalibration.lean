import MMNNTrain.InitializationCauchyPositiveReferenceRawPLTwoTolerance

/-!
Positive determinant and raw-PL tolerances are exposed in the same diagonal
index convention used by the calibrated relative-band tail.
-/

namespace MMNNTrain

noncomputable section

namespace RealTrigPolynomial

/-- Every diagonal width at least five has positive fixed-width reference and
raw-PL tolerances when the centered target energy is positive. -/
theorem exists_pos_diagonalDirectTaylorActualReferenceRawPL_twoTolerance
    (target : RealTrigPolynomial) (t : ℕ) (ht : 5 ≤ t)
    (henergy : 0 < target.centeredTargetL2Energy) :
    ∃ tolerance epsilon : ℝ, 0 < tolerance ∧ 0 < epsilon ∧
      0 < target.directTaylorActualReferenceDeterminantThreshold t t
        ((initializationOuterFeatureMatrixFiberTargetBasisTestPopulationReference
          target t t).det / 2) tolerance epsilon ∧
      0 < target.directTaylorActualReferenceRawPLCoefficient t t
        ((initializationOuterFeatureMatrixFiberTargetBasisTestPopulationReference
          target t t).det / 2) tolerance epsilon := by
  let m : ℕ := t - 2
  let s : ℕ := t - 1
  obtain ⟨tolerance, epsilon, htolerance, hepsilon, hthreshold, hpl⟩ :=
    target.exists_pos_directTaylorActualReferenceRawPL_twoTolerance_calibration m s henergy
  have htwo : 2 + m = t := by
    dsimp only [m]
    omega
  have hone : 1 + s = t := by
    dsimp only [s]
    omega
  refine ⟨tolerance, epsilon, htolerance, hepsilon, ?_, ?_⟩
  · simpa only [htwo, hone] using hthreshold
  · simpa only [htwo, hone] using hpl

end RealTrigPolynomial

end

end MMNNTrain
