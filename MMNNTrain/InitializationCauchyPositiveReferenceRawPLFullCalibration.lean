import MMNNTrain.InitializationCauchyPositiveReferenceRawPLTailTolerance
import MMNNTrain.RawPLPositiveRelativeError

/-!
Complete scalar calibration of the positive-reference raw initial PL factor.
-/

namespace MMNNTrain

noncomputable section

namespace RealTrigPolynomial

/-- Positive centered target energy selects positive Cauchy, tail, and
relative-residual tolerances with a strictly positive raw initial PL factor. -/
theorem exists_pos_directTaylorActualReferenceRawPL_full_calibration
    (target : RealTrigPolynomial) (m s : ℕ) (henergy : 0 < target.centeredTargetL2Energy) :
    ∃ tolerance epsilon rho relativeError : ℝ,
      0 < tolerance ∧ 0 < epsilon ∧ 0 < rho ∧ 0 < relativeError ∧ relativeError < 1 ∧
      0 <
        target.directTaylorActualReferenceRawPLCoefficient (2 + m) (1 + s)
          ((initializationOuterFeatureMatrixFiberTargetBasisTestPopulationReference
            target (2 + m) (1 + s)).det / 2) tolerance (epsilon + rho) *
            (1 - relativeError) ^ 2 - 2 * relativeError := by
  obtain ⟨tolerance, epsilon, rho, htolerance, hepsilon, hrho, hthreshold, hcoefficient⟩ :=
    target.exists_pos_directTaylorActualReferenceRawPL_tailTolerance_calibration m s henergy
  obtain ⟨relativeError, hrelativeError, hrelativeError_one, hrate⟩ :=
    exists_pos_lt_one_relativeError_of_rawPLCoefficient_pos _ hcoefficient
  exact ⟨tolerance, epsilon, rho, relativeError, htolerance, hepsilon, hrho,
    hrelativeError, hrelativeError_one, hrate⟩

end RealTrigPolynomial

end

end MMNNTrain
