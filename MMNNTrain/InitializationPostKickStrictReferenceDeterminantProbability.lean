import MMNNTrain.InitializationNearIdentityTwoRowTargetBasisTestWitness
import MMNNTrain.InitializationOuterFeatureMatrixFiberTargetBasisTestPositiveRelativeReferenceDeterminantTail
import MMNNTrain.InitializationPostKickStrictReferenceDeterminantGoodEvent

/-!
The concrete finite-union probability ledger for the common strict-reference
shell and initialized target-Gram determinant event.
-/

namespace MMNNTrain

open MeasureTheory Set

noncomputable section

namespace RealTrigPolynomial

/-- Positive centered target energy discharges the deterministic-reference
positivity premise in the common strict-reference/determinant-event ledger. -/
theorem measureReal_initializationPostKickStrictReferenceDeterminantGoodEvent_lower_of_centeredTargetEnergy
    (target : RealTrigPolynomial) (m s M N : ℕ) (k : Fin (2 + m))
    (B A W H tau fullRadius complementRadius delta eta epsilon rho : ℝ)
    (henergy : 0 < target.centeredTargetL2Energy) (hN : 0 < N)
    (hdelta : 0 ≤ delta) (hdelta_lt_one : delta < 1)
    (hdelta_rank : 2 / (9 * ((1 + s : ℕ) : ℝ) + 2) ≤ delta)
    (heta : 0 ≤ eta) (htau : 0 ≤ tau) (hepsilon : 0 ≤ epsilon)
    (hbudget : target.centeredTargetL2BasisRepresentativeEnvelope ^ 2 *
      (initializationOuterFeatureMatrixFiberGaussianChordRelativeBandProfileMeshDeviation
          (2 + m) delta eta +
        initializationOuterFeatureMatrixFiberGaussianChordReferenceAbsTailMeshExcess
          (2 + m) (1 + s) N tau) ≤ rho)
    {shellFailure : ℝ}
    (hshell : 1 - shellFailure ≤
      (initializationProbabilitySpace (2 + m) (1 + s) :
        Measure (InitializationCoordinate (2 + m) (1 + s) → ℝ)).real
        (initializationPostKickStrictReferenceGoodEvent (2 + m) (1 + s) M B A W H tau
          fullRadius complementRadius)) :
    1 - (shellFailure +
      (8 * Real.exp (-epsilon ^ 2 /
        (2 * ∑ _q : Fin (2 + m), boundedIntervalSubgaussianVariance
          (-target.outerFeatureMatrixFiberTargetBasisTestGramEntryEnvelope (2 + m))
          (target.outerFeatureMatrixFiberTargetBasisTestGramEntryEnvelope (2 + m)))) +
        (((N + 1 : ℕ) : ℝ) ^ 2 *
          initializationOuterFeatureMatrixFiberGaussianChordRelativeBandReferenceTailRankCharge
            (2 + m) (1 + s) delta eta +
          2 * ((1 + s : ℕ) : ℝ) * ((2 + m : ℕ) : ℝ) *
            Real.exp (-(3 * tau / 2))))) ≤
      (initializationProbabilitySpace (2 + m) (1 + s) :
        Measure (InitializationCoordinate (2 + m) (1 + s) → ℝ)).real
        (initializationPostKickStrictReferenceDeterminantGoodEvent target (2 + m) (1 + s) M
          B A W H tau fullRadius complementRadius
          ((initializationOuterFeatureMatrixFiberTargetBasisTestPopulationReference
            target (2 + m) (1 + s)).det / 2 -
            finiteTwoDeterminantEntrywiseLoss
              (initializationOuterFeatureMatrixFiberTargetBasisTestPopulationReference
                target (2 + m) (1 + s))
              (epsilon + rho))) := by
  have hreference : 0 <
      (initializationOuterFeatureMatrixFiberTargetBasisTestPopulationReference
        target (2 + m) (1 + s)).det :=
    target.det_targetBasisTestPopulationReference_pos_of_centeredTargetL2Energy_pos m s henergy
  have hdet :=
    measureReal_targetBasisTestReferenceDetLowerEvent_compl_le_of_reference_det_pos
      k (by omega : 2 + m ≠ 0) (by positivity : 0 < (1 + s : ℕ)) hN
      target delta eta tau epsilon rho hdelta hdelta_lt_one hdelta_rank heta htau hepsilon
      hbudget hreference
  exact measureReal_initializationPostKickStrictReferenceDeterminantGoodEvent_lower
    target B A W H tau fullRadius complementRadius
    ((initializationOuterFeatureMatrixFiberTargetBasisTestPopulationReference
      target (2 + m) (1 + s)).det / 2 -
      finiteTwoDeterminantEntrywiseLoss
        (initializationOuterFeatureMatrixFiberTargetBasisTestPopulationReference
          target (2 + m) (1 + s))
        (epsilon + rho)) hshell hdet

end RealTrigPolynomial

end

end MMNNTrain
