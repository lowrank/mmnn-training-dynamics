import MMNNTrain.InitializationCauchyActualReferenceDeterminantProbability
import MMNNTrain.InitializationNearIdentityTwoRowTargetBasisTestWitness

/-!
The Cauchy determinant ledger with the deterministic reference positivity
discharged by the two-row near-identity target witness.
-/

namespace MMNNTrain

open MeasureTheory Set

noncomputable section

namespace RealTrigPolynomial

/-- Positive centered target energy gives the Cauchy raw determinant ledger
with one half of the deterministic reference determinant as its baseline. -/
theorem measureReal_preimage_directTaylorDetLower_lower_of_rowEnergy_and_centeredTargetEnergy
    (target : RealTrigPolynomial) (m s : ℕ)
    (henergy : 0 < target.centeredTargetL2Energy)
    (N : ℕ) (nodeBound energyBound biasBound ε σ : ℝ)
    (hN : 0 < N) (hσ : 0 ≤ σ) (M : ℕ) (tolerance epsilon : ℝ)
    (hcertificate :
      InitializationComplexDiskLatticeFullHiddenOuterRowEnergyFeatureDirectTaylorExplicitTailDegreeCertificate
        (2 + m) (1 + s) N energyBound ε σ M tolerance)
    {lower failure : ℝ}
    (hrow : lower ≤
      (initializationProbabilitySpace (2 + m) (1 + s) :
        Measure (InitializationCoordinate (2 + m) (1 + s) → ℝ)).real
        (initializationComplexDiskLatticeFullHiddenOuterRowEnergyFeatureGoodEvent
          (2 + m) (1 + s) 7 N nodeBound energyBound biasBound ε σ))
    (href :
      (initializationProbabilitySpace (2 + m) (1 + s) :
        Measure (InitializationCoordinate (2 + m) (1 + s) → ℝ)).real
        (initializationOuterFeatureMatrixFiberTargetBasisTestPopulationReferenceBadEvent
          target (2 + m) (1 + s) epsilon) ≤ failure) :
    lower - failure ≤
      (initializationProbabilitySpace (2 + m) (1 + s) :
        Measure (InitializationCoordinate (2 + m) (1 + s) → ℝ)).real
        ((nonAmplitudeEnvironmentTuple (2 + m) (1 + s)) ⁻¹'
          target.directTaylorCompressionTargetGramDetLowerEvent M
            (target.directTaylorActualReferenceDeterminantThreshold
              (2 + m) (1 + s)
              ((initializationOuterFeatureMatrixFiberTargetBasisTestPopulationReference
                target (2 + m) (1 + s)).det / 2)
              tolerance epsilon)) := by
  have hreference : 0 <
      (initializationOuterFeatureMatrixFiberTargetBasisTestPopulationReference
        target (2 + m) (1 + s)).det :=
    target.det_targetBasisTestPopulationReference_pos_of_centeredTargetL2Energy_pos m s henergy
  apply target.measureReal_preimage_directTaylorDetLower_lower_of_rowEnergy_and_actualReference
    (n := 2 + m) (r := 1 + s) (by omega) N nodeBound energyBound biasBound ε σ hN hσ M
    tolerance epsilon
    ((initializationOuterFeatureMatrixFiberTargetBasisTestPopulationReference
      target (2 + m) (1 + s)).det / 2)
    hcertificate (by linarith) hrow href

end RealTrigPolynomial

end

end MMNNTrain
