import MMNNTrain.InitializationCauchyPositiveReferenceDeterminantExplicitProbability
import MMNNTrain.InitializationOuterFeatureMatrixFiberTargetBasisTestRelativeReferenceTail

/-!
The rank-relative reference tail in the positive-reference Cauchy ledger.
-/

namespace MMNNTrain

open MeasureTheory Set

noncomputable section

namespace RealTrigPolynomial

/-- The four-entry bounded actual-reference charge from the rank-relative
Gaussian-chord tail. -/
def targetBasisTestPopulationReferenceRelativeBandFailure
    (target : RealTrigPolynomial) (n r N : ℕ)
    (delta eta tau epsilon : ℝ) : ℝ :=
  8 * Real.exp (-epsilon ^ 2 / (2 * ∑ _k : Fin n,
    boundedIntervalSubgaussianVariance
      (-target.outerFeatureMatrixFiberTargetBasisTestGramEntryEnvelope n)
      (target.outerFeatureMatrixFiberTargetBasisTestGramEntryEnvelope n))) +
    (((N + 1 : ℕ) : ℝ) ^ 2 *
      initializationOuterFeatureMatrixFiberGaussianChordRelativeBandReferenceTailRankCharge
        n r delta eta + 2 * (r : ℝ) * (n : ℝ) * Real.exp (-(3 * tau / 2)))

/-- Positive centered target energy, the row-energy Cauchy event, and the
relative-band actual-reference tail give one raw determinant lower bound. -/
theorem measureReal_preimage_directTaylorDetLower_lower_of_relativeBandTails
    (target : RealTrigPolynomial) (m s N : ℕ)
    (henergy : 0 < target.centeredTargetL2Energy)
    (nodeBound energyBound biasBound sourceEpsilon sigma : ℝ)
    (hN : 0 < N) (hnodeBound : 0 < nodeBound) (henergyBound : 0 ≤ energyBound)
    (hbiasBound : 0 ≤ biasBound) (hsourceEpsilon : 0 ≤ sourceEpsilon) (hsigma : 0 ≤ sigma)
    (M : ℕ) (tolerance : ℝ)
    (hcertificate :
      InitializationComplexDiskLatticeFullHiddenOuterRowEnergyFeatureDirectTaylorExplicitTailDegreeCertificate
        (2 + m) (1 + s) N energyBound sourceEpsilon sigma M tolerance)
    (k : Fin (2 + m)) (delta eta tau epsilon rho : ℝ)
    (hdelta : 0 ≤ delta) (hdelta_lt_one : delta < 1)
    (hdelta_rank : 2 / (9 * ((1 + s : ℕ) : ℝ) + 2) ≤ delta)
    (heta : 0 ≤ eta) (htau : 0 ≤ tau) (hepsilon : 0 ≤ epsilon)
    (hbudget : target.centeredTargetL2BasisRepresentativeEnvelope ^ 2 *
      (initializationOuterFeatureMatrixFiberGaussianChordRelativeBandProfileMeshDeviation
          (2 + m) delta eta +
        initializationOuterFeatureMatrixFiberGaussianChordReferenceAbsTailMeshExcess
          (2 + m) (1 + s) N tau) ≤ rho) :
    1 - cauchyRowEnergyFailure (2 + m) (1 + s) N
        nodeBound energyBound biasBound sourceEpsilon sigma -
      target.targetBasisTestPopulationReferenceRelativeBandFailure (2 + m) (1 + s) N
        delta eta tau epsilon ≤
      (initializationProbabilitySpace (2 + m) (1 + s) :
        Measure (InitializationCoordinate (2 + m) (1 + s) → ℝ)).real
        ((nonAmplitudeEnvironmentTuple (2 + m) (1 + s)) ⁻¹'
          target.directTaylorCompressionTargetGramDetLowerEvent M
            (target.directTaylorActualReferenceDeterminantThreshold
              (2 + m) (1 + s)
              ((initializationOuterFeatureMatrixFiberTargetBasisTestPopulationReference
                target (2 + m) (1 + s)).det / 2)
              tolerance (epsilon + rho))) := by
  apply target.measureReal_preimage_directTaylorDetLower_lower_of_rowEnergy_and_centeredTargetEnergy
    m s henergy N nodeBound energyBound biasBound sourceEpsilon sigma hN hsigma M tolerance
    (epsilon + rho) hcertificate
  · simpa only [cauchyRowEnergyFailure, sub_sub] using
      initialization_complexDiskLatticeFullHiddenOuterRowEnergyFeatureGoodEvent_measureReal_lower
        (2 + m) (1 + s) 7 nodeBound energyBound biasBound N (by omega) (by omega)
        (by norm_num) hN hnodeBound henergyBound hbiasBound hsourceEpsilon hsigma
  · simpa only [targetBasisTestPopulationReferenceRelativeBandFailure] using
      measureReal_targetBasisTestPopulationReferenceBadEvent_le_relativeBand
        k (by omega) (by omega) hN target delta eta tau epsilon rho hdelta hdelta_lt_one
        hdelta_rank heta htau hepsilon hbudget

end RealTrigPolynomial

end

end MMNNTrain
