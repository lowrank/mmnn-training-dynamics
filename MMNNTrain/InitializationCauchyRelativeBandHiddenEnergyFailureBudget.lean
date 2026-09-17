import MMNNTrain.InitializationCauchyPositiveReferenceRelativeBandHiddenEnergyProbability

/-!
An arbitrarily small calibrated relative-band hidden-energy failure is exposed
as the exact probability budget in the Cauchy determinant interface.
-/

namespace MMNNTrain

open MeasureTheory Set

noncomputable section

namespace RealTrigPolynomial

/-- The existing Cauchy determinant lower bound accepts any strictly larger
explicit failure budget. -/
theorem measureReal_preimage_directTaylorDetLower_lower_of_relativeBandHiddenEnergyFailure_lt
    (target : RealTrigPolynomial) (m s N : ℕ)
    (henergy : 0 < target.centeredTargetL2Energy)
    (nodeBound energyBound biasBound sourceEpsilon sigma : ℝ)
    (hN : 0 < N) (hnodeBound : 0 < nodeBound) (henergyBound : 0 ≤ energyBound)
    (hbiasBound : 0 ≤ biasBound) (hsourceEpsilon : 0 ≤ sourceEpsilon) (hsigma : 0 ≤ sigma)
    (M : ℕ) (tolerance : ℝ)
    (hcertificate :
      InitializationComplexDiskLatticeFullHiddenOuterRowEnergyFeatureDirectTaylorExplicitTailDegreeCertificate
        (2 + m) (1 + s) N energyBound sourceEpsilon sigma M tolerance)
    (k : Fin (2 + m)) (delta eta epsilon rho failureBudget q : ℝ)
    (hdelta : 0 ≤ delta) (hdelta_lt_one : delta < 1)
    (hdelta_rank : 2 / (9 * ((1 + s : ℕ) : ℝ) + 2) ≤ delta)
    (heta : 0 ≤ eta) (hepsilon : 0 ≤ epsilon)
    (hfailureBudget : 0 < failureBudget)
    (hfailureBudget_le : failureBudget ≤ 4 * ((2 + m : ℕ) : ℝ) * ((1 + s : ℕ) : ℝ))
    (hbudget : target.centeredTargetL2BasisRepresentativeEnvelope ^ 2 *
      (initializationOuterFeatureMatrixFiberGaussianChordRelativeBandProfileMeshDeviation
          (2 + m) delta eta +
        initializationOuterFeatureMatrixFiberGaussianChordReferenceAbsTailMeshExcess
          (2 + m) (1 + s) N
          (initializationAllHiddenWeightRowEnergyThreshold (2 + m) (1 + s) failureBudget)) ≤ rho)
    (hfailure : target.targetBasisTestPopulationReferenceRelativeBandHiddenEnergyFailure
      (2 + m) (1 + s) N delta eta epsilon failureBudget < q) :
    1 - cauchyRowEnergyFailure (2 + m) (1 + s) N
        nodeBound energyBound biasBound sourceEpsilon sigma - q ≤
      (initializationProbabilitySpace (2 + m) (1 + s) :
        Measure (InitializationCoordinate (2 + m) (1 + s) → ℝ)).real
        ((nonAmplitudeEnvironmentTuple (2 + m) (1 + s)) ⁻¹'
          target.directTaylorCompressionTargetGramDetLowerEvent M
            (target.directTaylorActualReferenceDeterminantThreshold
              (2 + m) (1 + s)
              ((initializationOuterFeatureMatrixFiberTargetBasisTestPopulationReference
                target (2 + m) (1 + s)).det / 2)
              tolerance (epsilon + rho))) := by
  have hbase := target.measureReal_preimage_directTaylorDetLower_lower_of_relativeBandHiddenEnergyTails
    m s N henergy nodeBound energyBound biasBound sourceEpsilon sigma hN hnodeBound
      henergyBound hbiasBound hsourceEpsilon hsigma M tolerance hcertificate k delta eta epsilon rho
      failureBudget hdelta hdelta_lt_one hdelta_rank heta hepsilon hfailureBudget
      hfailureBudget_le hbudget
  linarith

end RealTrigPolynomial

end

end MMNNTrain
