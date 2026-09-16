import MMNNTrain.InitializationCauchyPositiveReferenceRelativeBandProbability
import MMNNTrain.InitializationOuterFeatureMatrixFiberGaussianChordRelativeBandHiddenEnergyCalibration

/-!
The rank-relative Cauchy ledger with the hidden-row energy tail calibrated.
-/

namespace MMNNTrain

open MeasureTheory Set

noncomputable section

namespace RealTrigPolynomial

/-- The rank-relative actual-reference failure charge after selecting the
existing all-hidden-row energy threshold from a failure budget. -/
def targetBasisTestPopulationReferenceRelativeBandHiddenEnergyFailure
    (target : RealTrigPolynomial) (n r N : ℕ)
    (delta eta epsilon failureBudget : ℝ) : ℝ :=
  8 * Real.exp (-epsilon ^ 2 / (2 * ∑ _k : Fin n,
    boundedIntervalSubgaussianVariance
      (-target.outerFeatureMatrixFiberTargetBasisTestGramEntryEnvelope n)
      (target.outerFeatureMatrixFiberTargetBasisTestGramEntryEnvelope n))) +
    (((N + 1 : ℕ) : ℝ) ^ 2 *
      initializationOuterFeatureMatrixFiberGaussianChordRelativeBandReferenceTailRankCharge
        n r delta eta + failureBudget / 2)

/-- The calibrated all-hidden-row energy threshold removes `tau` from the
relative-band Cauchy determinant ledger. -/
theorem measureReal_preimage_directTaylorDetLower_lower_of_relativeBandHiddenEnergyTails
    (target : RealTrigPolynomial) (m s N : ℕ)
    (henergy : 0 < target.centeredTargetL2Energy)
    (nodeBound energyBound biasBound sourceEpsilon sigma : ℝ)
    (hN : 0 < N) (hnodeBound : 0 < nodeBound) (henergyBound : 0 ≤ energyBound)
    (hbiasBound : 0 ≤ biasBound) (hsourceEpsilon : 0 ≤ sourceEpsilon) (hsigma : 0 ≤ sigma)
    (M : ℕ) (tolerance : ℝ)
    (hcertificate :
      InitializationComplexDiskLatticeFullHiddenOuterRowEnergyFeatureDirectTaylorExplicitTailDegreeCertificate
        (2 + m) (1 + s) N energyBound sourceEpsilon sigma M tolerance)
    (k : Fin (2 + m)) (delta eta epsilon rho failureBudget : ℝ)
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
          (initializationAllHiddenWeightRowEnergyThreshold (2 + m) (1 + s) failureBudget)) ≤ rho) :
    1 - cauchyRowEnergyFailure (2 + m) (1 + s) N
        nodeBound energyBound biasBound sourceEpsilon sigma -
      target.targetBasisTestPopulationReferenceRelativeBandHiddenEnergyFailure
        (2 + m) (1 + s) N delta eta epsilon failureBudget ≤
      (initializationProbabilitySpace (2 + m) (1 + s) :
        Measure (InitializationCoordinate (2 + m) (1 + s) → ℝ)).real
        ((nonAmplitudeEnvironmentTuple (2 + m) (1 + s)) ⁻¹'
          target.directTaylorCompressionTargetGramDetLowerEvent M
            (target.directTaylorActualReferenceDeterminantThreshold
              (2 + m) (1 + s)
              ((initializationOuterFeatureMatrixFiberTargetBasisTestPopulationReference
                target (2 + m) (1 + s)).det / 2)
              tolerance (epsilon + rho))) := by
  have htau : 0 ≤ initializationAllHiddenWeightRowEnergyThreshold
      (2 + m) (1 + s) failureBudget :=
    initializationAllHiddenWeight_rowEnergyThreshold_nonneg
      (2 + m) (1 + s) (by omega) (by omega) hfailureBudget hfailureBudget_le
  have hledger :=
    target.measureReal_preimage_directTaylorDetLower_lower_of_relativeBandTails
      m s N henergy nodeBound energyBound biasBound sourceEpsilon sigma hN hnodeBound
      henergyBound hbiasBound hsourceEpsilon hsigma M tolerance hcertificate k delta eta
      (initializationAllHiddenWeightRowEnergyThreshold (2 + m) (1 + s) failureBudget)
      epsilon rho hdelta hdelta_lt_one hdelta_rank heta htau hepsilon hbudget
  rw [targetBasisTestPopulationReferenceRelativeBandFailure,
    initializationAllHiddenWeight_rowEnergyTail_charge_eq_half_failureBudget
      (2 + m) (1 + s) (by omega) (by omega) hfailureBudget] at hledger
  simpa only [targetBasisTestPopulationReferenceRelativeBandHiddenEnergyFailure] using hledger

end RealTrigPolynomial

end

end MMNNTrain
