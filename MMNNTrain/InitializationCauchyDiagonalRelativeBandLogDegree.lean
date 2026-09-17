import MMNNTrain.InitializationCauchyDiagonalRelativeBandHandoff
import MMNNTrain.InitializationComplexDiskLatticeFullHiddenOuterRowEnergyFeatureDirectTaylorLogDegree

/-!
The direct diagonal Cauchy handoff has an implemented logarithmic Taylor
degree, so it need not retain a certificate premise at fixed parameters.
-/

namespace MMNNTrain

open MeasureTheory Set

noncomputable section

namespace RealTrigPolynomial

/-- The named fixed-parameter logarithmic degree discharges the Cauchy
certificate premise in the diagonal calibrated determinant-event bound. -/
theorem measureReal_diagonalDirectTaylorDetLower_lower_of_calibratedFailure_logDegree
    (target : RealTrigPolynomial) {t N : ℕ}
    (ht : 5 ≤ t) (henergy : 0 < target.centeredTargetL2Energy)
    (nodeBound energyBound biasBound sourceEpsilon sigma : ℝ)
    (hN : 0 < N) (hnodeBound : 0 < nodeBound) (henergyBound : 0 ≤ energyBound)
    (hbiasBound : 0 ≤ biasBound) (hsourceEpsilon : 0 ≤ sourceEpsilon) (hsigma : 0 ≤ sigma)
    (tolerance : ℝ) (htolerance : 0 < tolerance)
    (delta eta epsilon rho failureBudget q : ℝ)
    (hdelta : 0 ≤ delta) (hdelta_lt_one : delta < 1)
    (hdelta_rank : 2 / (9 * (t : ℝ) + 2) ≤ delta)
    (heta : 0 ≤ eta) (hepsilon : 0 ≤ epsilon)
    (hfailureBudget : 0 < failureBudget)
    (hfailureBudget_le : failureBudget ≤ 4 * (t : ℝ) * (t : ℝ))
    (hbudget : target.centeredTargetL2BasisRepresentativeEnvelope ^ 2 *
      (initializationOuterFeatureMatrixFiberGaussianChordRelativeBandProfileMeshDeviation
          t delta eta +
        initializationOuterFeatureMatrixFiberGaussianChordReferenceAbsTailMeshExcess
          t t N
          (initializationAllHiddenWeightRowEnergyThreshold t t failureBudget)) ≤ rho)
    (hfailure : target.targetBasisTestPopulationReferenceRelativeBandHiddenEnergyFailure
      t t N delta eta epsilon failureBudget < q) :
    1 - cauchyRowEnergyFailure t t N
        nodeBound energyBound biasBound sourceEpsilon sigma - q ≤
      (initializationProbabilitySpace t t :
        Measure (InitializationCoordinate t t → ℝ)).real
        ((nonAmplitudeEnvironmentTuple t t) ⁻¹'
          target.directTaylorCompressionTargetGramDetLowerEvent
            (initializationComplexDiskLatticeFullHiddenOuterRowEnergyFeatureDirectTaylorLogDegree
              t t N energyBound sourceEpsilon sigma tolerance)
            (target.directTaylorActualReferenceDeterminantThreshold t t
              ((initializationOuterFeatureMatrixFiberTargetBasisTestPopulationReference
                target t t).det / 2)
              tolerance (epsilon + rho))) := by
  let M := initializationComplexDiskLatticeFullHiddenOuterRowEnergyFeatureDirectTaylorLogDegree
    t t N energyBound sourceEpsilon sigma tolerance
  have hcertificate :
      InitializationComplexDiskLatticeFullHiddenOuterRowEnergyFeatureDirectTaylorExplicitTailDegreeCertificate
        t t N energyBound sourceEpsilon sigma M tolerance := by
    simpa only [M] using
      initializationComplexDiskLatticeFullHiddenOuterRowEnergyFeatureDirectTaylorExplicitTailDegreeCertificate_of_logDegree
        t t N energyBound sourceEpsilon sigma tolerance hsigma htolerance
  have hbase := target.measureReal_diagonalDirectTaylorDetLower_lower_of_calibratedFailure
    ht henergy nodeBound energyBound biasBound sourceEpsilon sigma hN hnodeBound henergyBound
      hbiasBound hsourceEpsilon hsigma M tolerance hcertificate delta eta epsilon rho failureBudget q
      hdelta hdelta_lt_one hdelta_rank heta hepsilon hfailureBudget hfailureBudget_le hbudget hfailure
  simpa only [M] using hbase

end RealTrigPolynomial

end

end MMNNTrain
