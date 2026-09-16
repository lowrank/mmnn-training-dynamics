import MMNNTrain.InitializationCauchyPositiveReferenceRelativeBandProbability
import MMNNTrain.InitializationCauchyRawJointProbability

/-!
The rank-relative Cauchy/reference determinant charge joined to a residual shell.
-/

namespace MMNNTrain

open MeasureTheory Set

noncomputable section

namespace RealTrigPolynomial

/-- The relative-band positive-reference Cauchy determinant ledger and any
projected-high shell lower bound give a literal joint probability bound. -/
theorem fullEntryDirectTaylorHighShell_inter_rawTargetGramDet_measure_lower_of_relativeBandCauchy
    (target : RealTrigPolynomial) (m s N : ℕ)
    (henergy : 0 < target.centeredTargetL2Energy)
    (B A W H delta tau highRadius amplitudeRadius residualFloor : ℝ)
    (nodeBound energyBound biasBound sourceEpsilon sigma : ℝ)
    (hN : 0 < N) (hnodeBound : 0 < nodeBound) (henergyBound : 0 ≤ energyBound)
    (hbiasBound : 0 ≤ biasBound) (hsourceEpsilon : 0 ≤ sourceEpsilon) (hsigma : 0 ≤ sigma)
    (M : ℕ) (tolerance : ℝ)
    (hcertificate :
      InitializationComplexDiskLatticeFullHiddenOuterRowEnergyFeatureDirectTaylorExplicitTailDegreeCertificate
        (2 + m) (1 + s) N energyBound sourceEpsilon sigma M tolerance)
    (k : Fin (2 + m)) (relativeBandDelta eta referenceTau epsilon rho : ℝ)
    (hrelativeBandDelta : 0 ≤ relativeBandDelta)
    (hrelativeBandDelta_lt_one : relativeBandDelta < 1)
    (hrelativeBandDelta_rank : 2 / (9 * ((1 + s : ℕ) : ℝ) + 2) ≤ relativeBandDelta)
    (heta : 0 ≤ eta) (hrefTau : 0 ≤ referenceTau) (hepsilon : 0 ≤ epsilon)
    (hbudget : target.centeredTargetL2BasisRepresentativeEnvelope ^ 2 *
      (initializationOuterFeatureMatrixFiberGaussianChordRelativeBandProfileMeshDeviation
          (2 + m) relativeBandDelta eta +
        initializationOuterFeatureMatrixFiberGaussianChordReferenceAbsTailMeshExcess
          (2 + m) (1 + s) N referenceTau) ≤ rho)
    {shellLower : ℝ}
    (hshell : shellLower ≤
      (initializationProbabilitySpace (2 + m) (1 + s) :
        Measure (InitializationCoordinate (2 + m) (1 + s) → ℝ)).real
        (fullEntryDirectTaylorHighResidualShellEvent target B A W H delta tau
          highRadius amplitudeRadius residualFloor)) :
    shellLower - cauchyRowEnergyFailure (2 + m) (1 + s) N
        nodeBound energyBound biasBound sourceEpsilon sigma -
      target.targetBasisTestPopulationReferenceRelativeBandFailure (2 + m) (1 + s) N
        relativeBandDelta eta referenceTau epsilon ≤
      (initializationProbabilitySpace (2 + m) (1 + s) :
        Measure (InitializationCoordinate (2 + m) (1 + s) → ℝ)).real
        (fullEntryDirectTaylorHighResidualShellEvent target B A W H delta tau
          highRadius amplitudeRadius residualFloor ∩
          target.initializationDirectTaylorCompressionTargetGramDetLowerEvent M
            (target.directTaylorActualReferenceDeterminantThreshold (2 + m) (1 + s)
              ((initializationOuterFeatureMatrixFiberTargetBasisTestPopulationReference
                target (2 + m) (1 + s)).det / 2)
              tolerance (epsilon + rho))) := by
  have hdeterminant :=
    target.measureReal_preimage_directTaylorDetLower_lower_of_relativeBandTails
      m s N henergy nodeBound energyBound biasBound sourceEpsilon sigma hN hnodeBound
      henergyBound hbiasBound hsourceEpsilon hsigma M tolerance hcertificate k relativeBandDelta
      eta referenceTau epsilon rho hrelativeBandDelta hrelativeBandDelta_lt_one
      hrelativeBandDelta_rank heta hrefTau hepsilon hbudget
  have hinter := target.fullEntryDirectTaylorHighShell_inter_rawTargetGramDet_measure_lower_of_lower
    B A W H delta tau highRadius amplitudeRadius residualFloor
    (target.directTaylorActualReferenceDeterminantThreshold (2 + m) (1 + s)
      ((initializationOuterFeatureMatrixFiberTargetBasisTestPopulationReference
        target (2 + m) (1 + s)).det / 2)
      tolerance (epsilon + rho)) M hshell hdeterminant
  convert hinter using 1
  ring

end RealTrigPolynomial

end

end MMNNTrain
