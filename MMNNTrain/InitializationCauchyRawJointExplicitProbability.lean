import MMNNTrain.InitializationCauchyPositiveReferenceDeterminantExplicitProbability
import MMNNTrain.InitializationCauchyRawJointProbability

/-!
The explicit Cauchy/reference determinant charge joined to a residual shell.
-/

namespace MMNNTrain

open MeasureTheory Set

noncomputable section

namespace RealTrigPolynomial

/-- The explicit positive-reference Cauchy determinant ledger and any
projected-high shell lower bound give a literal joint probability bound. -/
theorem fullEntryDirectTaylorHighShell_inter_rawTargetGramDet_measure_lower_of_explicitCauchy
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
    (k : Fin (2 + m)) (profileEpsilon deviation referenceTau epsilon rho : ℝ)
    (hprofileEpsilon : 0 ≤ profileEpsilon) (hdeviation : 0 ≤ deviation)
    (hdeviation_lt_reference : ∀ x ∈ compactifiedChordSourceGrid N,
      ∀ y ∈ compactifiedChordSourceGrid N,
        deviation < initializationOuterFeatureMatrixFiberGaussianChordReferenceKernel
          (2 + m) (1 + s) x y)
    (hbudget : target.centeredTargetL2BasisRepresentativeEnvelope ^ 2 *
      (deviation + initializationOuterFeatureMatrixFiberGaussianChordReferenceAbsTailMeshExcess
        (2 + m) (1 + s) N referenceTau) ≤ rho)
    (hrefTau : 0 ≤ referenceTau) (hepsilon : 0 ≤ epsilon)
    {shellLower : ℝ}
    (hshell : shellLower ≤
      (initializationProbabilitySpace (2 + m) (1 + s) :
        Measure (InitializationCoordinate (2 + m) (1 + s) → ℝ)).real
        (fullEntryDirectTaylorHighResidualShellEvent target B A W H delta tau
          highRadius amplitudeRadius residualFloor)) :
    shellLower - cauchyRowEnergyFailure (2 + m) (1 + s) N
        nodeBound energyBound biasBound sourceEpsilon sigma -
      target.targetBasisTestPopulationReferenceFailure (2 + m) (1 + s) N
        profileEpsilon deviation referenceTau epsilon ≤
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
    target.measureReal_preimage_directTaylorDetLower_lower_of_explicitTails
      m s N henergy nodeBound energyBound biasBound sourceEpsilon sigma hN hnodeBound
      henergyBound hbiasBound hsourceEpsilon hsigma M tolerance hcertificate k profileEpsilon
      deviation referenceTau epsilon rho hprofileEpsilon hdeviation hdeviation_lt_reference
      hbudget hrefTau hepsilon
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
