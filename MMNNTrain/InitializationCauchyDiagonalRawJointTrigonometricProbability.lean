import MMNNTrain.InitializationCauchyDiagonalRelativeBandLogDegree
import MMNNTrain.InitializationCauchyRawJointProbability
import MMNNTrain.InitializationTargetProjectionDirectTaylorHighShellProbability

/-!
The diagonal Cauchy determinant ledger and the trigonometric five-coordinate
residual-shell ledger have a common initialized probability space.  This file
joins those two already calibrated events without an independence assertion.
-/

namespace MMNNTrain

open MeasureTheory Set

noncomputable section

namespace RealTrigPolynomial

/-- The trigonometric lower-residual shell and diagonal Cauchy raw determinant
event have one explicit joint lower probability.  The remaining stopped
dynamics issue is deliberately not part of this finite initialization ledger.
-/
theorem fullEntryDirectTaylorHighShell_inter_rawTargetGramDet_measure_lower_of_trigonometricFive
    (target : RealTrigPolynomial) {t N : ℕ}
    (B A W H rowDetThreshold sourceDelta tau amplitudeCap residualFloor sourceSigma : ℝ)
    (hB : 0 ≤ B) (hA : 0 ≤ A) (hW : 0 ≤ W) (hH : 0 ≤ H)
    (hsourceDelta : 0 < sourceDelta) (htau : 0 < tau)
    (hsourceSigma : 0 < sourceSigma)
    (hsourceSigma_lower : sourceSigma ^ 2 ≤ rowDetThreshold / 1875)
    (hamplitudeCap : 0 ≤ amplitudeCap)
    (ht : 5 ≤ t) (henergy : 0 < target.centeredTargetL2Energy)
    (nodeBound energyBound biasBound sourceEpsilon cauchySigma : ℝ)
    (hN : 0 < N) (hnodeBound : 0 < nodeBound) (henergyBound : 0 ≤ energyBound)
    (hbiasBound : 0 ≤ biasBound) (hsourceEpsilon : 0 ≤ sourceEpsilon)
    (hcauchySigma : 0 ≤ cauchySigma)
    (tolerance : ℝ) (htolerance : 0 < tolerance)
    (relativeBandDelta eta epsilon rho failureBudget q : ℝ)
    (hrelativeBandDelta : 0 ≤ relativeBandDelta)
    (hrelativeBandDelta_lt_one : relativeBandDelta < 1)
    (hrelativeBandDelta_rank : 2 / (9 * (t : ℝ) + 2) ≤ relativeBandDelta)
    (heta : 0 ≤ eta) (hepsilon : 0 ≤ epsilon)
    (hfailureBudget : 0 < failureBudget)
    (hfailureBudget_le : failureBudget ≤ 4 * (t : ℝ) * (t : ℝ))
    (hbudget : target.centeredTargetL2BasisRepresentativeEnvelope ^ 2 *
      (initializationOuterFeatureMatrixFiberGaussianChordRelativeBandProfileMeshDeviation
          t relativeBandDelta eta +
        initializationOuterFeatureMatrixFiberGaussianChordReferenceAbsTailMeshExcess
          t t N (initializationAllHiddenWeightRowEnergyThreshold t t failureBudget)) ≤ rho)
    (hfailure : target.targetBasisTestPopulationReferenceRelativeBandHiddenEnergyFailure
      t t N relativeBandDelta eta epsilon failureBudget < q) :
    1 - (fullEntryGaussianFailureBudget t t B A W H +
      ((initializationProbabilitySpace t t : Measure (InitializationCoordinate t t → ℝ)).map
        (nonAmplitudeEnvironmentTuple t t)
        (sourceTrigonometricFiveOutputAnalysisRowGramDetEvent (n := t) (r := t)
          rowDetThreshold)ᶜ +
        (ENNReal.ofReal ((Real.sqrt (2 * Real.pi) * sourceSigma)⁻¹) *
          ENNReal.ofReal (2 * residualFloor)) ^ 5).toReal +
      ∑ _k : Fin t, 2 * Real.exp (-amplitudeCap ^ 2 / (2 * (1 / 3 : ℝ))) +
      cauchyRowEnergyFailure t t N nodeBound energyBound biasBound sourceEpsilon cauchySigma +
      q) ≤
      (initializationProbabilitySpace t t : Measure (InitializationCoordinate t t → ℝ)).real
        (fullEntryDirectTaylorHighResidualShellEvent target B A W H sourceDelta tau
          ((1 + sourceDelta + tau) * (Real.sqrt (t : ℝ) * amplitudeCap))
          (Real.sqrt (t : ℝ) * amplitudeCap) residualFloor ∩
          target.initializationDirectTaylorCompressionTargetGramDetLowerEvent
            (initializationComplexDiskLatticeFullHiddenOuterRowEnergyFeatureDirectTaylorLogDegree
              t t N energyBound sourceEpsilon cauchySigma tolerance)
            (target.directTaylorActualReferenceDeterminantThreshold t t
              ((initializationOuterFeatureMatrixFiberTargetBasisTestPopulationReference
                target t t).det / 2)
              tolerance (epsilon + rho))) := by
  have htpos : 0 < t := lt_of_lt_of_le (by norm_num) ht
  have htne : t ≠ 0 := Nat.ne_of_gt htpos
  have hshell := target.fullEntryDirectTaylorHighShell_prob_lower_of_trigonometricFiveRowGram
    B A W H rowDetThreshold sourceDelta tau amplitudeCap residualFloor sourceSigma
    hB hA hW hH htne hsourceDelta htau hsourceSigma hsourceSigma_lower hamplitudeCap
  have hdet := target.measureReal_diagonalDirectTaylorDetLower_lower_of_calibratedFailure_logDegree
    ht henergy nodeBound energyBound biasBound sourceEpsilon cauchySigma hN hnodeBound
      henergyBound hbiasBound hsourceEpsilon hcauchySigma tolerance htolerance relativeBandDelta
      eta epsilon rho failureBudget q hrelativeBandDelta hrelativeBandDelta_lt_one
      hrelativeBandDelta_rank heta hepsilon hfailureBudget hfailureBudget_le hbudget hfailure
  have hinter := target.fullEntryDirectTaylorHighShell_inter_rawTargetGramDet_measure_lower_of_lower
    B A W H sourceDelta tau
      ((1 + sourceDelta + tau) * (Real.sqrt (t : ℝ) * amplitudeCap))
      (Real.sqrt (t : ℝ) * amplitudeCap) residualFloor
      (target.directTaylorActualReferenceDeterminantThreshold t t
        ((initializationOuterFeatureMatrixFiberTargetBasisTestPopulationReference
          target t t).det / 2)
        tolerance (epsilon + rho))
      (initializationComplexDiskLatticeFullHiddenOuterRowEnergyFeatureDirectTaylorLogDegree
        t t N energyBound sourceEpsilon cauchySigma tolerance)
      hshell hdet
  convert hinter using 1 <;> ring

end RealTrigPolynomial

end

end MMNNTrain
