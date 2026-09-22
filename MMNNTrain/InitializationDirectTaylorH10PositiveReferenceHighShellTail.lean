import MMNNTrain.InitializationDirectTaylorH10ActualCovarianceHighShellReferenceDetTail
import MMNNTrain.InitializationDirectTaylorPositivePopulationReference

/-!
The residual-shell direct-Taylor `H^10` covariance ledger on the nonconstant
target branch.

This module only specializes the existing reference-determinant tail to the
width/rank regime where positive centered target energy proves strict
positivity of the deterministic reference.
-/

namespace MMNNTrain

open MeasureTheory Set

noncomputable section

namespace RealTrigPolynomial

/-- The explicit determinant-reference charge in the shell-first direct-Taylor
`H^10` covariance ledger. -/
def directTaylorH10ReferenceDetTailFailure
    (target : RealTrigPolynomial) (n r N : ℕ)
    (referenceDelta referenceEta referenceTau referenceEpsilon : ℝ) : ℝ :=
  8 * Real.exp (-referenceEpsilon ^ 2 /
    (2 * ∑ _k : Fin n, boundedIntervalSubgaussianVariance
      (-target.outerFeatureMatrixFiberTargetBasisTestGramEntryEnvelope n)
      (target.outerFeatureMatrixFiberTargetBasisTestGramEntryEnvelope n))) +
    (((N + 1 : ℕ) : ℝ) ^ 2 *
      initializationOuterFeatureMatrixFiberGaussianChordRelativeBandReferenceTailRankCharge
        n r referenceDelta referenceEta +
      2 * (r : ℝ) * (n : ℝ) * Real.exp (-(3 * referenceTau / 2)))

/-- Positive centered target energy supplies the strict reference-determinant
premise in the shell-first direct-Taylor `H^10` covariance ledger. -/
theorem measureReal_directTaylorH10HighShell_lower_of_centeredTargetL2Energy_pos
    (m s M N : ℕ) (target : RealTrigPolynomial) (k : Fin (2 + m))
    (hN : 0 < N) (henergy : 0 < target.centeredTargetL2Energy)
    (referenceDelta referenceEta referenceTau referenceEpsilon referenceRho : ℝ)
    (hreferenceDelta : 0 ≤ referenceDelta) (hreferenceDelta_lt_one : referenceDelta < 1)
    (hreferenceDelta_rank : 2 / (9 * ((1 + s : ℕ) : ℝ) + 2) ≤ referenceDelta)
    (hreferenceEta : 0 ≤ referenceEta) (hreferenceTau : 0 ≤ referenceTau)
    (hreferenceEpsilon : 0 ≤ referenceEpsilon)
    (hreferenceBudget : target.centeredTargetL2BasisRepresentativeEnvelope ^ 2 *
      (initializationOuterFeatureMatrixFiberGaussianChordRelativeBandProfileMeshDeviation
          (2 + m) referenceDelta referenceEta +
        initializationOuterFeatureMatrixFiberGaussianChordReferenceAbsTailMeshExcess
          (2 + m) (1 + s) N referenceTau) ≤ referenceRho)
    (B A W H strictTau covarianceHighRadius covarianceComplementRadius : ℝ)
    (shellDelta sourceTau projectionHighRadius amplitudeRadius residualFloor : ℝ)
    {residualFailure highFailure complementFailure : ℝ}
    (hresidual : 1 - residualFailure ≤
      (initializationProbabilitySpace (2 + m) (1 + s) :
        Measure (InitializationCoordinate (2 + m) (1 + s) → ℝ)).real
        (fullEntryDirectTaylorHighResidualShellEvent target B A W H shellDelta sourceTau
          projectionHighRadius amplitudeRadius residualFloor))
    (hhigh :
      (initializationProbabilitySpace (2 + m) (1 + s) :
        Measure (InitializationCoordinate (2 + m) (1 + s) → ℝ)).real
        (initializationDirectTaylorH10StrictHighSourceTailEvent (2 + m) (1 + s) M strictTau
          covarianceHighRadius) ≤ highFailure)
    (hcomplement :
      (initializationProbabilitySpace (2 + m) (1 + s) :
        Measure (InitializationCoordinate (2 + m) (1 + s) → ℝ)).real
        (initializationDirectTaylorH10StrictComplementSourceTailEvent (2 + m) (1 + s) M
          strictTau covarianceComplementRadius) ≤ complementFailure) :
    1 - (residualFailure + highFailure + complementFailure +
      target.directTaylorH10ReferenceDetTailFailure (2 + m) (1 + s) N
        referenceDelta referenceEta referenceTau referenceEpsilon) ≤
      (initializationProbabilitySpace (2 + m) (1 + s) :
        Measure (InitializationCoordinate (2 + m) (1 + s) → ℝ)).real
        (initializationDirectTaylorH10ActualCovarianceHighShellGoodEvent target (2 + m) (1 + s) M
          B A W H strictTau covarianceHighRadius covarianceComplementRadius
          ((initializationOuterFeatureMatrixFiberTargetBasisTestPopulationReference
              target (2 + m) (1 + s)).det / 2 -
            finiteTwoDeterminantEntrywiseLoss
              (initializationOuterFeatureMatrixFiberTargetBasisTestPopulationReference
                target (2 + m) (1 + s))
              (referenceEpsilon + referenceRho))
          shellDelta sourceTau projectionHighRadius amplitudeRadius residualFloor) := by
  have hreference : 0 <
      (initializationOuterFeatureMatrixFiberTargetBasisTestPopulationReference
        target (2 + m) (1 + s)).det :=
    target.det_directTaylorTargetBasisTestPopulationReference_pos_of_centeredTargetL2Energy_pos
      m s henergy
  simpa only [directTaylorH10ReferenceDetTailFailure] using
    measureReal_directTaylorH10HighShell_lower_of_referenceDetTail
      target k (by omega) (by omega) hN referenceDelta referenceEta referenceTau
      referenceEpsilon referenceRho hreferenceDelta hreferenceDelta_lt_one
      hreferenceDelta_rank hreferenceEta hreferenceTau hreferenceEpsilon hreferenceBudget
      hreference B A W H strictTau covarianceHighRadius covarianceComplementRadius shellDelta
      sourceTau projectionHighRadius amplitudeRadius residualFloor hresidual hhigh hcomplement

end RealTrigPolynomial

end

end MMNNTrain
