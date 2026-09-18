import MMNNTrain.InitializationDirectTaylorH10ActualCovarianceHighShellProbability
import MMNNTrain.InitializationOuterFeatureMatrixFiberTargetBasisTestPositiveRelativeReferenceDeterminantTail

/-!
The existing finite two-target relative-reference determinant tail plugged
into the residual-shell-first direct-Taylor `H^10` covariance ledger.

This is only a transport layer: the relative-band mesh and reference-floor
parameters stay explicit.  It removes the formerly abstract target-Gram
failure input from the common event without claiming their eventual rate
calibration.
-/

namespace MMNNTrain

open MeasureTheory Set

noncomputable section

namespace RealTrigPolynomial

private abbrev targetReferenceDet (target : RealTrigPolynomial) (n r : ℕ) : ℝ :=
  (initializationOuterFeatureMatrixFiberTargetBasisTestPopulationReference target n r).det

/-- A positive deterministic target-reference determinant and its existing
relative-reference tail supply the determinant charge in the shell-first
actual-covariance event. -/
theorem
    measureReal_directTaylorH10HighShell_lower_of_referenceDetTail
    {n r M N : ℕ} (target : RealTrigPolynomial) (k : Fin n)
    (hn : n ≠ 0) (hr : 0 < r) (hN : 0 < N)
    (referenceDelta referenceEta referenceTau referenceEpsilon referenceRho : ℝ)
    (hreferenceDelta : 0 ≤ referenceDelta) (hreferenceDelta_lt_one : referenceDelta < 1)
    (hreferenceDelta_rank : 2 / (9 * (r : ℝ) + 2) ≤ referenceDelta)
    (hreferenceEta : 0 ≤ referenceEta) (hreferenceTau : 0 ≤ referenceTau)
    (hreferenceEpsilon : 0 ≤ referenceEpsilon)
    (hreferenceBudget : target.centeredTargetL2BasisRepresentativeEnvelope ^ 2 *
      (initializationOuterFeatureMatrixFiberGaussianChordRelativeBandProfileMeshDeviation
          n referenceDelta referenceEta +
        initializationOuterFeatureMatrixFiberGaussianChordReferenceAbsTailMeshExcess
          n r N referenceTau) ≤ referenceRho)
    (hreferenceDet : 0 < targetReferenceDet target n r)
    (B A W H strictTau covarianceHighRadius covarianceComplementRadius : ℝ)
    (shellDelta sourceTau projectionHighRadius amplitudeRadius residualFloor : ℝ)
    {residualFailure highFailure complementFailure : ℝ}
    (hresidual : 1 - residualFailure ≤
      (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).real
        (fullEntryDirectTaylorHighResidualShellEvent target B A W H shellDelta sourceTau
          projectionHighRadius amplitudeRadius residualFloor))
    (hhigh :
      (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).real
        (initializationDirectTaylorH10StrictHighSourceTailEvent n r M strictTau
          covarianceHighRadius) ≤ highFailure)
    (hcomplement :
      (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).real
        (initializationDirectTaylorH10StrictComplementSourceTailEvent n r M strictTau
          covarianceComplementRadius) ≤ complementFailure) :
    1 -
        (residualFailure + highFailure + complementFailure +
          (8 * Real.exp (-referenceEpsilon ^ 2 /
            (2 * ∑ _k : Fin n, boundedIntervalSubgaussianVariance
              (-target.outerFeatureMatrixFiberTargetBasisTestGramEntryEnvelope n)
              (target.outerFeatureMatrixFiberTargetBasisTestGramEntryEnvelope n))) +
            (((N + 1 : ℕ) : ℝ) ^ 2 *
              initializationOuterFeatureMatrixFiberGaussianChordRelativeBandReferenceTailRankCharge
                n r referenceDelta referenceEta +
              2 * (r : ℝ) * (n : ℝ) * Real.exp (-(3 * referenceTau / 2))))) ≤
      (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).real
        (initializationDirectTaylorH10ActualCovarianceHighShellGoodEvent target n r M
          B A W H strictTau covarianceHighRadius covarianceComplementRadius
          (targetReferenceDet target n r / 2 -
            finiteTwoDeterminantEntrywiseLoss
              (initializationOuterFeatureMatrixFiberTargetBasisTestPopulationReference target n r)
              (referenceEpsilon + referenceRho))
          shellDelta sourceTau projectionHighRadius amplitudeRadius residualFloor) := by
  let determinantFailure : ℝ :=
    8 * Real.exp (-referenceEpsilon ^ 2 /
      (2 * ∑ _k : Fin n, boundedIntervalSubgaussianVariance
        (-target.outerFeatureMatrixFiberTargetBasisTestGramEntryEnvelope n)
        (target.outerFeatureMatrixFiberTargetBasisTestGramEntryEnvelope n))) +
      (((N + 1 : ℕ) : ℝ) ^ 2 *
        initializationOuterFeatureMatrixFiberGaussianChordRelativeBandReferenceTailRankCharge
          n r referenceDelta referenceEta +
        2 * (r : ℝ) * (n : ℝ) * Real.exp (-(3 * referenceTau / 2)))
  have hdeterminant :
      (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).real
        (initializationOuterFeatureMatrixFiberTargetBasisTestReferenceDetLowerEvent target n r
          (targetReferenceDet target n r / 2 -
            finiteTwoDeterminantEntrywiseLoss
              (initializationOuterFeatureMatrixFiberTargetBasisTestPopulationReference target n r)
              (referenceEpsilon + referenceRho)) )ᶜ ≤ determinantFailure := by
    simpa only [determinantFailure] using
      measureReal_targetBasisTestReferenceDetLowerEvent_compl_le_of_reference_det_pos
        k hn hr hN target referenceDelta referenceEta referenceTau referenceEpsilon referenceRho
        hreferenceDelta hreferenceDelta_lt_one hreferenceDelta_rank hreferenceEta hreferenceTau
        hreferenceEpsilon hreferenceBudget hreferenceDet
  have hledger :=
    measureReal_initializationDirectTaylorH10ActualCovarianceHighShellGoodEvent_lower_of_shell
      target B A W H strictTau covarianceHighRadius covarianceComplementRadius
      (targetReferenceDet target n r / 2 -
        finiteTwoDeterminantEntrywiseLoss
          (initializationOuterFeatureMatrixFiberTargetBasisTestPopulationReference target n r)
          (referenceEpsilon + referenceRho))
      shellDelta sourceTau projectionHighRadius amplitudeRadius residualFloor
      hresidual hhigh hcomplement hdeterminant
  calc
    1 -
        (residualFailure + highFailure + complementFailure +
          (8 * Real.exp (-referenceEpsilon ^ 2 /
            (2 * ∑ _k : Fin n, boundedIntervalSubgaussianVariance
              (-target.outerFeatureMatrixFiberTargetBasisTestGramEntryEnvelope n)
              (target.outerFeatureMatrixFiberTargetBasisTestGramEntryEnvelope n))) +
            (((N + 1 : ℕ) : ℝ) ^ 2 *
              initializationOuterFeatureMatrixFiberGaussianChordRelativeBandReferenceTailRankCharge
                n r referenceDelta referenceEta +
              2 * (r : ℝ) * (n : ℝ) * Real.exp (-(3 * referenceTau / 2))))) =
        1 - (residualFailure + highFailure + complementFailure + determinantFailure) := by
      rfl
    _ ≤ (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).real
        (initializationDirectTaylorH10ActualCovarianceHighShellGoodEvent target n r M
          B A W H strictTau covarianceHighRadius covarianceComplementRadius
          (targetReferenceDet target n r / 2 -
            finiteTwoDeterminantEntrywiseLoss
              (initializationOuterFeatureMatrixFiberTargetBasisTestPopulationReference target n r)
              (referenceEpsilon + referenceRho))
          shellDelta sourceTau projectionHighRadius amplitudeRadius residualFloor) := hledger

end RealTrigPolynomial

end

end MMNNTrain
