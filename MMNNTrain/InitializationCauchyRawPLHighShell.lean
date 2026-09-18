import MMNNTrain.InitializationCauchyActualReferenceRawPL
import MMNNTrain.InitializationTargetProjectionDirectTaylorHighShellBridge

/-!
The Cauchy/raw-determinant first-kick route needs both its source-error event
and a relative residual event.  The latter is supplied here by the concrete
full-entry projected-high shell, rather than as a standalone premise.
-/

namespace MMNNTrain

open MeasureTheory Set

noncomputable section

namespace RealTrigPolynomial

/-- The row-energy Cauchy/reference event together with a projected-high
residual shell gives the raw direct-Taylor initial PL inequality. -/
theorem populationGradient_pl_of_rowEnergy_actualReference_and_fullEntryHighShell
    (target : RealTrigPolynomial) {n r : ℕ} (hn : n ≠ 0)
    (z : InitializationCoordinate n r → ℝ) (N : ℕ)
    (nodeBound energyBound biasBound sourceEpsilon cauchySigma : ℝ)
    (hN : 0 < N) (hcauchySigma : 0 ≤ cauchySigma)
    (M : ℕ) (tolerance referenceEpsilon d : ℝ)
    (hcertificate :
      InitializationComplexDiskLatticeFullHiddenOuterRowEnergyFeatureDirectTaylorExplicitTailDegreeCertificate
        n r N energyBound sourceEpsilon cauchySigma M tolerance)
    (hdet : d ≤
      (initializationOuterFeatureMatrixFiberTargetBasisTestPopulationReference target n r).det)
    (hthreshold : 0 ≤ target.directTaylorActualReferenceDeterminantThreshold
      n r d tolerance referenceEpsilon)
    (relativeError : ℝ) (hrelativeError_nonneg : 0 ≤ relativeError)
    (hrelativeError : relativeError < 1)
    (hcoefficient : 0 ≤
      target.directTaylorActualReferenceDeterminantThreshold n r d tolerance referenceEpsilon /
        ((1 + tolerance) ^ 2 * (1 + target.centeredTargetL2Energy) *
          max 1 target.centeredTargetL2Energy) - (2 * tolerance + tolerance ^ 2))
    (B A W H sourceDelta tau highRadius amplitudeRadius residualFloor : ℝ)
    (hH : 0 ≤ H) (hW : 0 ≤ W) (hsourceDelta : 0 < sourceDelta) (htau : 0 < tau)
    (hshellBudget : highRadius + (sourceDelta + tau) * amplitudeRadius ≤
      relativeError * residualFloor)
    (hz : z ∈
      (initializationComplexDiskLatticeFullHiddenOuterRowEnergyFeatureGoodEvent
        n r 7 N nodeBound energyBound biasBound sourceEpsilon cauchySigma ∩
        (initializationOuterFeatureMatrixFiberTargetBasisTestPopulationReferenceBadEvent
          target n r referenceEpsilon)ᶜ) ∩
      fullEntryDirectTaylorHighResidualShellEvent target B A W H sourceDelta tau
        highRadius amplitudeRadius residualFloor) :
    (n : ℝ) *
        (2 * ((target.directTaylorActualReferenceDeterminantThreshold
          n r d tolerance referenceEpsilon /
          ((1 + tolerance) ^ 2 * (1 + target.centeredTargetL2Energy) *
            max 1 target.centeredTargetL2Energy) - (2 * tolerance + tolerance ^ 2)) *
          (1 - relativeError) ^ 2 - 2 * relativeError)) *
        populationLoss (decodeInitialization z).1 (decodeInitialization z).2 target.eval ≤
      trainableNormSq
        (populationGradient (decodeInitialization z).1 (decodeInitialization z).2 target.eval) := by
  have hresidual :=
    target.
      fullEntryDirectTaylorHighResidualShellEvent_subset_initialTargetProjectionRelativeResidualEvent
      B A W H sourceDelta tau highRadius amplitudeRadius residualFloor relativeError
      hH hW hn hsourceDelta htau hrelativeError_nonneg hshellBudget hz.2
  exact target.populationGradient_pl_of_rowEnergy_and_actualReference
    hn z N nodeBound energyBound biasBound sourceEpsilon cauchySigma hN hcauchySigma M
    tolerance referenceEpsilon d hcertificate hdet hthreshold relativeError
    hrelativeError_nonneg hrelativeError hcoefficient hresidual hz.1

end RealTrigPolynomial

end

end MMNNTrain
