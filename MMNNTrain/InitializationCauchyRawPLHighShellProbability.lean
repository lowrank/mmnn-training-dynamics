import MMNNTrain.InitializationCauchyRawPLHighShell

/-!
The Cauchy source/reference/high-shell event is converted directly into the
literal initialized population-gradient PL event.  This is a probability
transport only: it intentionally makes no stopped-trajectory assertion.
-/

namespace MMNNTrain

open MeasureTheory Set

noncomputable section

namespace RealTrigPolynomial

/-- The literal initial PL event supplied by the Cauchy/reference raw
direct-Taylor argument. -/
def initializationCauchyRawPLHighShellEvent
    (target : RealTrigPolynomial) (n r : ℕ)
    (d tolerance referenceEpsilon relativeError : ℝ) : Set (InitializationCoordinate n r → ℝ) :=
  {z |
    (n : ℝ) *
        (2 * ((target.directTaylorActualReferenceDeterminantThreshold
          n r d tolerance referenceEpsilon /
          ((1 + tolerance) ^ 2 * (1 + target.centeredTargetL2Energy) *
            max 1 target.centeredTargetL2Energy) -
          (2 * tolerance + tolerance ^ 2)) *
          (1 - relativeError) ^ 2 - 2 * relativeError)) *
        populationLoss (decodeInitialization z).1 (decodeInitialization z).2 target.eval ≤
      trainableNormSq
        (populationGradient (decodeInitialization z).1 (decodeInitialization z).2 target.eval)}

/-- The three-way Cauchy source/reference/high-shell event is contained in
the concrete initialized raw-PL event. -/
theorem cauchyRawPLHighShellEvent_subset
    (target : RealTrigPolynomial) {n r : ℕ} (hn : n ≠ 0)
    (N : ℕ) (nodeBound energyBound biasBound sourceEpsilon cauchySigma : ℝ)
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
      relativeError * residualFloor) :
    ((initializationComplexDiskLatticeFullHiddenOuterRowEnergyFeatureGoodEvent
        n r 7 N nodeBound energyBound biasBound sourceEpsilon cauchySigma ∩
        (initializationOuterFeatureMatrixFiberTargetBasisTestPopulationReferenceBadEvent
          target n r referenceEpsilon)ᶜ) ∩
        fullEntryDirectTaylorHighResidualShellEvent target B A W H sourceDelta tau
          highRadius amplitudeRadius residualFloor) ⊆
      initializationCauchyRawPLHighShellEvent target n r d tolerance referenceEpsilon
        relativeError := by
  intro z hz
  change
    (n : ℝ) *
        (2 * ((target.directTaylorActualReferenceDeterminantThreshold
          n r d tolerance referenceEpsilon /
          ((1 + tolerance) ^ 2 * (1 + target.centeredTargetL2Energy) *
            max 1 target.centeredTargetL2Energy) -
          (2 * tolerance + tolerance ^ 2)) *
          (1 - relativeError) ^ 2 - 2 * relativeError)) *
        populationLoss (decodeInitialization z).1 (decodeInitialization z).2 target.eval ≤
      trainableNormSq
        (populationGradient (decodeInitialization z).1 (decodeInitialization z).2 target.eval)
  exact target.populationGradient_pl_of_rowEnergy_actualReference_and_fullEntryHighShell
    hn z N nodeBound energyBound biasBound sourceEpsilon cauchySigma hN hcauchySigma M
      tolerance referenceEpsilon d hcertificate hdet hthreshold relativeError
      hrelativeError_nonneg hrelativeError hcoefficient B A W H sourceDelta tau highRadius
      amplitudeRadius residualFloor hH hW hsourceDelta htau hshellBudget hz

/-- Any lower bound for the three-way Cauchy source/reference/high-shell
event is also a lower bound for the initialized raw-PL event. -/
theorem measureReal_cauchyRawPLHighShellEvent_lower
    (target : RealTrigPolynomial) {n r : ℕ} (hn : n ≠ 0)
    (N : ℕ) (nodeBound energyBound biasBound sourceEpsilon cauchySigma : ℝ)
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
    {lower : ℝ}
    (hlower : lower ≤
      (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).real
        ((initializationComplexDiskLatticeFullHiddenOuterRowEnergyFeatureGoodEvent
          n r 7 N nodeBound energyBound biasBound sourceEpsilon cauchySigma ∩
          (initializationOuterFeatureMatrixFiberTargetBasisTestPopulationReferenceBadEvent
            target n r referenceEpsilon)ᶜ) ∩
          fullEntryDirectTaylorHighResidualShellEvent target B A W H sourceDelta tau
            highRadius amplitudeRadius residualFloor)) :
    lower ≤
      (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).real
        (initializationCauchyRawPLHighShellEvent target n r d tolerance referenceEpsilon
          relativeError) := by
  calc
    lower ≤
        (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).real
          ((initializationComplexDiskLatticeFullHiddenOuterRowEnergyFeatureGoodEvent
            n r 7 N nodeBound energyBound biasBound sourceEpsilon cauchySigma ∩
            (initializationOuterFeatureMatrixFiberTargetBasisTestPopulationReferenceBadEvent
              target n r referenceEpsilon)ᶜ) ∩
            fullEntryDirectTaylorHighResidualShellEvent target B A W H sourceDelta tau
              highRadius amplitudeRadius residualFloor) := hlower
    _ ≤
        (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).real
          (initializationCauchyRawPLHighShellEvent target n r d tolerance referenceEpsilon
            relativeError) := by
      apply measureReal_mono
      exact
        target.cauchyRawPLHighShellEvent_subset
          hn N nodeBound energyBound biasBound sourceEpsilon cauchySigma hN hcauchySigma M
          tolerance referenceEpsilon d hcertificate hdet hthreshold relativeError
          hrelativeError_nonneg hrelativeError hcoefficient B A W H sourceDelta tau highRadius
          amplitudeRadius residualFloor hH hW hsourceDelta htau hshellBudget
      exact measure_ne_top _ _

end RealTrigPolynomial

end

end MMNNTrain
