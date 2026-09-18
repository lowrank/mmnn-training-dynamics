import MMNNTrain.InitializationCauchyRawPLHighShell
import MMNNTrain.DistinctInitialRelativeTransportCalibrationCandidate

/-!
The Cauchy/reference raw determinant event and a projected-high full-entry
shell feed the existing deterministic stopped-ball raw-Taylor hitting bridge.
All scalar stopped-path conditions remain explicit.
-/

namespace MMNNTrain

open MeasureTheory Set

noncomputable section

namespace RealTrigPolynomial

/-- On the literal Cauchy source/reference/high-shell event, the Cauchy raw
Taylor certificate supplies the fixed Gram data needed by stopped-ball
hitting.  The initial shell defect and the transported stopped-ball defect
are deliberately separate: this is a deterministic eventwise bridge, not a
probability or scalar-selection result. -/
theorem initializationCauchyRawTaylorHighShellHitting
    (target : RealTrigPolynomial) {n r : ℕ}
    (B A W H residualFloor etaKick etaInfinity rho qTail epsilon : ℝ)
    (hB : 0 ≤ B) (hA : 0 ≤ A) (hW : 0 ≤ W) (hH : 0 ≤ H)
    (hInfinity : 0 < etaInfinity) (hKick : etaInfinity < etaKick) (hn : n ≠ 0)
    (hfirstKick : etaKick * fullEntryCandidateCurvatureCap target n r B A W etaKick ≤ 1)
    (hnmu : 0 < fullEntryResidualLocalStoppedBallPLConstant target n r B A W etaKick rho qTail)
    (hrate : etaInfinity *
      fullEntryResidualLocalStoppedBallPLConstant target n r B A W etaKick rho qTail / 2 ≤ 1)
    (hepsilon : 0 < epsilon) (z : InitializationCoordinate n r → ℝ)
    (hrho : 0 ≤ rho)
    (hbudget : 4 * fullEntryPostEntryEnergyCap target n B A * etaInfinity *
      initializedMMNNPaperHorizon target etaKick etaInfinity
        (fullEntryResidualLocalStoppedBallPLConstant target n r B A W etaKick rho qTail)
        epsilon z ≤ (3 * rho / 4) ^ 2)
    (hmargin : 4 * etaInfinity ^ 2 *
      (2 * fullEntryPostEntryTangentDiagonalCap target n r B A W etaKick rho *
        fullEntryPostEntryEnergyCap target n B A) ≤ (rho / 10) ^ 2)
    (hstable : 2 * etaInfinity *
      populationLossLineUniformCurvatureQuadraticConstant n
        (B + (etaKick * Real.sqrt (fullEntryGradientNormSqCap target n r B A W) + rho) +
          (n : ℝ) * (A +
            (etaKick * Real.sqrt (fullEntryGradientNormSqCap target n r B A W) + rho)) +
          target.coefficientSum)
        (A + (etaKick * Real.sqrt (fullEntryGradientNormSqCap target n r B A W) + rho))
        ((r : ℝ) * W ^ 2) ≤ 1)
    (N : ℕ) (nodeBound energyBound biasBound sourceEpsilon cauchySigma : ℝ)
    (hN : 0 < N) (hcauchySigma : 0 ≤ cauchySigma)
    (tolerance referenceEpsilon d : ℝ) (htolerance : 0 < tolerance)
    (hcertificate :
      InitializationComplexDiskLatticeFullHiddenOuterRowEnergyFeatureDirectTaylorExplicitTailDegreeCertificate
        n r N energyBound sourceEpsilon cauchySigma
          (fullEntryDirectTaylorExplicitTailLogDegree n r W H tolerance) tolerance)
    (hreferenceDet : d ≤
      (initializationOuterFeatureMatrixFiberTargetBasisTestPopulationReference target n r).det)
    (hthreshold : 0 ≤ target.directTaylorActualReferenceDeterminantThreshold
      n r d tolerance referenceEpsilon)
    (relativeError : ℝ) (hrelativeError_nonneg : 0 ≤ relativeError)
    (hrelativeError : relativeError < 1)
    (hcoefficient : 0 ≤
      target.directTaylorActualReferenceDeterminantThreshold n r d tolerance referenceEpsilon /
        ((1 + tolerance) ^ 2 * (1 + target.centeredTargetL2Energy) *
          max 1 target.centeredTargetL2Energy) - (2 * tolerance + tolerance ^ 2))
    (hqTail : qTail =
      (target.directTaylorActualReferenceDeterminantThreshold n r d tolerance referenceEpsilon /
        ((1 + tolerance) ^ 2 * (1 + target.centeredTargetL2Energy) *
          max 1 target.centeredTargetL2Energy) - (2 * tolerance + tolerance ^ 2)) *
          (1 - relativeError) ^ 2 - 2 * relativeError)
    (initialRelativeError : ℝ) (hinitialRelativeError_nonneg : 0 ≤ initialRelativeError)
    (tau highRadius amplitudeRadius : ℝ) (htau : 0 < tau)
    (hshellBudget : highRadius + (tolerance + tau) * amplitudeRadius ≤
      initialRelativeError * residualFloor)
    (residualCeiling : ℝ)
    (hceiling : ‖residualL2 (decodeInitialization z).1 (decodeInitialization z).2
      target.continuous_eval‖ ≤ residualCeiling)
    (hceilingBudget : 2 * initialRelativeError * residualCeiling ≤
      relativeError * residualFloor)
    (hmovementBudget : 6 * fullEntryResidualL2StoppedBallMovementCap n r A W
      (etaKick * Real.sqrt (fullEntryGradientNormSqCap target n r B A W) + 3 * rho / 4) ≤
        relativeError * residualFloor)
    (qEntry entryRadius : ℝ)
    (hqEntry : qEntry =
      (target.directTaylorActualReferenceDeterminantThreshold n r d tolerance referenceEpsilon /
        ((1 + tolerance) ^ 2 * (1 + target.centeredTargetL2Energy) *
          max 1 target.centeredTargetL2Energy) - (2 * tolerance + tolerance ^ 2)) *
          (1 - relativeError) ^ 2 - 2 * relativeError -
        2 * ((r : ℝ) * W *
          (2 * (n : ℝ) * |etaKick| * ((n : ℝ) * A * W) *
            (B + (n : ℝ) * A + target.coefficientSum))))
    (hentryRadius : 0 < entryRadius) (hentryMargin : 0 ≤ qEntry - 2 * entryRadius)
    (hentryScale :
      fullEntryResidualLocalStoppedBallPLConstant target n r B A W etaKick rho qTail *
          (1 + entryRadius) ^ 2 = 2 * (n : ℝ) * (qEntry - 2 * entryRadius))
    (hfloor :
      (n : ℝ) * A * ((r : ℝ) * W *
        (2 * (n : ℝ) * |etaKick| * ((n : ℝ) * A * W) *
          (B + (n : ℝ) * A + target.coefficientSum))) +
        ((n : ℝ) + 1) * |etaKick| * (B + (n : ℝ) * A + target.coefficientSum) ≤
      entryRadius * residualFloor)
    (hz : z ∈
      (initializationComplexDiskLatticeFullHiddenOuterRowEnergyFeatureGoodEvent
        n r 7 N nodeBound energyBound biasBound sourceEpsilon cauchySigma ∩
        (initializationOuterFeatureMatrixFiberTargetBasisTestPopulationReferenceBadEvent
          target n r referenceEpsilon)ᶜ) ∩
      fullEntryDirectTaylorHighResidualShellEvent target B A W H tolerance tau
        highRadius amplitudeRadius residualFloor) :
    HitsBy (initializedMMNNPostEntryLoss target etaKick etaInfinity z) epsilon
      (initializedMMNNPaperHorizon target etaKick etaInfinity
        (fullEntryResidualLocalStoppedBallPLConstant target n r B A W etaKick rho qTail)
        epsilon z) := by
  have hraw := target.mem_directTaylorDetLower_of_rowEnergy_and_actualReference
    hn z N nodeBound energyBound biasBound sourceEpsilon cauchySigma hN hcauchySigma
      (fullEntryDirectTaylorExplicitTailLogDegree n r W H tolerance) tolerance referenceEpsilon d
      hcertificate hreferenceDet hz.1
  change target.directTaylorActualReferenceDeterminantThreshold n r d tolerance referenceEpsilon ≤
    (target.directTaylorCompressionTargetGram (nonAmplitudeEnvironmentTuple n r z)
      (fullEntryDirectTaylorExplicitTailLogDegree n r W H tolerance)).det at hraw
  have hzLower : z ∈ initializationFullEntryResidualL2LowerShellEvent
      target B A W H residualFloor :=
    ⟨hz.2.1, hz.2.2.2⟩
  have hinitial :=
    target.fullEntryDirectTaylorHighResidualShellEvent_subset_initialTargetProjectionRelativeResidualEvent
      B A W H tolerance tau highRadius amplitudeRadius residualFloor initialRelativeError hH hW hn
      htolerance htau hinitialRelativeError_nonneg hshellBudget hz.2
  have hetaKick : 0 ≤ etaKick := hInfinity.le.trans hKick.le
  have hmovementNonneg : 0 ≤ fullEntryResidualL2StoppedBallMovementCap n r A W
      (etaKick * Real.sqrt (fullEntryGradientNormSqCap target n r B A W) + 3 * rho / 4) := by
    unfold fullEntryResidualL2StoppedBallMovementCap
    positivity
  have htransport := initialRelativeError_transport_of_ceiling_and_movement
    relativeError initialRelativeError residualCeiling residualFloor
      (fullEntryResidualL2StoppedBallMovementCap n r A W
        (etaKick * Real.sqrt (fullEntryGradientNormSqCap target n r B A W) + 3 * rho / 4))
      hrelativeError_nonneg hrelativeError.le hmovementNonneg hceilingBudget hmovementBudget
  refine target.initializationFullEntryCanonicalRawTaylorInitialRelativeHitting
    B A W H residualFloor etaKick etaInfinity rho qTail epsilon tolerance hB hA hW hH hInfinity
      hKick hn hfirstKick hnmu hrate hepsilon htolerance z hzLower hrho hbudget hmargin hstable
      (target.directTaylorActualReferenceDeterminantThreshold n r d tolerance referenceEpsilon)
      hthreshold hraw relativeError hrelativeError_nonneg hrelativeError hcoefficient hqTail
      initialRelativeError hinitialRelativeError_nonneg hinitial residualCeiling hceiling htransport
      qEntry entryRadius hqEntry hentryRadius hentryMargin hentryScale hfloor

end RealTrigPolynomial

end

end MMNNTrain
