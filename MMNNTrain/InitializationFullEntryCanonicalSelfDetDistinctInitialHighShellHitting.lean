import MMNNTrain.DistinctInitialRelativeTransportCalibrationCandidate
import MMNNTrain.InitializationFullEntryCanonicalResidualLocalSelfDetInitialRelativeHitting
import MMNNTrain.InitializationFullEntryResidualLocalCoefficient
import MMNNTrain.InitializationTargetProjectionDirectTaylorHighShellBridge

/-!
The nonvacuous projected-high-shell handoff for the self-determinant route.

The entry relative-error budget is half the moving one.  The existing
full-entry scalar calibration then transports it across a positive stopped
ball, rather than assuming the impossible same-error transport.
-/

namespace MMNNTrain

open MeasureTheory

noncomputable section

namespace RealTrigPolynomial

/-- A projected-high shell with a half-sized initial relative defect reaches
the canonical self-determinant hitting conclusion under the two explicit
ceiling and movement calibrations. -/
theorem initializationFullEntryCanonicalSelfDetDistinctInitialHighShellHitting
    (target : RealTrigPolynomial) {n r : ℕ}
    (B A W H residualFloor etaKick etaInfinity rho qTail epsilon delta : ℝ)
    (hB : 0 ≤ B) (hA : 0 ≤ A) (hW : 0 ≤ W) (hH : 0 ≤ H)
    (hInfinity : 0 < etaInfinity) (hKick : etaInfinity < etaKick) (hn : n ≠ 0)
    (hfirstKick : etaKick * fullEntryCandidateCurvatureCap target n r B A W etaKick ≤ 1)
    (hnmu : 0 < fullEntryResidualLocalStoppedBallPLConstant target n r B A W etaKick rho qTail)
    (hrate : etaInfinity *
      fullEntryResidualLocalStoppedBallPLConstant target n r B A W etaKick rho qTail / 2 ≤ 1)
    (hepsilon : 0 < epsilon) (hdelta : 0 < delta)
    (z : InitializationCoordinate n r → ℝ) (hrho : 0 ≤ rho)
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
    (tau : ℝ) (htau : 0 < tau) (relativeError : ℝ) (hrelativeError_nonneg : 0 ≤ relativeError)
    (hrelativeError : relativeError < 1)
    (hqTail : qTail =
      ((target.directTaylorHighTargetGram (nonAmplitudeEnvironmentTuple n r z)
        (fullEntryDirectTaylorExplicitTailLogDegree n r W H delta) tau).det /
          ((1 + (delta + tau)) ^ 2 * (1 + target.centeredTargetL2Energy) *
            max 1 target.centeredTargetL2Energy) - (2 * (delta + tau) + (delta + tau) ^ 2)) *
          (1 - relativeError) ^ 2 - 2 * relativeError)
    (highRadius amplitudeRadius : ℝ)
    (hshell : z ∈ fullEntryDirectTaylorHighResidualShellEvent target B A W H delta tau
      highRadius amplitudeRadius residualFloor)
    (hshellBudget : highRadius + (delta + tau) * amplitudeRadius ≤
      (relativeError / 2) * residualFloor)
    (hceiling : B + (n : ℝ) * A + target.coefficientSum ≤ 3 * residualFloor / 2)
    (hmovement : 12 * fullEntryResidualL2StoppedBallMovementCap n r A W
      (etaKick * Real.sqrt (fullEntryGradientNormSqCap target n r B A W) + 3 * rho / 4) ≤
        relativeError * residualFloor)
    (qEntry entryRadius : ℝ)
    (hqEntry : qEntry =
      ((target.directTaylorHighTargetGram (nonAmplitudeEnvironmentTuple n r z)
        (fullEntryDirectTaylorExplicitTailLogDegree n r W H delta) tau).det /
          ((1 + (delta + tau)) ^ 2 * (1 + target.centeredTargetL2Energy) *
            max 1 target.centeredTargetL2Energy) - (2 * (delta + tau) + (delta + tau) ^ 2)) *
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
      entryRadius * residualFloor) :
    HitsBy (initializedMMNNPostEntryLoss target etaKick etaInfinity z) epsilon
      (initializedMMNNPaperHorizon target etaKick etaInfinity
        (fullEntryResidualLocalStoppedBallPLConstant target n r B A W etaKick rho qTail)
        epsilon z) := by
  have hetaKick : 0 ≤ etaKick := hInfinity.le.trans hKick.le
  have hradius : 0 ≤ etaKick * Real.sqrt (fullEntryGradientNormSqCap target n r B A W) +
      3 * rho / 4 := by
    positivity
  have htransport := target.fullEntry_halfInitialRelativeError_transport_of_ceiling_and_movement
    B A W residualFloor etaKick rho relativeError hA hW hrelativeError_nonneg hrelativeError.le
      hradius hceiling hmovement
  have hz : z ∈ initializationFullEntryResidualL2LowerShellEvent target B A W H residualFloor :=
    ⟨hshell.1, hshell.2.2.2⟩
  refine initializationFullEntryCanonicalSelfDetInitialRelativeHitting
    target B A W H residualFloor etaKick etaInfinity rho qTail epsilon delta hB hA hW hH hInfinity
      hKick hn hfirstKick hnmu hrate hepsilon hdelta z hz hrho hbudget hmargin hstable tau htau
      relativeError hrelativeError_nonneg hrelativeError ?_ hqTail (relativeError / 2)
      (by positivity)
      ?_ htransport qEntry entryRadius hqEntry hentryRadius hentryMargin hentryScale hfloor
  · exact fullEntryResidualLocalCoefficient_nonneg_of_plConstant_pos
      target B A W etaKick rho qTail
        ((target.directTaylorHighTargetGram (nonAmplitudeEnvironmentTuple n r z)
          (fullEntryDirectTaylorExplicitTailLogDegree n r W H delta) tau).det)
        delta tau relativeError hn hW hetaKick hrho hrelativeError_nonneg hnmu hqTail
  · exact
    fullEntryDirectTaylorHighResidualShellEvent_subset_initialTargetProjectionRelativeResidualEvent
      target B A W H delta tau highRadius amplitudeRadius residualFloor (relativeError / 2) hH hW
        hn hdelta htau (by positivity) hshellBudget hshell

end RealTrigPolynomial

end

end MMNNTrain
