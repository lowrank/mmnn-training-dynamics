import MMNNTrain.InitializationFullEntryCanonicalRawTaylorInitialRelativeHitting
import MMNNTrain.InitializationTargetProjectionDirectTaylorHighShellBridge

/-!
Feed a projected-high residual shell with a strictly separate initial-error
budget into the canonical raw direct-Taylor stopped-ball hitting route.
-/

namespace MMNNTrain

open MeasureTheory

noncomputable section

namespace RealTrigPolynomial

/-- The raw direct-Taylor high-shell route is nonvacuous when its source-shell
error and its stopped-ball relative error are calibrated separately. -/
theorem initializationFullEntryCanonicalRawTaylorDistinctInitialHighShellHitting
    (target : RealTrigPolynomial) {n r : ℕ}
    (B A W H residualFloor etaKick etaInfinity rho qTail epsilon delta : ℝ)
    (hB : 0 ≤ B) (hA : 0 ≤ A) (hW : 0 ≤ W) (hH : 0 ≤ H)
    (hInfinity : 0 < etaInfinity) (hKick : etaInfinity < etaKick) (hn : n ≠ 0)
    (hfirstKick : etaKick * fullEntryCandidateCurvatureCap target n r B A W etaKick ≤ 1)
    (hnmu : 0 < fullEntryResidualLocalStoppedBallPLConstant target n r B A W etaKick rho qTail)
    (hrate : etaInfinity *
      fullEntryResidualLocalStoppedBallPLConstant target n r B A W etaKick rho qTail / 2 ≤ 1)
    (hepsilon : 0 < epsilon) (hdelta : 0 < delta)
    (z : InitializationCoordinate n r → ℝ)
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
    (d : ℝ) (hd : 0 ≤ d)
    (hdet : d ≤ (target.directTaylorCompressionTargetGram
      (nonAmplitudeEnvironmentTuple n r z)
      (fullEntryDirectTaylorExplicitTailLogDegree n r W H delta)).det)
    (tau : ℝ) (htau : 0 < tau)
    (relativeError : ℝ) (hrelativeError_nonneg : 0 ≤ relativeError)
    (hrelativeError : relativeError < 1)
    (hcoefficient : 0 ≤
      d / ((1 + delta) ^ 2 * (1 + target.centeredTargetL2Energy) *
        max 1 target.centeredTargetL2Energy) - (2 * delta + delta ^ 2))
    (hqTail : qTail =
      (d / ((1 + delta) ^ 2 * (1 + target.centeredTargetL2Energy) *
        max 1 target.centeredTargetL2Energy) - (2 * delta + delta ^ 2)) *
          (1 - relativeError) ^ 2 - 2 * relativeError)
    (initialRelativeError : ℝ) (hinitialRelativeError_nonneg : 0 ≤ initialRelativeError)
    (highRadius amplitudeRadius : ℝ)
    (hshell : z ∈ fullEntryDirectTaylorHighResidualShellEvent target B A W H delta tau
      highRadius amplitudeRadius residualFloor)
    (hshellBudget : highRadius + (delta + tau) * amplitudeRadius ≤
      initialRelativeError * residualFloor)
    (htransport :
      initialRelativeError * (B + (n : ℝ) * A + target.coefficientSum) +
          2 * fullEntryResidualL2StoppedBallMovementCap n r A W
            (etaKick * Real.sqrt (fullEntryGradientNormSqCap target n r B A W) + 3 * rho / 4) ≤
        relativeError *
          (residualFloor - fullEntryResidualL2StoppedBallMovementCap n r A W
            (etaKick * Real.sqrt (fullEntryGradientNormSqCap target n r B A W) + 3 * rho / 4)))
    (qEntry entryRadius : ℝ)
    (hqEntry : qEntry =
      (d / ((1 + delta) ^ 2 * (1 + target.centeredTargetL2Energy) *
        max 1 target.centeredTargetL2Energy) - (2 * delta + delta ^ 2)) *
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
  have hz : z ∈ initializationFullEntryResidualL2LowerShellEvent target B A W H residualFloor :=
    ⟨hshell.1, hshell.2.2.2⟩
  have hceiling : ‖residualL2 (decodeInitialization z).1 (decodeInitialization z).2
      target.continuous_eval‖ ≤ B + (n : ℝ) * A + target.coefficientSum :=
    fullEntryEvent_norm_decodedInitialization_residualL2_le B A W H hB hA z hz.1 target
  refine initializationFullEntryCanonicalRawTaylorInitialRelativeHitting
    target B A W H residualFloor etaKick etaInfinity rho qTail epsilon delta hB hA hW hH hInfinity
      hKick hn hfirstKick hnmu hrate hepsilon hdelta z hz hrho hbudget hmargin hstable d hd hdet
      relativeError hrelativeError_nonneg hrelativeError hcoefficient hqTail initialRelativeError
      hinitialRelativeError_nonneg ?_ (B + (n : ℝ) * A + target.coefficientSum) hceiling htransport
      qEntry entryRadius hqEntry hentryRadius
      hentryMargin
      hentryScale hfloor
  exact
    fullEntryDirectTaylorHighResidualShellEvent_subset_initialTargetProjectionRelativeResidualEvent
      target B A W H delta tau highRadius amplitudeRadius residualFloor initialRelativeError hH hW
      hn
      hdelta htau hinitialRelativeError_nonneg hshellBudget hshell

end RealTrigPolynomial

end

end MMNNTrain
