import MMNNTrain.InitializationFullEntryCanonicalResidualLocalLogDegreeHitting
import MMNNTrain.InitializationFullEntryResidualL2StoppedBallRelativeTransport
import MMNNTrain.InitializationTargetProjectionDirectTaylorHighShellBridge

/-!
The projected-high source shell feeds the canonical residual-local hitting
route with a uniform lower target-Gram determinant.
-/

namespace MMNNTrain

open MeasureTheory

noncomputable section

namespace RealTrigPolynomial

/-- A uniform direct-Taylor high-Gram lower bound and the projected-high shell
supply the canonical stopped-ball hitting conclusion. -/
theorem initializationFullEntryCanonicalResidualLocalHighShellHitting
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
    (hz : z ∈ initializationFullEntryResidualL2LowerShellEvent target B A W H residualFloor)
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
    (τ d : ℝ) (hτ : 0 < τ) (hd : 0 ≤ d)
    (hdet : d ≤ (target.directTaylorHighTargetGram (nonAmplitudeEnvironmentTuple n r z)
      (fullEntryDirectTaylorExplicitTailLogDegree n r W H delta) τ).det)
    (relativeError : ℝ) (hrelativeError_nonneg : 0 ≤ relativeError)
    (hrelativeError : relativeError < 1)
    (hcoefficient : 0 ≤
      d / ((1 + (delta + τ)) ^ 2 * (1 + target.centeredTargetL2Energy) *
        max 1 target.centeredTargetL2Energy) - (2 * (delta + τ) + (delta + τ) ^ 2))
    (hqTail : qTail =
      (d / ((1 + (delta + τ)) ^ 2 * (1 + target.centeredTargetL2Energy) *
        max 1 target.centeredTargetL2Energy) - (2 * (delta + τ) + (delta + τ) ^ 2)) *
          (1 - relativeError) ^ 2 - 2 * relativeError)
    (highRadius amplitudeRadius : ℝ)
    (hshell : z ∈ fullEntryDirectTaylorHighResidualShellEvent target B A W H delta τ
      highRadius amplitudeRadius residualFloor)
    (hshellBudget : highRadius + (delta + τ) * amplitudeRadius ≤
      relativeError * residualFloor)
    (htransport :
      relativeError * (B + (n : ℝ) * A + target.coefficientSum) +
          2 * fullEntryResidualL2StoppedBallMovementCap n r A W
            (etaKick * Real.sqrt (fullEntryGradientNormSqCap target n r B A W) + 3 * rho / 4) ≤
        relativeError *
          (residualFloor - fullEntryResidualL2StoppedBallMovementCap n r A W
            (etaKick * Real.sqrt (fullEntryGradientNormSqCap target n r B A W) + 3 * rho / 4)))
    (qEntry entryRadius : ℝ)
    (hqEntry : qEntry =
      (d / ((1 + (delta + τ)) ^ 2 * (1 + target.centeredTargetL2Energy) *
        max 1 target.centeredTargetL2Energy) - (2 * (delta + τ) + (delta + τ) ^ 2)) *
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
  refine initializationFullEntryCanonicalResidualLocalLogDegreeHitting
    target B A W H residualFloor etaKick etaInfinity rho qTail epsilon delta hB hA hW hH hInfinity
      hKick hn hfirstKick hnmu hrate hepsilon hdelta z hz hrho hbudget hmargin hstable τ d hτ hd
      hdet relativeError hrelativeError_nonneg hrelativeError hcoefficient hqTail ?_ qEntry
      entryRadius hqEntry hentryRadius hentryMargin hentryScale hfloor
  intro parameters hball
  apply initializationLowerShell_relativeTargetProjectionResidual_of_fullEntryCap
    target B A W H residualFloor
      (etaKick * Real.sqrt (fullEntryGradientNormSqCap target n r B A W) + 3 * rho / 4)
      relativeError relativeError hB hA hW hrelativeError_nonneg hrelativeError_nonneg z hz
  · exact
    fullEntryDirectTaylorHighResidualShellEvent_subset_initialTargetProjectionRelativeResidualEvent
      target B A W H delta τ highRadius amplitudeRadius residualFloor relativeError hH hW hn hdelta
      hτ hrelativeError_nonneg hshellBudget hshell
  · exact htransport
  · exact hball

end RealTrigPolynomial

end

end MMNNTrain
