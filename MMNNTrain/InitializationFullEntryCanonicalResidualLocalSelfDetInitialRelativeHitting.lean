import MMNNTrain.InitializationFullEntryCanonicalResidualLocalSelfDetHitting
import MMNNTrain.InitializationFullEntryResidualL2StoppedBallRelativeTransport

/-!
Use the full-entry stopped-ball transport theorem to make the canonical
residual-local hitting route depend only on an initial relative defect.
-/

namespace MMNNTrain

open MeasureTheory

noncomputable section

namespace RealTrigPolynomial

/-- The canonical self-determinant route with its moving residual premise
derived from a full-entry initial relative defect. -/
theorem initializationFullEntryCanonicalSelfDetInitialRelativeHitting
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
    (τ : ℝ) (hτ : 0 < τ) (relativeError : ℝ) (hrelativeError_nonneg : 0 ≤ relativeError)
    (hrelativeError : relativeError < 1)
    (hcoefficient : 0 ≤
      (target.directTaylorHighTargetGram (nonAmplitudeEnvironmentTuple n r z)
        (fullEntryDirectTaylorExplicitTailLogDegree n r W H delta) τ).det /
          ((1 + (delta + τ)) ^ 2 * (1 + target.centeredTargetL2Energy) *
            max 1 target.centeredTargetL2Energy) - (2 * (delta + τ) + (delta + τ) ^ 2))
    (hqTail : qTail =
      ((target.directTaylorHighTargetGram (nonAmplitudeEnvironmentTuple n r z)
        (fullEntryDirectTaylorExplicitTailLogDegree n r W H delta) τ).det /
          ((1 + (delta + τ)) ^ 2 * (1 + target.centeredTargetL2Energy) *
            max 1 target.centeredTargetL2Energy) - (2 * (delta + τ) + (delta + τ) ^ 2)) *
          (1 - relativeError) ^ 2 - 2 * relativeError)
    (initialRelativeError : ℝ) (hinitialRelativeError_nonneg : 0 ≤ initialRelativeError)
    (hinitialRelative :
      ‖residualL2 (decodeInitialization z).1 (decodeInitialization z).2
          target.continuous_eval -
        target.targetL2StarProjection
          (residualL2 (decodeInitialization z).1 (decodeInitialization z).2
            target.continuous_eval)‖ ≤
        initialRelativeError * ‖residualL2 (decodeInitialization z).1 (decodeInitialization z).2
          target.continuous_eval‖)
    (htransport :
      initialRelativeError * (B + (n : ℝ) * A + target.coefficientSum) +
          2 * fullEntryResidualL2StoppedBallMovementCap n r A W
            (etaKick * Real.sqrt (fullEntryGradientNormSqCap target n r B A W) + 3 * rho / 4) ≤
        relativeError *
          (residualFloor - fullEntryResidualL2StoppedBallMovementCap n r A W
            (etaKick * Real.sqrt (fullEntryGradientNormSqCap target n r B A W) + 3 * rho / 4)))
    (qEntry entryRadius : ℝ)
    (hqEntry : qEntry =
      ((target.directTaylorHighTargetGram (nonAmplitudeEnvironmentTuple n r z)
        (fullEntryDirectTaylorExplicitTailLogDegree n r W H delta) τ).det /
          ((1 + (delta + τ)) ^ 2 * (1 + target.centeredTargetL2Energy) *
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
  refine initializationFullEntryCanonicalResidualLocalSelfDetHitting
    target B A W H residualFloor etaKick etaInfinity rho qTail epsilon delta hB hA hW hH hInfinity
      hKick hn hfirstKick hnmu hrate hepsilon hdelta z hz hrho hbudget hmargin hstable τ hτ
      relativeError hrelativeError_nonneg hrelativeError hcoefficient hqTail ?_ qEntry entryRadius
      hqEntry hentryRadius hentryMargin hentryScale hfloor
  intro parameters hball
  exact initializationLowerShell_relativeTargetProjectionResidual_of_fullEntryCap
    target B A W H residualFloor
      (etaKick * Real.sqrt (fullEntryGradientNormSqCap target n r B A W) + 3 * rho / 4)
      initialRelativeError relativeError hB hA hW hinitialRelativeError_nonneg hrelativeError_nonneg
      z hz hinitialRelative htransport parameters hball

end RealTrigPolynomial

end

end MMNNTrain
