import MMNNTrain.InitializationFullEntryManuscriptBudgetResidualLocalHitting
import MMNNTrain.InitializationFullEntryPostEntryEnergy

/-!
The residual-local full-entry hitting bridge with its entry-energy premise
discharged by the scalar-certified first kick.
-/

namespace MMNNTrain

noncomputable section

/-- The canonical full-entry energy cap supplies the entry bound in the
residual-local determinant hitting route. -/
theorem fullEntryCanonicalEnergyHittingOfResidualLocalDet
    (target : RealTrigPolynomial) {n r : ℕ} (B A W H etaKick etaInfinity rho q epsilon : ℝ)
    (hB : 0 ≤ B) (hA : 0 ≤ A) (hW : 0 ≤ W)
    (hInfinity : 0 < etaInfinity) (hKick : etaInfinity < etaKick) (hn : n ≠ 0)
    (hfirstKick : etaKick * fullEntryCandidateCurvatureCap target n r B A W etaKick ≤ 1)
    (hnmu : 0 < fullEntryResidualLocalStoppedBallPLConstant target n r B A W etaKick rho q)
    (hrate : etaInfinity *
      fullEntryResidualLocalStoppedBallPLConstant target n r B A W etaKick rho q / 2 ≤ 1)
    (hepsilon : 0 < epsilon) (z : InitializationCoordinate n r → ℝ)
    (hz : z ∈ fullEntryEvent n r B A W H) (hrho : 0 ≤ rho)
    (hbudget : 4 * fullEntryPostEntryEnergyCap target n B A * etaInfinity *
      initializedMMNNPaperHorizon target etaKick etaInfinity
        (fullEntryResidualLocalStoppedBallPLConstant target n r B A W etaKick rho q) epsilon z ≤
          (3 * rho / 4) ^ 2)
    (hentryAlternative : initializedMMNNPostEntryLoss target etaKick etaInfinity z 0 ≤ epsilon ∨
      fullEntryResidualLocalStoppedBallPLConstant target n r B A W etaKick rho q *
          initializedMMNNPostEntryLoss target etaKick etaInfinity z 0 ≤
        initializedMMNNPostEntryGradientSq target etaKick etaInfinity z 0)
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
    (M : ℕ) {δ τ d : ℝ}
    (hδ : ‖sourceInitialAmplitudeDirectTaylorEuclideanError
      (nonAmplitudeEnvironmentTuple n r z) M‖ ≤ δ)
    (hτ : 0 < τ) (hd : 0 ≤ d)
    (hdet : d ≤ (target.directTaylorHighTargetGram
      (nonAmplitudeEnvironmentTuple n r z) M τ).det)
    (relativeError : ℝ) (hrelativeError_nonneg : 0 ≤ relativeError)
    (hrelativeError : relativeError < 1)
    (hcoefficient : 0 ≤
      d / ((1 + (δ + τ)) ^ 2 * (1 + target.centeredTargetL2Energy) *
        max 1 target.centeredTargetL2Energy) - (2 * (δ + τ) + (δ + τ) ^ 2))
    (hq : q =
      (d / ((1 + (δ + τ)) ^ 2 * (1 + target.centeredTargetL2Energy) *
        max 1 target.centeredTargetL2Energy) - (2 * (δ + τ) + (δ + τ) ^ 2)) *
          (1 - relativeError) ^ 2 - 2 * relativeError)
    (hresidual : ∀ parameters,
      trainableEuclideanDistance (decodeInitialization z).2 parameters ≤
        etaKick * Real.sqrt (fullEntryGradientNormSqCap target n r B A W) + 3 * rho / 4 →
      ‖residualL2 (decodeInitialization z).1 parameters target.continuous_eval -
          target.targetL2StarProjection
            (residualL2 (decodeInitialization z).1 parameters target.continuous_eval)‖ ≤
        relativeError * ‖residualL2 (decodeInitialization z).1 parameters target.continuous_eval‖) :
    HitsBy (initializedMMNNPostEntryLoss target etaKick etaInfinity z) epsilon
      (initializedMMNNPaperHorizon target etaKick etaInfinity
        (fullEntryResidualLocalStoppedBallPLConstant target n r B A W etaKick rho q)
        epsilon z) := by
  exact fullEntryScalarManuscriptBudgetHittingOfResidualLocalDet
    target B A W H etaKick etaInfinity (fullEntryPostEntryEnergyCap target n B A) rho q epsilon
    hB hA hW hInfinity hKick hn hnmu hrate hepsilon z hz
    (fullEntryEvent_initializedMMNNPostEntryLoss_zero_le_energyCap
      target B A W H etaKick etaInfinity hB hA hW hInfinity hKick z hz hfirstKick)
    hrho hbudget hentryAlternative hmargin hstable M hδ hτ hd hdet relativeError
    hrelativeError_nonneg hrelativeError hcoefficient hq hresidual

end

end MMNNTrain
