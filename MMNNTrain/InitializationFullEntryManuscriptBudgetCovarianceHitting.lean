import MMNNTrain.InitializationFullEntryManuscriptBudgetScalarHittingPL
import MMNNTrain.InitializationFullEntryOuterCovarianceStoppedBallPL

/-!
The full-entry covariance lower bound supplies the ballwise product-energy
coefficient required by the scalar manuscript-budget hitting bridge.
-/

namespace MMNNTrain

open MeasureTheory

noncomputable section

/-- Product-energy PL coefficient obtained from the full-entry covariance
lower bound on the accepted post-entry ball. -/
def fullEntryCovarianceStoppedBallPLConstant
    (n r : ℕ) (W rho κ : ℝ) : ℝ :=
  (n : ℝ) * (2 * (κ - 2 * ((r : ℝ) * W * ((n : ℝ) + 1) * (3 * rho / 4))))

/-- A uniform covariance lower bound on the accepted post-entry ball supplies
the ballwise PL field in the full-entry scalar hitting bridge. -/
theorem fullEntryScalarManuscriptBudgetHittingOfCovariance
    (target : RealTrigPolynomial) {n r : ℕ} (B A W H etaKick etaInfinity E rho κ epsilon : ℝ)
    (hB : 0 ≤ B) (hA : 0 ≤ A) (hW : 0 ≤ W)
    (hInfinity : 0 < etaInfinity) (hKick : etaInfinity < etaKick)
    (hn : n ≠ 0) (hnmu : 0 < fullEntryCovarianceStoppedBallPLConstant n r W rho κ)
    (hrate : etaInfinity * fullEntryCovarianceStoppedBallPLConstant n r W rho κ / 2 ≤ 1)
    (hepsilon : 0 < epsilon) (z : InitializationCoordinate n r → ℝ)
    (hz : z ∈ fullEntryEvent n r B A W H)
    (hentry : initializedMMNNPostEntryLoss target etaKick etaInfinity z 0 ≤ E) (hrho : 0 ≤ rho)
    (hbudget : 4 * E * etaInfinity * initializedMMNNPaperHorizon target etaKick etaInfinity
      (fullEntryCovarianceStoppedBallPLConstant n r W rho κ) epsilon z ≤ (3 * rho / 4) ^ 2)
    (hentryAlternative : initializedMMNNPostEntryLoss target etaKick etaInfinity z 0 ≤ epsilon ∨
      fullEntryCovarianceStoppedBallPLConstant n r W rho κ *
          initializedMMNNPostEntryLoss target etaKick etaInfinity z 0 ≤
        initializedMMNNPostEntryGradientSq target etaKick etaInfinity z 0)
    (hmargin : 4 * etaInfinity ^ 2 *
      (2 * fullEntryPostEntryTangentDiagonalCap target n r B A W etaKick rho * E) ≤
        (rho / 10) ^ 2)
    (hstable : 2 * etaInfinity *
      populationLossLineUniformCurvatureQuadraticConstant n
        (B + (etaKick * Real.sqrt (fullEntryGradientNormSqCap target n r B A W) + rho) +
          (n : ℝ) * (A +
            (etaKick * Real.sqrt (fullEntryGradientNormSqCap target n r B A W) + rho)) +
          target.coefficientSum)
        (A + (etaKick * Real.sqrt (fullEntryGradientNormSqCap target n r B A W) + rho))
        ((r : ℝ) * W ^ 2) ≤ 1)
    (hlower : ∀ f : Lp ℝ 2 normalizedIntervalMeasure,
      κ * ‖f‖ ^ 2 ≤ inner ℝ
        (normalizedOutputFeatureCovariance (decodeInitialization z).1
          ((initializedPopulationGradientRun target etaKick etaInfinity z).postEntryTrajectory 0)
          f) f) :
    HitsBy (initializedMMNNPostEntryLoss target etaKick etaInfinity z) epsilon
      (initializedMMNNPaperHorizon target etaKick etaInfinity
        (fullEntryCovarianceStoppedBallPLConstant n r W rho κ) epsilon z) := by
  apply fullEntryScalarManuscriptBudgetHittingOfPL
    target B A W H etaKick etaInfinity E rho
      (fullEntryCovarianceStoppedBallPLConstant n r W rho κ) epsilon
    hB hA hW hInfinity hKick hnmu hrate hepsilon z hz hentry hrho hbudget hentryAlternative hmargin
      hstable
  apply fullEntryEvent_productTangentKernelEnergyLowerOnTrainableBall_of_covariance_lower
    B A W H z hz
      ((initializedPopulationGradientRun target etaKick etaInfinity z).postEntryTrajectory 0)
      target.continuous_eval (3 * rho / 4) κ
  · nlinarith
  · exact hW
  · exact hn
  · exact hlower

end

end MMNNTrain
