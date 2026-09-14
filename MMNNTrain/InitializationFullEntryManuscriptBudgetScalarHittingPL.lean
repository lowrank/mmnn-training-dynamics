import MMNNTrain.InitializationFullEntryManuscriptBudgetScalarHitting
import MMNNTrain.InitializedStoppedRegionPL

/-!
The scalar full-entry manuscript-budget hitting route consumes the genuine
ballwise product-tangent-energy lower bound directly.
-/

namespace MMNNTrain

noncomputable section

/-- A ballwise product-tangent-energy lower bound supplies the remaining
positive-time PL field in the scalar manuscript-budget hitting bridge. -/
theorem
    fullEntryScalarManuscriptBudgetHittingOfPL
    (target : RealTrigPolynomial) {n r : ℕ} (B A W H etaKick etaInfinity E rho nmu epsilon : ℝ)
    (hB : 0 ≤ B) (hA : 0 ≤ A) (hW : 0 ≤ W)
    (hInfinity : 0 < etaInfinity) (hKick : etaInfinity < etaKick)
    (hnmu : 0 < nmu) (hrate : etaInfinity * nmu / 2 ≤ 1) (hepsilon : 0 < epsilon)
    (z : InitializationCoordinate n r → ℝ) (hz : z ∈ fullEntryEvent n r B A W H)
    (hentry : initializedMMNNPostEntryLoss target etaKick etaInfinity z 0 ≤ E)
    (hrho : 0 ≤ rho)
    (hbudget : 4 * E * etaInfinity *
      initializedMMNNPaperHorizon target etaKick etaInfinity nmu epsilon z ≤ (3 * rho / 4) ^ 2)
    (hentryAlternative : initializedMMNNPostEntryLoss target etaKick etaInfinity z 0 ≤ epsilon ∨
      nmu * initializedMMNNPostEntryLoss target etaKick etaInfinity z 0 ≤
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
    (hpl : ProductTangentKernelEnergyLowerOnTrainableBall (decodeInitialization z).1
      ((initializedPopulationGradientRun target etaKick etaInfinity z).postEntryTrajectory 0)
      target.eval (3 * rho / 4) nmu) :
    HitsBy (initializedMMNNPostEntryLoss target etaKick etaInfinity z) epsilon
      (initializedMMNNPaperHorizon target etaKick etaInfinity nmu epsilon z) := by
  apply fullEntryScalarManuscriptBudgetHitting
    target B A W H etaKick etaInfinity E rho nmu epsilon hB hA hW hInfinity hKick hnmu hrate
    hepsilon z hz hentry hrho hbudget hentryAlternative hmargin hstable
  intro t _ hdistance
  exact initializedPopulationGradientRun_postEntry_pl_of_productTangentKernelEnergyLowerOnBall
    target etaKick etaInfinity z (3 * rho / 4) nmu hpl (t + 1) hdistance

end

end MMNNTrain
