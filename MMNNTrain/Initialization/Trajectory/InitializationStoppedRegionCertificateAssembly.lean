import MMNNTrain.Initialization.EntryEvent.InitializationFullEntryManuscriptBudgetPrefix
import MMNNTrain.Dynamics.StoppedPath.InitializedStoppedRegionPL
import MMNNTrain.Dynamics.StoppedPath.InitializedStoppedRegionCertificate

/-!
Assembly of the actual full-entry stopped-region certificate.

This module is intentionally only a wiring layer.  The probability of the
full-entry event, the uniform half-descent schedule, and the ballwise
product-tangent PL field remain explicit inputs.  Thus it does not turn a
candidate-prefix estimate or a covariance heuristic into an adaptive
trajectory estimate.
-/

namespace MMNNTrain

open MeasureTheory Set

noncomputable section

/-- Full-entry eventwise data assemble into the exact stopped-region
certificate used by the initialized paper-horizon hitting theorem.

The finite-prefix lemma supplies descent without assuming it as a certificate
field.  The only analytic input left in the assembled certificate is the
genuine product-tangent lower bound on the declared post-entry ball. -/
def initializedMMNNStoppedRegionCertificate_of_fullEntryManuscriptBudget
    (target : RealTrigPolynomial) {n r : ℕ}
    (B A W H etaKick etaInfinity E rho nmu epsilon : ℝ) (failure : ENNReal)
    (hgood_probability : 1 - failure ≤
      (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
        (fullEntryEvent n r B A W H))
    (hB : 0 ≤ B) (hA : 0 ≤ A) (hW : 0 ≤ W)
    (hInfinity : 0 < etaInfinity) (hKick : etaInfinity < etaKick)
    (hnmu : 0 < nmu) (hrate : etaInfinity * nmu / 2 ≤ 1) (hepsilon : 0 < epsilon)
    (hrho : 0 ≤ rho)
    (hentry_upper : ∀ z ∈ fullEntryEvent n r B A W H,
      initializedMMNNPostEntryLoss target etaKick etaInfinity z 0 ≤ E)
    (hbudget : ∀ z ∈ fullEntryEvent n r B A W H,
      4 * E * etaInfinity * initializedMMNNPaperHorizon target etaKick etaInfinity nmu epsilon z ≤
        (3 * rho / 4) ^ 2)
    (hentry : ∀ z ∈ fullEntryEvent n r B A W H,
      initializedMMNNPostEntryLoss target etaKick etaInfinity z 0 ≤ epsilon ∨
        nmu * initializedMMNNPostEntryLoss target etaKick etaInfinity z 0 ≤
          initializedMMNNPostEntryGradientSq target etaKick etaInfinity z 0)
    (hmargin : ∀ z ∈ fullEntryEvent n r B A W H,
      4 * etaInfinity ^ 2 *
        (2 * stoppedBallTangentKernelDiagonalEnvelope (decodeInitialization z).1
          ((initializedPopulationGradientRun target etaKick etaInfinity z).postEntryTrajectory 0)
          rho * E) ≤
        (rho / 10) ^ 2)
    (hstable : ∀ z ∈ fullEntryEvent n r B A W H,
      ∀ t < initializedMMNNPaperHorizon target etaKick etaInfinity nmu epsilon z,
        learningRate etaKick etaInfinity (t + 1) *
          populationLossLineUniformCurvatureQuadraticConstant n
            (B + (etaKick * Real.sqrt (fullEntryGradientNormSqCap target n r B A W) + rho) +
              (n : ℝ) *
                (A + (etaKick * Real.sqrt (fullEntryGradientNormSqCap target n r B A W) + rho)) +
              target.coefficientSum)
            (A + (etaKick * Real.sqrt (fullEntryGradientNormSqCap target n r B A W) + rho))
            ((r : ℝ) * W ^ 2) ≤
          1)
    (hpl : ∀ z ∈ fullEntryEvent n r B A W H,
      ProductTangentKernelEnergyLowerOnTrainableBall (decodeInitialization z).1
        ((initializedPopulationGradientRun target etaKick etaInfinity z).postEntryTrajectory 0)
        target.eval (3 * rho / 4) nmu) :
    InitializedMMNNStoppedRegionCertificate (n := n) (r := r)
      target etaKick etaInfinity nmu epsilon := by
  refine
    { good := fullEntryEvent n r B A W H
      failure := failure
      good_probability := hgood_probability
      energy := fun _ ↦ E
      radius := fun _ ↦ 3 * rho / 4
      epsilon_pos := hepsilon
      etaInfinity_pos := hInfinity
      etaInfinity_lt_kick := hKick
      nmu_pos := hnmu
      rate_le_one := hrate
      entry_upper := ?_
      radius_nonneg := ?_
      radius_budget := ?_
      entry := ?_
      half_descent := ?_
      pl_succ := ?_ }
  · intro z hz
    exact hentry_upper z hz
  · intro _ _
    linarith
  · intro z hz
    exact hbudget z hz
  · intro z hz
    exact hentry z hz
  · intro z hz t ht _ _
    exact fullEntryManuscriptBudgetPrefix target B A W H etaKick etaInfinity E rho hB hA hW
      hInfinity hKick z hz (initializedMMNNPaperHorizon target etaKick etaInfinity nmu epsilon z)
      (hentry_upper z hz) hrho (hbudget z hz) (hmargin z hz) (hstable z hz) t ht
  · intro z hz t _ hdistance _
    exact initializedPopulationGradientRun_postEntry_pl_of_productTangentKernelEnergyLowerOnBall
      target etaKick etaInfinity z (3 * rho / 4) nmu (hpl z hz) (t + 1) hdistance

end

end MMNNTrain
