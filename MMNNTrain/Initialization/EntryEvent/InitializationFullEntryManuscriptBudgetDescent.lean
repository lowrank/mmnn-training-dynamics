import MMNNTrain.Initialization.EntryEvent.InitializationFullEntryPostEntryBallBridge
import MMNNTrain.Dynamics.StoppedPath.InitializedCandidateStepEnvelope

/-!
The manuscript weighted-energy and radius budget now feed the concrete
full-entry stopped-ball quadratic descent interface without an extra Taylor
assumption.
-/

namespace MMNNTrain

open Set

noncomputable section

/-- The existing manuscript-budget candidate containment and the decoded-to-post-entry bridge
give one-half descent of the actual initialized post-entry step under the explicit scalar
stopped-ball schedule. -/
theorem fullEntryEvent_initializedPopulationGradientRun_postEntry_step_le_half_of_manuscriptBudget
    (target : RealTrigPolynomial) {n r : ℕ} (B A W H etaKick etaInfinity E rho : ℝ)
    (hB : 0 ≤ B) (hA : 0 ≤ A) (hW : 0 ≤ W)
    (hInfinity : 0 < etaInfinity) (hKick : etaInfinity < etaKick)
    (z : InitializationCoordinate n r → ℝ) (hz : z ∈ fullEntryEvent n r B A W H)
    (N t : ℕ) (hrho : 0 ≤ rho) (ht : t ≤ N)
    (henergy :
      (initializedPopulationGradientRun
        target etaKick etaInfinity z).postEntryWeightedGradientEnergy N ≤ 2 * E)
    (hbudget : 4 * E * etaInfinity * N ≤ rho ^ 2)
    (haccepted : trainableEuclideanDistance
      ((initializedPopulationGradientRun target etaKick etaInfinity z).postEntryTrajectory 0)
      ((initializedPopulationGradientRun target etaKick etaInfinity z).postEntryTrajectory t)
        ≤ 3 * rho / 4)
    (hloss :
      (initializedPopulationGradientRun target etaKick etaInfinity z).postEntryLossTrace t ≤ E)
    (hmargin : 4 * etaInfinity ^ 2 *
      (2 * stoppedBallTangentKernelDiagonalEnvelope (decodeInitialization z).1
        ((initializedPopulationGradientRun target etaKick etaInfinity z).postEntryTrajectory 0)
        rho * E) ≤ (rho / 10) ^ 2)
    (hstable : learningRate etaKick etaInfinity (t + 1) *
      populationLossLineUniformCurvatureQuadraticConstant n
        (B + (etaKick * Real.sqrt (fullEntryGradientNormSqCap target n r B A W) + rho) +
          (n : ℝ) * (A + (etaKick * Real.sqrt (fullEntryGradientNormSqCap target n r B A W) +
            rho)) + target.coefficientSum)
        (A + (etaKick * Real.sqrt (fullEntryGradientNormSqCap target n r B A W) + rho))
        ((r : ℝ) * W ^ 2) ≤ 1) :
    populationLoss (decodeInitialization z).1
        ((initializedPopulationGradientRun target etaKick etaInfinity z).postEntryTrajectory
          (t + 1))
        target.eval ≤
      populationLoss (decodeInitialization z).1
          ((initializedPopulationGradientRun target etaKick etaInfinity z).postEntryTrajectory t)
          target.eval - learningRate etaKick etaInfinity (t + 1) / 2 *
        trainableNormSq (populationGradient (decodeInitialization z).1
          ((initializedPopulationGradientRun target etaKick etaInfinity z).postEntryTrajectory t)
          target.eval) := by
  apply fullEntryEvent_initializedPopulationGradientRun_postEntry_step_le_half_of_stoppedBall
    target B A W H etaKick etaInfinity rho hB hA hW hInfinity hKick z hz t
  · intro s hs
    exact initializedPopulationGradientRun_candidate_distance_le_of_manuscript_budget
      target etaKick etaInfinity z N t E rho s hInfinity hKick hrho ht henergy hbudget haccepted
      hloss hs.1 hs.2 hmargin
  · exact hstable

end

end MMNNTrain
