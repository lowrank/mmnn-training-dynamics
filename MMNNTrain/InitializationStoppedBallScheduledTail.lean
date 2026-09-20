import MMNNTrain.InitializationFullEntryPostEntryBallBridge
import MMNNTrain.InitializationPostEntryTailConditions
import MMNNTrain.InitializedStoppedRegionPL

/-!
The common deterministic stopped-ball tail bridge.

Once full entry supplies the line-curvature envelope, candidate-segment
containment gives Taylor descent.  A literal product-tangent-energy field on
the same ball gives every strictly positive-time PL inequality.  This module
packages those two standard transfers once, independently of how the
ballwise tangent-energy field was obtained.
-/

namespace MMNNTrain

noncomputable section

/-- The line-curvature envelope on the decoded full-entry ball reached after
the kick and then enlarged by one post-entry stopped radius. -/
def fullEntryPostEntryStoppedBallCurvature
    (target : RealTrigPolynomial) (n r : ℕ) (B A W etaKick radius : ℝ) : ℝ :=
  populationLossLineUniformCurvatureQuadraticConstant n
    (B + (etaKick * Real.sqrt (fullEntryGradientNormSqCap target n r B A W) + radius) +
      (n : ℝ) *
        (A + (etaKick * Real.sqrt (fullEntryGradientNormSqCap target n r B A W) + radius)) +
      target.coefficientSum)
    (A + (etaKick * Real.sqrt (fullEntryGradientNormSqCap target n r B A W) + radius))
    ((r : ℝ) * W ^ 2)

/-- Full entry, candidate-ball containment, and a literal product-tangent
energy field give the whole scheduled tail.  The only analytic input is the
ballwise field; descent and `pl_succ` are deterministic consequences. -/
theorem fullEntryEvent_scheduledTrajectoryTailConditions_of_candidateBall_productTangent
    (target : RealTrigPolynomial) {n r : ℕ} (B A W H etaKick etaInfinity radius nmu : ℝ)
    (hB : 0 ≤ B) (hA : 0 ≤ A) (hW : 0 ≤ W)
    (hInfinity : 0 < etaInfinity) (hKick : etaInfinity < etaKick)
    (hnmu : 0 ≤ nmu)
    (hcurvature : 0 ≤
      fullEntryPostEntryStoppedBallCurvature target n r B A W etaKick radius)
    (hstability : 2 * etaInfinity *
      fullEntryPostEntryStoppedBallCurvature target n r B A W etaKick radius ≤ 1)
    (hrate : etaInfinity * nmu / 2 ≤ 1)
    {z : InitializationCoordinate n r → ℝ} (hz : z ∈ fullEntryEvent n r B A W H)
    (hcandidate : ∀ t : ℕ, ∀ s ∈ Set.Icc 0 1,
      trainableEuclideanDistance
        ((initializedPopulationGradientRun target etaKick etaInfinity z).postEntryTrajectory 0)
        ((initializedPopulationGradientRun target etaKick etaInfinity z).postEntryCandidateSegment
          t s) ≤ radius)
    (hpl : ProductTangentKernelEnergyLowerOnTrainableBall (decodeInitialization z).1
      ((initializedPopulationGradientRun target etaKick etaInfinity z).postEntryTrajectory 0)
      target.eval radius nmu) :
    ScheduledTrajectoryTailConditions
      (initializedMMNNPostEntryLoss target etaKick etaInfinity z)
      (initializedMMNNPostEntryGradientSq target etaKick etaInfinity z)
      etaKick etaInfinity
      (fullEntryPostEntryStoppedBallCurvature target n r B A W etaKick radius) nmu := by
  apply initializedMMNNPostEntry_scheduledTrajectoryTailConditions_of_descent_pl
    target etaKick etaInfinity
    (fullEntryPostEntryStoppedBallCurvature target n r B A W etaKick radius) nmu z
    hInfinity hKick hcurvature hnmu hstability hrate
  · intro t
    have hdescent :=
      fullEntryEvent_initializedPopulationGradientRun_postEntry_step_le_of_stoppedBall
        target B A W H etaKick etaInfinity radius hB hA hW hInfinity hKick z hz t
        (hcandidate t)
    simpa only [fullEntryPostEntryStoppedBallCurvature, initializedMMNNPostEntryLoss,
      initializedMMNNPostEntryGradientSq, initializedPopulationGradientRun,
      exactPopulationGradientRun, concreteScheduledMMNNRun, ScheduledMMNNRun.postEntryLossTrace,
      ScheduledMMNNRun.postEntryTrajectory, ScheduledMMNNRun.lossTrace, populationLossTrace,
      Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hdescent
  · intro t
    let run := initializedPopulationGradientRun target etaKick etaInfinity z
    have hendpoint : trainableEuclideanDistance (run.postEntryTrajectory 0)
        (run.postEntryTrajectory (t + 1)) ≤ radius := by
      have hcandidateOne := hcandidate t 1 ⟨zero_le_one, le_rfl⟩
      change trainableEuclideanDistance (run.postEntryTrajectory 0)
        (run.postEntryCandidateSegment t 1) ≤ radius at hcandidateOne
      rw [run.postEntryCandidateSegment_one t] at hcandidateOne
      exact hcandidateOne
    have hpl' :=
      initializedPopulationGradientRun_postEntry_pl_of_productTangentKernelEnergyLowerOnBall
        target etaKick etaInfinity z radius nmu hpl (t + 1) (by
          simpa only [run] using hendpoint)
    exact hpl'

end

end MMNNTrain
