import MMNNTrain.ScheduledFixedFilterLossControlledStepMargin
import MMNNTrain.CandidateTaylorDescent

/-!
# Loss-aware stopped-path closure for the fixed filter

The complete-step margin may use the current loss bound.  Distance and loss
are therefore bootstrapped together on the stopped region, before exporting
the unconditional finite-prefix step and half-descent estimates.
-/

namespace MMNNTrain

open MeasureTheory Set

noncomputable section

/-- Local step control requiring both acceptance and `loss ≤ E` closes by
the existing stopped-region induction and yields the prefix facts needed by
the fixed-filter horizon theorem. -/
theorem ScheduledMMNNRun.postEntry_fixedFilter_lossStoppedPathClosure
    {n r : ℕ} (run : ScheduledMMNNRun n r)
    (N : ℕ) (E acceptedRadius stepRadius radius H : ℝ)
    (hacceptedRadius : 0 ≤ acceptedRadius) (hstepRadius : 0 ≤ stepRadius)
    (hmargin : acceptedRadius + stepRadius ≤ radius)
    (hH : 0 ≤ H) (hInfinity : 0 < run.etaInfinity)
    (hKick : run.etaInfinity < run.etaKick)
    (hstable : 2 * run.etaInfinity * H ≤ 1)
    (hentry : run.postEntryLossTrace 0 ≤ E)
    (hpathBudget : 4 * E * run.etaInfinity * N ≤ acceptedRadius ^ 2)
    (hstepLocal : ∀ t < N,
      trainableEuclideanDistance (run.postEntryTrajectory 0)
        (run.postEntryTrajectory t) ≤ acceptedRadius →
      run.postEntryLossTrace t ≤ E →
      trainableEuclideanDistance (run.postEntryTrajectory t)
        (run.postEntryTrajectory (t + 1)) ≤ stepRadius)
    (hTaylor : ∀ t < N,
      (∀ s : ℝ, 0 ≤ s → s ≤ 1 →
        trainableEuclideanDistance (run.postEntryTrajectory 0)
          (run.postEntryCandidateSegment t s) ≤ radius) →
      populationLoss run.fixed (run.postEntryCandidateSegment t 1) run.target.eval ≤
        populationLoss run.fixed (run.postEntryTrajectory t) run.target.eval -
          learningRate run.etaKick run.etaInfinity (t + 1) *
            (1 - H * learningRate run.etaKick run.etaInfinity (t + 1) / 2) *
              trainableNormSq (run.parameterGradient (run.postEntryTrajectory t))) :
    (∀ t ≤ N, trainableEuclideanDistance (run.postEntryTrajectory 0)
      (run.postEntryTrajectory t) ≤ acceptedRadius ∧ run.postEntryLossTrace t ≤ E) ∧
    (∀ t < N, trainableEuclideanDistance (run.postEntryTrajectory t)
      (run.postEntryTrajectory (t + 1)) ≤ stepRadius) ∧
    (∀ t < N, run.postEntryLossTrace (t + 1) ≤ run.postEntryLossTrace t -
      learningRate run.etaKick run.etaInfinity (t + 1) / 2 *
        trainableNormSq (run.parameterGradient (run.postEntryTrajectory t))) := by
  have hlocalDescent (t : ℕ) (ht : t < N)
      (haccepted : trainableEuclideanDistance (run.postEntryTrajectory 0)
        (run.postEntryTrajectory t) ≤ acceptedRadius)
      (hloss : run.postEntryLossTrace t ≤ E) :
      run.postEntryLossTrace (t + 1) ≤ run.postEntryLossTrace t -
        learningRate run.etaKick run.etaInfinity (t + 1) / 2 *
          trainableNormSq (run.parameterGradient (run.postEntryTrajectory t)) := by
    have hsegment : ∀ s : ℝ, 0 ≤ s → s ≤ 1 →
        trainableEuclideanDistance (run.postEntryTrajectory 0)
          (run.postEntryCandidateSegment t s) ≤ radius := by
      intro s hs hsone
      exact run.postEntryCandidateSegment_center_distance_le t s
        acceptedRadius stepRadius radius hstepRadius hs hsone haccepted
          (hstepLocal t ht haccepted hloss) hmargin
    exact run.postEntry_halfDescent_of_candidateTaylor t H radius hH hInfinity
      hKick hstable hsegment (hTaylor t ht)
  have hregion := run.postEntry_stoppedRegion_of_local_halfDescent
    N E acceptedRadius hacceptedRadius hInfinity hKick hentry hpathBudget
      hlocalDescent
  refine ⟨hregion, ?_, ?_⟩
  · intro t ht
    exact hstepLocal t ht (hregion t ht.le).1 (hregion t ht.le).2
  · intro t ht
    exact hlocalDescent t ht (hregion t ht.le).1 (hregion t ht.le).2

/-- The explicit diagonal-envelope step-radius budget supplies the local
step premise in the loss-aware stopped-region induction. -/
theorem ScheduledMMNNRun.postEntry_fixedFilter_lossStoppedPathClosure_of_stepBudget
    {n r : ℕ} (run : ScheduledMMNNRun n r)
    (hgradient : ∀ parameters,
      run.parameterGradient parameters =
        populationGradient run.fixed parameters run.target.eval)
    (N : ℕ) (E acceptedRadius stepRadius radius H : ℝ)
    (hacceptedRadius : 0 ≤ acceptedRadius) (hstepRadius : 0 ≤ stepRadius)
    (hmargin : acceptedRadius + stepRadius ≤ radius)
    (hH : 0 ≤ H) (hInfinity : 0 < run.etaInfinity)
    (hKick : run.etaInfinity < run.etaKick)
    (hstable : 2 * run.etaInfinity * H ≤ 1)
    (hentry : run.postEntryLossTrace 0 ≤ E)
    (hpathBudget : 4 * E * run.etaInfinity * N ≤ acceptedRadius ^ 2)
    (hstepBudget : 4 * run.etaInfinity ^ 2 *
      (2 * stoppedBallTangentKernelDiagonalEnvelope run.fixed
        (run.postEntryTrajectory 0) acceptedRadius * E) ≤ stepRadius ^ 2)
    (hTaylor : ∀ t < N,
      (∀ s : ℝ, 0 ≤ s → s ≤ 1 →
        trainableEuclideanDistance (run.postEntryTrajectory 0)
          (run.postEntryCandidateSegment t s) ≤ radius) →
      populationLoss run.fixed (run.postEntryCandidateSegment t 1) run.target.eval ≤
        populationLoss run.fixed (run.postEntryTrajectory t) run.target.eval -
          learningRate run.etaKick run.etaInfinity (t + 1) *
            (1 - H * learningRate run.etaKick run.etaInfinity (t + 1) / 2) *
              trainableNormSq (run.parameterGradient (run.postEntryTrajectory t))) :
    (∀ t ≤ N, trainableEuclideanDistance (run.postEntryTrajectory 0)
      (run.postEntryTrajectory t) ≤ acceptedRadius ∧ run.postEntryLossTrace t ≤ E) ∧
    (∀ t < N, trainableEuclideanDistance (run.postEntryTrajectory t)
      (run.postEntryTrajectory (t + 1)) ≤ stepRadius) ∧
    (∀ t < N, run.postEntryLossTrace (t + 1) ≤ run.postEntryLossTrace t -
      learningRate run.etaKick run.etaInfinity (t + 1) / 2 *
        trainableNormSq (run.parameterGradient (run.postEntryTrajectory t))) := by
  apply run.postEntry_fixedFilter_lossStoppedPathClosure N E acceptedRadius
    stepRadius radius H hacceptedRadius hstepRadius hmargin hH hInfinity
      hKick hstable hentry hpathBudget
  · intro t ht hball hloss
    exact run.postEntry_stepDistance_le_of_stoppedBallLoss hgradient t E
      acceptedRadius stepRadius hInfinity hKick hball hloss hstepBudget hstepRadius
  · exact hTaylor

#print axioms ScheduledMMNNRun.postEntry_fixedFilter_lossStoppedPathClosure
#print axioms ScheduledMMNNRun.postEntry_fixedFilter_lossStoppedPathClosure_of_stepBudget

end

end MMNNTrain
