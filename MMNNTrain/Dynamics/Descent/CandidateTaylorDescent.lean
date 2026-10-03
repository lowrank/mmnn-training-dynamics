import MMNNTrain.Dynamics.Descent.CandidateSegment
import MMNNTrain.Dynamics.StoppedPath.StoppedTrajectoryRegion

/-!
The local candidate-segment Taylor interface and its deterministic descent
consequence.  The Hessian/Taylor estimate remains an analytic input, but this
file proves its exact conversion to the half-descent inequality used by the
finite stopped-region bootstrap.
-/

namespace MMNNTrain

noncomputable section

/-- The manuscript's `3 rho / 4` accepted-path budget and `rho / 10`
candidate-step budget place every fraction of the actual next update inside
the radius-`rho` ball. -/
theorem ScheduledMMNNRun.postEntryCandidateSegment_center_distance_le_of_threeQuarter_tenth
    {n r : ℕ} (run : ScheduledMMNNRun n r) (t : ℕ) (s rho : ℝ)
    (hrho : 0 ≤ rho) (hs : 0 ≤ s) (hsone : s ≤ 1)
    (haccepted : trainableEuclideanDistance (run.postEntryTrajectory 0)
      (run.postEntryTrajectory t) ≤ 3 * rho / 4)
    (hstep : trainableEuclideanDistance (run.postEntryTrajectory t)
      (run.postEntryTrajectory (t + 1)) ≤ rho / 10) :
    trainableEuclideanDistance (run.postEntryTrajectory 0)
      (run.postEntryCandidateSegment t s) ≤ rho := by
  apply run.postEntryCandidateSegment_center_distance_le t s (3 * rho / 4) (rho / 10) rho
  · positivity
  · exact hs
  · exact hsone
  · exact haccepted
  · exact hstep
  · nlinarith

/-- A Taylor descent inequality on one complete actual candidate segment
implies the usual half-descent inequality under the post-entry stability
bound.  The premise deliberately exposes the complete candidate segment:
callers must establish its spatial applicability before this lemma is used. -/
theorem ScheduledMMNNRun.postEntry_halfDescent_of_candidateTaylor
    {n r : ℕ} (run : ScheduledMMNNRun n r) (t : ℕ) (H rho : ℝ)
    (hH : 0 ≤ H) (hInfinity : 0 < run.etaInfinity)
    (hKick : run.etaInfinity < run.etaKick)
    (hstable : 2 * run.etaInfinity * H ≤ 1)
    (hsegment : ∀ s : ℝ, 0 ≤ s → s ≤ 1 →
      trainableEuclideanDistance (run.postEntryTrajectory 0)
        (run.postEntryCandidateSegment t s) ≤ rho)
    (hTaylor : (∀ s : ℝ, 0 ≤ s → s ≤ 1 →
        trainableEuclideanDistance (run.postEntryTrajectory 0)
          (run.postEntryCandidateSegment t s) ≤ rho) →
      populationLoss run.fixed (run.postEntryCandidateSegment t 1) run.target.eval ≤
        populationLoss run.fixed (run.postEntryTrajectory t) run.target.eval -
          learningRate run.etaKick run.etaInfinity (t + 1) *
            (1 - H * learningRate run.etaKick run.etaInfinity (t + 1) / 2) *
              trainableNormSq (run.parameterGradient (run.postEntryTrajectory t))) :
    run.postEntryLossTrace (t + 1) ≤ run.postEntryLossTrace t -
      learningRate run.etaKick run.etaInfinity (t + 1) / 2 *
        trainableNormSq (run.parameterGradient (run.postEntryTrajectory t)) := by
  have hrateUpper : learningRate run.etaKick run.etaInfinity (t + 1) ≤
      2 * run.etaInfinity :=
    (learningRate_postEntry_bounds (Nat.succ_le_succ (Nat.zero_le t)) hInfinity hKick).2.le
  have hrateNonneg : 0 ≤ learningRate run.etaKick run.etaInfinity (t + 1) :=
    (hInfinity.trans (etaInfinity_lt_learningRate hInfinity hKick)).le
  have hHrate : H * learningRate run.etaKick run.etaInfinity (t + 1) ≤ 1 := by
    have hscale := mul_le_mul_of_nonneg_left hrateUpper hH
    nlinarith
  have hfactor : 1 / 2 ≤
      1 - H * learningRate run.etaKick run.etaInfinity (t + 1) / 2 := by
    linarith
  have hscalar : learningRate run.etaKick run.etaInfinity (t + 1) / 2 ≤
      learningRate run.etaKick run.etaInfinity (t + 1) *
        (1 - H * learningRate run.etaKick run.etaInfinity (t + 1) / 2) := by
    calc
      learningRate run.etaKick run.etaInfinity (t + 1) / 2 =
          learningRate run.etaKick run.etaInfinity (t + 1) * (1 / 2) := by ring
      _ ≤ learningRate run.etaKick run.etaInfinity (t + 1) *
          (1 - H * learningRate run.etaKick run.etaInfinity (t + 1) / 2) :=
        mul_le_mul_of_nonneg_left hfactor hrateNonneg
  have hnorm : 0 ≤ trainableNormSq (run.parameterGradient (run.postEntryTrajectory t)) :=
    trainableNormSq_nonneg _
  have hdecrease : learningRate run.etaKick run.etaInfinity (t + 1) / 2 *
      trainableNormSq (run.parameterGradient (run.postEntryTrajectory t)) ≤
      learningRate run.etaKick run.etaInfinity (t + 1) *
        (1 - H * learningRate run.etaKick run.etaInfinity (t + 1) / 2) *
          trainableNormSq (run.parameterGradient (run.postEntryTrajectory t)) := by
    exact mul_le_mul_of_nonneg_right hscalar hnorm
  change populationLoss run.fixed (run.postEntryTrajectory (t + 1)) run.target.eval ≤
    populationLoss run.fixed (run.postEntryTrajectory t) run.target.eval -
      learningRate run.etaKick run.etaInfinity (t + 1) / 2 *
        trainableNormSq (run.parameterGradient (run.postEntryTrajectory t))
  have hTaylorApplied := hTaylor hsegment
  rw [run.postEntryCandidateSegment_one t] at hTaylorApplied
  exact hTaylorApplied.trans (sub_le_sub_left hdecrease _)

end

end MMNNTrain
