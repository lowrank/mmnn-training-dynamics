import MMNNTrain.Model.Network.TrainableMetric

/-!
The complete affine candidate segment of one simultaneous-GD update.

The stopped-path argument must establish spatial applicability of a Taylor
estimate before using the endpoint descent that Taylor supplies.  This module
keeps that order explicit in the genuine Euclidean/Frobenius metric.
-/

namespace MMNNTrain

noncomputable section

/-- The fraction-`s` point on the simultaneous-GD update from `parameters`
in the supplied gradient direction. -/
def trainableCandidateSegment {n r : ℕ} (parameters gradient : TrainableParameters n r)
    (eta s : ℝ) : TrainableParameters n r :=
  simultaneousStep parameters gradient (s * eta)

/-- At fraction one the candidate segment is exactly the simultaneous-GD
endpoint. -/
theorem trainableCandidateSegment_one {n r : ℕ}
    (parameters gradient : TrainableParameters n r) (eta : ℝ) :
    trainableCandidateSegment parameters gradient eta 1 =
      simultaneousStep parameters gradient eta := by
  simp only [trainableCandidateSegment, one_mul]

/-- The squared movement to a candidate point is `s²` times the squared
movement of the complete simultaneous-GD update. -/
theorem trainableDistanceSq_trainableCandidateSegment {n r : ℕ}
    (parameters gradient : TrainableParameters n r) (eta s : ℝ) :
    trainableDistanceSq parameters (trainableCandidateSegment parameters gradient eta s) =
      s ^ 2 * trainableDistanceSq parameters (simultaneousStep parameters gradient eta) := by
  rw [trainableCandidateSegment, trainableDistanceSq_simultaneousStep,
    trainableDistanceSq_simultaneousStep]
  ring

/-- Every fraction of an update has no greater Euclidean/Frobenius movement
than the complete update. -/
theorem trainableEuclideanDistance_candidateSegment_le_of_fullStep {n r : ℕ}
    (parameters gradient : TrainableParameters n r) (eta s delta : ℝ)
    (hdelta : 0 ≤ delta) (hs : 0 ≤ s) (hsone : s ≤ 1)
    (hstep : trainableEuclideanDistance parameters
      (simultaneousStep parameters gradient eta) ≤ delta) :
    trainableEuclideanDistance parameters
      (trainableCandidateSegment parameters gradient eta s) ≤ delta := by
  rw [trainableEuclideanDistance_eq_sqrt_trainableDistanceSq,
    Real.sqrt_le_left hdelta]
  have hstepSq : trainableDistanceSq parameters
      (simultaneousStep parameters gradient eta) ≤ delta ^ 2 := by
    rw [← Real.sqrt_le_left hdelta,
      ← trainableEuclideanDistance_eq_sqrt_trainableDistanceSq]
    exact hstep
  have hsSq : s ^ 2 ≤ 1 := by nlinarith
  calc
    trainableDistanceSq parameters (trainableCandidateSegment parameters gradient eta s) =
        s ^ 2 * trainableDistanceSq parameters (simultaneousStep parameters gradient eta) :=
      trainableDistanceSq_trainableCandidateSegment _ _ _ _
    _ ≤ s ^ 2 * delta ^ 2 :=
      mul_le_mul_of_nonneg_left hstepSq (sq_nonneg s)
    _ ≤ 1 * delta ^ 2 :=
      mul_le_mul_of_nonneg_right hsSq (sq_nonneg delta)
    _ = delta ^ 2 := by ring

/-- A radius budget for the accepted iterate and a radius budget for one
complete update place every candidate-segment point in the stopped ball. -/
theorem trainableEuclideanDistance_center_candidateSegment_le {n r : ℕ}
    (center parameters gradient : TrainableParameters n r) (eta s acceptedRadius stepRadius rho : ℝ)
    (hstepRadius : 0 ≤ stepRadius) (hs : 0 ≤ s) (hsone : s ≤ 1)
    (haccepted : trainableEuclideanDistance center parameters ≤ acceptedRadius)
    (hstep : trainableEuclideanDistance parameters
      (simultaneousStep parameters gradient eta) ≤ stepRadius)
    (hmargin : acceptedRadius + stepRadius ≤ rho) :
    trainableEuclideanDistance center
      (trainableCandidateSegment parameters gradient eta s) ≤ rho := by
  calc
    trainableEuclideanDistance center
        (trainableCandidateSegment parameters gradient eta s) ≤
        trainableEuclideanDistance center parameters +
          trainableEuclideanDistance parameters
            (trainableCandidateSegment parameters gradient eta s) :=
      trainableEuclideanDistance_triangle _ _ _
    _ ≤ acceptedRadius + stepRadius := by
      exact add_le_add haccepted
        (trainableEuclideanDistance_candidateSegment_le_of_fullStep parameters gradient eta s
          stepRadius hstepRadius hs hsone hstep)
    _ ≤ rho := hmargin

/-- The actual candidate segment attached to the `t`-th post-entry update. -/
def ScheduledMMNNRun.postEntryCandidateSegment {n r : ℕ} (run : ScheduledMMNNRun n r)
    (t : ℕ) (s : ℝ) : TrainableParameters n r :=
  trainableCandidateSegment (run.postEntryTrajectory t)
    (run.parameterGradient (run.postEntryTrajectory t))
    (learningRate run.etaKick run.etaInfinity (t + 1)) s

/-- The actual candidate segment has the actual next post-entry iterate as
its fraction-one endpoint. -/
theorem ScheduledMMNNRun.postEntryCandidateSegment_one {n r : ℕ}
    (run : ScheduledMMNNRun n r) (t : ℕ) :
    run.postEntryCandidateSegment t 1 = run.postEntryTrajectory (t + 1) := by
  unfold ScheduledMMNNRun.postEntryCandidateSegment
  rw [trainableCandidateSegment_one, run.postEntry_step_eq]

/-- A one-step movement bound puts every point of the actual candidate
segment within the same movement budget from its accepted start. -/
theorem ScheduledMMNNRun.postEntryCandidateSegment_distance_le_of_step {n r : ℕ}
    (run : ScheduledMMNNRun n r) (t : ℕ) (s delta : ℝ)
    (hdelta : 0 ≤ delta) (hs : 0 ≤ s) (hsone : s ≤ 1)
    (hstep : trainableEuclideanDistance (run.postEntryTrajectory t)
      (run.postEntryTrajectory (t + 1)) ≤ delta) :
    trainableEuclideanDistance (run.postEntryTrajectory t)
      (run.postEntryCandidateSegment t s) ≤ delta := by
  unfold ScheduledMMNNRun.postEntryCandidateSegment
  rw [run.postEntry_step_eq t] at hstep
  exact trainableEuclideanDistance_candidateSegment_le_of_fullStep _ _ _ _ _
    hdelta hs hsone hstep

/-- The paper's accepted-radius plus candidate-step margin controls the
complete actual candidate segment, rather than only its endpoint. -/
theorem ScheduledMMNNRun.postEntryCandidateSegment_center_distance_le {n r : ℕ}
    (run : ScheduledMMNNRun n r) (t : ℕ) (s acceptedRadius stepRadius rho : ℝ)
    (hstepRadius : 0 ≤ stepRadius) (hs : 0 ≤ s) (hsone : s ≤ 1)
    (haccepted : trainableEuclideanDistance (run.postEntryTrajectory 0)
      (run.postEntryTrajectory t) ≤ acceptedRadius)
    (hstep : trainableEuclideanDistance (run.postEntryTrajectory t)
      (run.postEntryTrajectory (t + 1)) ≤ stepRadius)
    (hmargin : acceptedRadius + stepRadius ≤ rho) :
    trainableEuclideanDistance (run.postEntryTrajectory 0)
      (run.postEntryCandidateSegment t s) ≤ rho := by
  unfold ScheduledMMNNRun.postEntryCandidateSegment
  rw [run.postEntry_step_eq t] at hstep
  exact trainableEuclideanDistance_center_candidateSegment_le
    (center := run.postEntryTrajectory 0) (parameters := run.postEntryTrajectory t)
    (gradient := run.parameterGradient (run.postEntryTrajectory t))
    (eta := learningRate run.etaKick run.etaInfinity (t + 1)) (s := s)
    (acceptedRadius := acceptedRadius) (stepRadius := stepRadius) (rho := rho)
    hstepRadius hs hsone haccepted hstep hmargin

end

end MMNNTrain
