import MMNNTrain.Dynamics.Descent.CandidateSegment

/-!
Scalar candidate-step margins for a scheduled MMNN run.

The analytic shell may bound the squared population-gradient norm (for
example through a tangent-Jacobian envelope).  This module turns precisely
that scalar estimate into the `rho / 10` movement margin required by the
complete candidate-segment argument.  It proves no such analytic bound.
-/

namespace MMNNTrain

noncomputable section

/-- A scalar upper bound on the squared post-entry gradient, together with
the schedule and a squared movement budget, bounds the actual complete
post-entry update in the Euclidean/Frobenius metric. -/
theorem ScheduledMMNNRun.postEntry_stepDistance_le_of_gradientNormSq_margin
    {n r : ℕ} (run : ScheduledMMNNRun n r) (t : ℕ) (gradientBound stepRadius : ℝ)
    (hInfinity : 0 < run.etaInfinity) (hKick : run.etaInfinity < run.etaKick)
    (hgradient : trainableNormSq
      (run.parameterGradient (run.postEntryTrajectory t)) ≤ gradientBound)
    (hmargin : 4 * run.etaInfinity ^ 2 * gradientBound ≤ stepRadius ^ 2)
    (hstepRadius : 0 ≤ stepRadius) :
    trainableEuclideanDistance (run.postEntryTrajectory t)
      (run.postEntryTrajectory (t + 1)) ≤ stepRadius := by
  rw [trainableEuclideanDistance_eq_sqrt_trainableDistanceSq, Real.sqrt_le_left hstepRadius]
  exact (run.postEntry_distanceSq_step_le_of_normSq_le t gradientBound hInfinity hKick hgradient)
    |>.trans hmargin

/-- The same squared gradient-norm margin controls every point of the actual
candidate segment, not just the accepted endpoint. -/
theorem ScheduledMMNNRun.postEntryCandidateSegment_distance_le_of_gradientNormSq_margin
    {n r : ℕ} (run : ScheduledMMNNRun n r) (t : ℕ) (s gradientBound stepRadius : ℝ)
    (hInfinity : 0 < run.etaInfinity) (hKick : run.etaInfinity < run.etaKick)
    (hs : 0 ≤ s) (hsone : s ≤ 1)
    (hgradient : trainableNormSq
      (run.parameterGradient (run.postEntryTrajectory t)) ≤ gradientBound)
    (hmargin : 4 * run.etaInfinity ^ 2 * gradientBound ≤ stepRadius ^ 2)
    (hstepRadius : 0 ≤ stepRadius) :
    trainableEuclideanDistance (run.postEntryTrajectory t)
      (run.postEntryCandidateSegment t s) ≤ stepRadius := by
  apply run.postEntryCandidateSegment_distance_le_of_step t s stepRadius hstepRadius hs hsone
  exact run.postEntry_stepDistance_le_of_gradientNormSq_margin t gradientBound stepRadius
    hInfinity hKick hgradient hmargin hstepRadius

/-- A tangent-Jacobian-type bound of the form `||g||² <= K * E` supplies the
paper's `rho / 10` complete-candidate margin around an accepted iterate in
the `3 rho / 4` subball. -/
theorem ScheduledMMNNRun.postEntryCandidateSegment_center_distance_le_of_tangentBound
    {n r : ℕ} (run : ScheduledMMNNRun n r) (t : ℕ) (s energy tangentBound rho : ℝ)
    (hInfinity : 0 < run.etaInfinity) (hKick : run.etaInfinity < run.etaKick)
    (hrho : 0 ≤ rho) (hs : 0 ≤ s) (hsone : s ≤ 1)
    (haccepted : trainableEuclideanDistance (run.postEntryTrajectory 0)
      (run.postEntryTrajectory t) ≤ 3 * rho / 4)
    (hgradient : trainableNormSq
      (run.parameterGradient (run.postEntryTrajectory t)) ≤ tangentBound * energy)
    (hmargin : 4 * run.etaInfinity ^ 2 * (tangentBound * energy) ≤ (rho / 10) ^ 2) :
    trainableEuclideanDistance (run.postEntryTrajectory 0)
      (run.postEntryCandidateSegment t s) ≤ rho := by
  apply run.postEntryCandidateSegment_center_distance_le t s (3 * rho / 4) (rho / 10) rho
  · positivity
  · exact hs
  · exact hsone
  · exact haccepted
  · exact run.postEntry_stepDistance_le_of_gradientNormSq_margin t (tangentBound * energy)
      (rho / 10) hInfinity hKick hgradient hmargin (by positivity)
  · nlinarith

/-- If a local tangent-Jacobian envelope gives `||g_t||² <= K * loss_t`, the
accepted stopped-region loss bound turns it into the complete candidate-step
margin at that time. -/
theorem ScheduledMMNNRun.postEntryCandidateSegment_center_distance_le_of_loss_tangentBound
    {n r : ℕ} (run : ScheduledMMNNRun n r) (t : ℕ) (s energy tangentBound rho : ℝ)
    (hInfinity : 0 < run.etaInfinity) (hKick : run.etaInfinity < run.etaKick)
    (htangentBound : 0 ≤ tangentBound) (hrho : 0 ≤ rho) (hs : 0 ≤ s) (hsone : s ≤ 1)
    (haccepted : trainableEuclideanDistance (run.postEntryTrajectory 0)
      (run.postEntryTrajectory t) ≤ 3 * rho / 4)
    (hloss : run.postEntryLossTrace t ≤ energy)
    (hgradient : trainableNormSq
      (run.parameterGradient (run.postEntryTrajectory t)) ≤
        tangentBound * run.postEntryLossTrace t)
    (hmargin : 4 * run.etaInfinity ^ 2 * (tangentBound * energy) ≤ (rho / 10) ^ 2) :
    trainableEuclideanDistance (run.postEntryTrajectory 0)
      (run.postEntryCandidateSegment t s) ≤ rho := by
  apply run.postEntryCandidateSegment_center_distance_le_of_tangentBound t s energy tangentBound
    rho hInfinity hKick hrho hs hsone haccepted
  · exact hgradient.trans (mul_le_mul_of_nonneg_left hloss htangentBound)
  · exact hmargin

end

end MMNNTrain
