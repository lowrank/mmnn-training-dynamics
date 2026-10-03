import MMNNTrain.Model.Network.Run
import MMNNTrain.Model.Network.TrainableSpace

/-!
Exact parameter movement along the post-entry portion of a scheduled MMNN
run.  These identities separate the purely algebraic cost of moving the
parameters from the model-specific task of bounding the population gradient.
-/

namespace MMNNTrain

noncomputable section

/-- Reindexed consecutive iterates obey the scheduled simultaneous update. -/
theorem ScheduledMMNNRun.postEntry_step_eq {n r : ℕ}
    (run : ScheduledMMNNRun n r) (t : ℕ) :
    run.postEntryTrajectory (t + 1) =
      simultaneousStep (run.postEntryTrajectory t)
        (run.parameterGradient (run.postEntryTrajectory t))
        (learningRate run.etaKick run.etaInfinity (t + 1)) := by
  simpa only [IsExactSimultaneousGD] using run.postEntry_exact_update t

/-- The exact squared Frobenius movement of one post-entry iterate. -/
theorem ScheduledMMNNRun.postEntry_distanceSq_step {n r : ℕ}
    (run : ScheduledMMNNRun n r) (t : ℕ) :
    trainableDistanceSq (run.postEntryTrajectory t)
      (run.postEntryTrajectory (t + 1)) =
      learningRate run.etaKick run.etaInfinity (t + 1) ^ 2 *
        trainableNormSq (run.parameterGradient (run.postEntryTrajectory t)) := by
  rw [run.postEntry_step_eq t]
  exact trainableDistanceSq_simultaneousStep _ _ _

/-- Post-entry squared movement is bounded using only the schedule sandwich.
This makes a uniform gradient-norm estimate immediately into a movement
estimate, without exposing individual parameter blocks. -/
theorem ScheduledMMNNRun.postEntry_distanceSq_step_le {n r : ℕ}
    (run : ScheduledMMNNRun n r) (t : ℕ)
    (hInfinity : 0 < run.etaInfinity)
    (hKick : run.etaInfinity < run.etaKick) :
    trainableDistanceSq (run.postEntryTrajectory t)
      (run.postEntryTrajectory (t + 1)) ≤
      4 * run.etaInfinity ^ 2 *
        trainableNormSq (run.parameterGradient (run.postEntryTrajectory t)) := by
  rw [run.postEntry_distanceSq_step t]
  have hrate : learningRate run.etaKick run.etaInfinity (t + 1) <
      2 * run.etaInfinity :=
    (learningRate_postEntry_bounds (Nat.succ_le_succ (Nat.zero_le t))
      hInfinity hKick).2
  have hrate_nonneg : 0 ≤ learningRate run.etaKick run.etaInfinity (t + 1) :=
    le_trans hInfinity.le (etaInfinity_lt_learningRate hInfinity hKick).le
  have hsq : learningRate run.etaKick run.etaInfinity (t + 1) ^ 2 ≤
      4 * run.etaInfinity ^ 2 := by
    nlinarith
  have hgradient : 0 ≤
      trainableNormSq (run.parameterGradient (run.postEntryTrajectory t)) :=
    trainableNormSq_nonneg _
  exact mul_le_mul_of_nonneg_right hsq hgradient

/-- A scalar post-entry gradient bound yields the corresponding exact
schedule-based parameter-movement bound. -/
theorem ScheduledMMNNRun.postEntry_distanceSq_step_le_of_normSq_le
    {n r : ℕ} (run : ScheduledMMNNRun n r) (t : ℕ) (G : ℝ)
    (hInfinity : 0 < run.etaInfinity)
    (hKick : run.etaInfinity < run.etaKick)
    (hgradient : trainableNormSq
      (run.parameterGradient (run.postEntryTrajectory t)) ≤ G) :
    trainableDistanceSq (run.postEntryTrajectory t)
      (run.postEntryTrajectory (t + 1)) ≤ 4 * run.etaInfinity ^ 2 * G := by
  calc
    trainableDistanceSq (run.postEntryTrajectory t)
        (run.postEntryTrajectory (t + 1)) ≤
        4 * run.etaInfinity ^ 2 *
          trainableNormSq (run.parameterGradient (run.postEntryTrajectory t)) :=
      run.postEntry_distanceSq_step_le t hInfinity hKick
    _ ≤ 4 * run.etaInfinity ^ 2 * G := by
      exact mul_le_mul_of_nonneg_left hgradient (by positivity)

end

end MMNNTrain
