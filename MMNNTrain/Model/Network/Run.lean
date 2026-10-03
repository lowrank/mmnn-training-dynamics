import MMNNTrain.Model.Calculus.PopulationLoss
import MMNNTrain.Dynamics.Schedules.Schedule
import MMNNTrain.Model.Network.Training

/-!
A concrete scheduled MMNN run: fixed architecture, fixed trigonometric
target, exact simultaneous update, and the associated population-loss trace.
The remaining gradient-calculus and probability modules will impose analytic
properties on this object rather than introducing a separate abstract loss.
-/

namespace MMNNTrain

/-- The deterministic part of one realization of the manuscript's training
experiment.  Random initialization will later provide a distribution over
these runs. -/
structure ScheduledMMNNRun (n r : ℕ) where
  fixed : FixedParameters n r
  target : RealTrigPolynomial
  etaKick : ℝ
  etaInfinity : ℝ
  parameterGradient : TrainableParameters n r → TrainableParameters n r
  trajectory : ℕ → TrainableParameters n r
  exact_update : IsExactSimultaneousGD parameterGradient
    (learningRate etaKick etaInfinity) trajectory

noncomputable section

/-- The actual population-loss sequence of a scheduled MMNN run. -/
def ScheduledMMNNRun.lossTrace {n r : ℕ} (run : ScheduledMMNNRun n r) :
    ℕ → ℝ :=
  populationLossTrace run.fixed run.target.eval run.trajectory

/-- Reindex a run at the entry iterate `theta_1`, as in the deterministic
post-entry descent argument. -/
def ScheduledMMNNRun.postEntryTrajectory {n r : ℕ}
    (run : ScheduledMMNNRun n r) : ℕ → TrainableParameters n r :=
  fun t => run.trajectory (t + 1)

/-- The corresponding post-entry population-loss sequence. -/
def ScheduledMMNNRun.postEntryLossTrace {n r : ℕ}
    (run : ScheduledMMNNRun n r) : ℕ → ℝ :=
  fun t => run.lossTrace (t + 1)

/-- After reindexing at entry, the exact update uses precisely the
post-entry portion of the manuscript's rate schedule. -/
theorem ScheduledMMNNRun.postEntry_exact_update {n r : ℕ}
    (run : ScheduledMMNNRun n r) :
    IsExactSimultaneousGD run.parameterGradient
      (fun t => learningRate run.etaKick run.etaInfinity (t + 1))
      run.postEntryTrajectory := by
  intro t
  simpa only [ScheduledMMNNRun.postEntryTrajectory, Nat.add_assoc,
    Nat.add_comm, Nat.add_left_comm] using run.exact_update (t + 1)

/-- The concrete loss trace has the nonnegativity required by the descent
reduction. -/
theorem ScheduledMMNNRun.lossTrace_nonneg {n r : ℕ}
    (run : ScheduledMMNNRun n r) (m : ℕ) : 0 ≤ run.lossTrace m :=
  populationLossTrace_nonneg _ _ _ _

/-- The shifted loss trace is likewise nonnegative at every post-entry time. -/
theorem ScheduledMMNNRun.postEntryLossTrace_nonneg {n r : ℕ}
    (run : ScheduledMMNNRun n r) (t : ℕ) : 0 ≤ run.postEntryLossTrace t :=
  run.lossTrace_nonneg (t + 1)

end

end MMNNTrain
