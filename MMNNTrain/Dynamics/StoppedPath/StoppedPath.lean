import MMNNTrain.Model.Network.TrainableMetric

/-!
The deterministic stopped-path radius consequence of the manuscript's
weighted-energy budget.  This is an endpoint statement in the genuine
Euclidean/Frobenius metric on trainable parameters.
-/

namespace MMNNTrain

noncomputable section

/-- A manuscript weighted-energy budget and its scalar radius check keep the
post-entry endpoint in the specified Euclidean/Frobenius ball. -/
theorem ScheduledMMNNRun.trainableEuclideanDistance_postEntry_le_of_manuscript_budget
    {n r : ℕ} (run : ScheduledMMNNRun n r) (N : ℕ) (E ρ : ℝ)
    (hρ : 0 ≤ ρ)
    (hInfinity : 0 < run.etaInfinity)
    (hKick : run.etaInfinity < run.etaKick)
    (henergy : run.postEntryWeightedGradientEnergy N ≤ 2 * E)
    (hbudget : 4 * E * run.etaInfinity * N ≤ ρ ^ 2) :
    trainableEuclideanDistance (run.postEntryTrajectory 0)
      (run.postEntryTrajectory N) ≤ ρ := by
  have hpath_sq : run.postEntryPathLength N ^ 2 ≤
      4 * E * run.etaInfinity * N :=
    run.postEntryPathLength_sq_le_manuscript_budget N E hInfinity hKick henergy
  have hpath_sq_radius : run.postEntryPathLength N ^ 2 ≤ ρ ^ 2 :=
    hpath_sq.trans hbudget
  have hpath_nonneg : 0 ≤ run.postEntryPathLength N := by
    unfold ScheduledMMNNRun.postEntryPathLength
    exact Finset.sum_nonneg fun _ _ => Real.sqrt_nonneg _
  calc
    trainableEuclideanDistance (run.postEntryTrajectory 0)
        (run.postEntryTrajectory N) ≤ run.postEntryPathLength N :=
      run.trainableEuclideanDistance_postEntry_le_pathLength N
    _ ≤ ρ := by
      nlinarith [sq_nonneg (run.postEntryPathLength N + ρ)]

end

end MMNNTrain
