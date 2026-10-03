import MMNNTrain.Dynamics.StoppedPath.StoppedPath

/-!
The deterministic finite-path upgrade of the endpoint stopped-path bound.
An energy budget at a horizon controls every earlier post-entry iterate, since
each weighted-gradient-energy summand is nonnegative under the post-entry
schedule assumptions.
-/

namespace MMNNTrain

noncomputable section

/-- Under the positive post-entry schedule, weighted gradient energy is
monotone in its finite horizon. -/
theorem ScheduledMMNNRun.postEntryWeightedGradientEnergy_mono
    {n r : ℕ} (run : ScheduledMMNNRun n r) {t N : ℕ}
    (ht : t ≤ N)
    (hInfinity : 0 < run.etaInfinity)
    (hKick : run.etaInfinity < run.etaKick) :
    run.postEntryWeightedGradientEnergy t ≤ run.postEntryWeightedGradientEnergy N := by
  unfold ScheduledMMNNRun.postEntryWeightedGradientEnergy
  apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.2 ht)
  intro s hs hsnot
  exact mul_nonneg
    (lt_of_lt_of_le hInfinity (etaInfinity_lt_learningRate hInfinity hKick).le).le
    (trainableNormSq_nonneg _)

/-- A single manuscript weighted-energy budget keeps every iterate through its
horizon in the same Euclidean/Frobenius ball.  This is a deterministic
finite-path conversion only; it supplies no adaptive trajectory estimate. -/
theorem ScheduledMMNNRun.trainableEuclideanDistance_postEntry_le_of_manuscript_budget_uniform
    {n r : ℕ} (run : ScheduledMMNNRun n r) (N : ℕ) (E ρ : ℝ)
    (hρ : 0 ≤ ρ)
    (hInfinity : 0 < run.etaInfinity)
    (hKick : run.etaInfinity < run.etaKick)
    (henergy : run.postEntryWeightedGradientEnergy N ≤ 2 * E)
    (hbudget : 4 * E * run.etaInfinity * N ≤ ρ ^ 2) :
    ∀ t ≤ N, trainableEuclideanDistance (run.postEntryTrajectory 0)
      (run.postEntryTrajectory t) ≤ ρ := by
  intro t ht
  have henergy_t : run.postEntryWeightedGradientEnergy t ≤ 2 * E :=
    (run.postEntryWeightedGradientEnergy_mono ht hInfinity hKick).trans henergy
  have hE : 0 ≤ E := by
    have hnonneg := run.postEntryWeightedGradientEnergy_nonneg N hInfinity hKick
    linarith
  have ht_real : (t : ℝ) ≤ N := by exact_mod_cast ht
  have htime : 4 * E * run.etaInfinity * t ≤ 4 * E * run.etaInfinity * N := by
    exact mul_le_mul_of_nonneg_left ht_real (by positivity)
  exact run.trainableEuclideanDistance_postEntry_le_of_manuscript_budget t E ρ hρ
    hInfinity hKick henergy_t (htime.trans hbudget)

end

end MMNNTrain
