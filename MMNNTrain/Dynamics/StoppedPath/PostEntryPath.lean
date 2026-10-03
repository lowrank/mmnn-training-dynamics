import MMNNTrain.Dynamics.Descent.EntryMovement
import MMNNTrain.Dynamics.Descent.Descent
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-!
Finite path-length bookkeeping for the accepted post-entry part of a
scheduled run.  The analytic stopped-trajectory argument supplies the
weighted gradient-energy bound; this file turns it, using only the exact
update and finite Cauchy--Schwarz, into the corresponding path budget.
-/

namespace MMNNTrain

noncomputable section

/-- The accumulated Euclidean/Frobenius length of the first `N` post-entry
segments.  It is the quantity which bounds the parameter displacement once
the usual Euclidean triangle inequality is invoked by a geometric module. -/
def ScheduledMMNNRun.postEntryPathLength {n r : ℕ}
    (run : ScheduledMMNNRun n r) (N : ℕ) : ℝ :=
  ∑ t ∈ Finset.range N,
    Real.sqrt (trainableDistanceSq (run.postEntryTrajectory t)
      (run.postEntryTrajectory (t + 1)))

/-- The accumulated post-entry weighted gradient energy. -/
def ScheduledMMNNRun.postEntryWeightedGradientEnergy {n r : ℕ}
    (run : ScheduledMMNNRun n r) (N : ℕ) : ℝ :=
  ∑ t ∈ Finset.range N,
    learningRate run.etaKick run.etaInfinity (t + 1) *
      trainableNormSq (run.parameterGradient (run.postEntryTrajectory t))

/-- Positive post-entry rates turn the square root of the exact one-step
movement into rate times gradient norm. -/
theorem ScheduledMMNNRun.sqrt_postEntry_distanceSq_step {n r : ℕ}
    (run : ScheduledMMNNRun n r) (t : ℕ)
    (hInfinity : 0 < run.etaInfinity)
    (hKick : run.etaInfinity < run.etaKick) :
    Real.sqrt (trainableDistanceSq (run.postEntryTrajectory t)
      (run.postEntryTrajectory (t + 1))) =
      learningRate run.etaKick run.etaInfinity (t + 1) *
        Real.sqrt (trainableNormSq
          (run.parameterGradient (run.postEntryTrajectory t))) := by
  rw [run.postEntry_distanceSq_step t]
  let eta := learningRate run.etaKick run.etaInfinity (t + 1)
  let gradient := run.parameterGradient (run.postEntryTrajectory t)
  have heta : 0 ≤ eta := by
    dsimp [eta]
    exact (lt_of_lt_of_le hInfinity
      (etaInfinity_lt_learningRate hInfinity hKick).le).le
  have hgradient : 0 ≤ trainableNormSq gradient := trainableNormSq_nonneg gradient
  rw [show eta ^ 2 * trainableNormSq gradient =
      (eta * Real.sqrt (trainableNormSq gradient)) ^ 2 by
        rw [mul_pow, Real.sq_sqrt hgradient]]
  rw [Real.sqrt_sq_eq_abs, abs_of_nonneg (mul_nonneg heta (Real.sqrt_nonneg _))]

/-- The path length has the expected sum-of-rate-times-gradient-norm form. -/
theorem ScheduledMMNNRun.postEntryPathLength_eq {n r : ℕ}
    (run : ScheduledMMNNRun n r) (N : ℕ)
    (hInfinity : 0 < run.etaInfinity)
    (hKick : run.etaInfinity < run.etaKick) :
    run.postEntryPathLength N =
      ∑ t ∈ Finset.range N,
        learningRate run.etaKick run.etaInfinity (t + 1) *
          Real.sqrt (trainableNormSq
            (run.parameterGradient (run.postEntryTrajectory t))) := by
  unfold ScheduledMMNNRun.postEntryPathLength
  apply Finset.sum_congr rfl
  intro t ht
  exact run.sqrt_postEntry_distanceSq_step t hInfinity hKick

/-- The weighted gradient energy is nonnegative under the positive schedule
assumptions used in the post-entry argument. -/
theorem ScheduledMMNNRun.postEntryWeightedGradientEnergy_nonneg {n r : ℕ}
    (run : ScheduledMMNNRun n r) (N : ℕ)
    (hInfinity : 0 < run.etaInfinity)
    (hKick : run.etaInfinity < run.etaKick) :
    0 ≤ run.postEntryWeightedGradientEnergy N := by
  unfold ScheduledMMNNRun.postEntryWeightedGradientEnergy
  apply Finset.sum_nonneg
  intro t ht
  exact mul_nonneg (lt_of_lt_of_le hInfinity
    (etaInfinity_lt_learningRate hInfinity hKick).le).le
    (trainableNormSq_nonneg _)

/-- Finite weighted Cauchy--Schwarz: the square of the accepted path length
is at most accumulated step size times accumulated weighted gradient energy. -/
theorem ScheduledMMNNRun.postEntryPathLength_sq_le {n r : ℕ}
    (run : ScheduledMMNNRun n r) (N : ℕ)
    (hInfinity : 0 < run.etaInfinity)
    (hKick : run.etaInfinity < run.etaKick) :
    run.postEntryPathLength N ^ 2 ≤
      (∑ t ∈ Finset.range N,
        learningRate run.etaKick run.etaInfinity (t + 1)) *
        run.postEntryWeightedGradientEnergy N := by
  rw [run.postEntryPathLength_eq N hInfinity hKick]
  unfold ScheduledMMNNRun.postEntryWeightedGradientEnergy
  refine Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul (Finset.range N)
    (fun t ht => (lt_of_lt_of_le hInfinity
      (etaInfinity_lt_learningRate hInfinity hKick).le).le)
    (fun t ht => mul_nonneg (lt_of_lt_of_le hInfinity
      (etaInfinity_lt_learningRate hInfinity hKick).le).le
      (trainableNormSq_nonneg _)) ?_
  intro t ht
  rw [mul_pow, Real.sq_sqrt (trainableNormSq_nonneg _)]
  apply le_of_eq
  ring

/-- The schedule contribution on `N` post-entry steps is at most its uniform
post-entry upper bound times `N`. -/
theorem ScheduledMMNNRun.sum_postEntry_learningRate_le {n r : ℕ}
    (run : ScheduledMMNNRun n r) (N : ℕ)
    (hInfinity : 0 < run.etaInfinity)
    (hKick : run.etaInfinity < run.etaKick) :
    (∑ t ∈ Finset.range N,
      learningRate run.etaKick run.etaInfinity (t + 1)) ≤
      2 * run.etaInfinity * N := by
  calc
    (∑ t ∈ Finset.range N,
        learningRate run.etaKick run.etaInfinity (t + 1)) ≤
        ∑ _t ∈ Finset.range N, 2 * run.etaInfinity := by
          apply Finset.sum_le_sum
          intro t ht
          exact (learningRate_postEntry_bounds (Nat.succ_le_succ (Nat.zero_le t))
            hInfinity hKick).2.le
    _ = 2 * run.etaInfinity * N := by
      simp
      ring

/-- A supplied stopped-path energy budget gives the finite partial path
budget with no model-specific assumptions beyond that energy inequality. -/
theorem ScheduledMMNNRun.postEntryPathLength_sq_le_of_weightedEnergy_le
    {n r : ℕ} (run : ScheduledMMNNRun n r) (N : ℕ) (energy : ℝ)
    (hInfinity : 0 < run.etaInfinity)
    (hKick : run.etaInfinity < run.etaKick)
    (henergy : run.postEntryWeightedGradientEnergy N ≤ energy) :
    run.postEntryPathLength N ^ 2 ≤
      (∑ t ∈ Finset.range N,
        learningRate run.etaKick run.etaInfinity (t + 1)) * energy := by
  calc
    run.postEntryPathLength N ^ 2 ≤
        (∑ t ∈ Finset.range N,
          learningRate run.etaKick run.etaInfinity (t + 1)) *
          run.postEntryWeightedGradientEnergy N :=
      run.postEntryPathLength_sq_le N hInfinity hKick
    _ ≤ (∑ t ∈ Finset.range N,
          learningRate run.etaKick run.etaInfinity (t + 1)) * energy := by
      apply mul_le_mul_of_nonneg_left henergy
      apply Finset.sum_nonneg
      intro t ht
      exact (lt_of_lt_of_le hInfinity
        (etaInfinity_lt_learningRate hInfinity hKick).le).le

/-- The manuscript's energy form `sum eta_t * ||g_t||² ≤ 2E`, together with
the schedule sandwich, yields the displayed squared path budget
`4 * E * etaInfinity * N`. -/
theorem ScheduledMMNNRun.postEntryPathLength_sq_le_manuscript_budget
    {n r : ℕ} (run : ScheduledMMNNRun n r) (N : ℕ) (E : ℝ)
    (hInfinity : 0 < run.etaInfinity)
    (hKick : run.etaInfinity < run.etaKick)
    (henergy : run.postEntryWeightedGradientEnergy N ≤ 2 * E) :
    run.postEntryPathLength N ^ 2 ≤ 4 * E * run.etaInfinity * N := by
  have hE : 0 ≤ E := by
    have hnonneg := run.postEntryWeightedGradientEnergy_nonneg N hInfinity hKick
    linarith
  calc
    run.postEntryPathLength N ^ 2 ≤
        (∑ t ∈ Finset.range N,
          learningRate run.etaKick run.etaInfinity (t + 1)) * (2 * E) :=
      run.postEntryPathLength_sq_le_of_weightedEnergy_le N (2 * E)
        hInfinity hKick henergy
    _ ≤ (2 * run.etaInfinity * N) * (2 * E) := by
      apply mul_le_mul_of_nonneg_right
        (run.sum_postEntry_learningRate_le N hInfinity hKick)
      linarith
    _ = 4 * E * run.etaInfinity * N := by ring

end

end MMNNTrain
