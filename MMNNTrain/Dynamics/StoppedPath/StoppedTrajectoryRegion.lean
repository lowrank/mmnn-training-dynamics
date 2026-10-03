import MMNNTrain.Dynamics.StoppedPath.StoppedTrajectoryPrefix

/-!
The finite stopped-region bootstrap for the concrete post-entry MMNN run.
Unlike the earlier ball-only interface, local analytic inputs here are used
only while both the radius and entry-loss bounds hold.
-/

namespace MMNNTrain

noncomputable section

/-- Half descent on the stopped radius-and-loss region keeps every post-entry
iterate in that same region through a finite horizon. -/
theorem ScheduledMMNNRun.postEntry_stoppedRegion_of_local_halfDescent
    {n r : ℕ} (run : ScheduledMMNNRun n r) (N : ℕ) (E rho : ℝ)
    (hrho : 0 ≤ rho) (hInfinity : 0 < run.etaInfinity)
    (hKick : run.etaInfinity < run.etaKick) (hentry : run.postEntryLossTrace 0 ≤ E)
    (hbudget : 4 * E * run.etaInfinity * N ≤ rho ^ 2)
    (hdescent : ∀ t < N,
      trainableEuclideanDistance (run.postEntryTrajectory 0) (run.postEntryTrajectory t) ≤ rho →
      run.postEntryLossTrace t ≤ E →
      run.postEntryLossTrace (t + 1) ≤ run.postEntryLossTrace t -
        learningRate run.etaKick run.etaInfinity (t + 1) / 2 *
          trainableNormSq (run.parameterGradient (run.postEntryTrajectory t))) :
    ∀ t ≤ N, trainableEuclideanDistance (run.postEntryTrajectory 0)
      (run.postEntryTrajectory t) ≤ rho ∧ run.postEntryLossTrace t ≤ E := by
  intro t ht
  induction t using Nat.strong_induction_on with
  | h t ih =>
      cases t with
      | zero =>
          constructor
          · simpa [ScheduledMMNNRun.postEntryTrajectory, trainableEuclideanDistance] using hrho
          · exact hentry
      | succ t =>
          have hprefix : ∀ s < t + 1, run.postEntryLossTrace (s + 1) ≤
              run.postEntryLossTrace s -
                learningRate run.etaKick run.etaInfinity (s + 1) / 2 *
                  trainableNormSq (run.parameterGradient (run.postEntryTrajectory s)) := by
            intro s hs
            rcases ih s hs
              ((Nat.le_of_lt_succ hs).trans ((Nat.le_succ t).trans ht)) with ⟨hdistance, hloss⟩
            exact hdescent s (hs.trans_le ht) hdistance hloss
          have henergy : run.postEntryWeightedGradientEnergy (t + 1) ≤ 2 * E :=
            run.postEntryWeightedGradientEnergy_le_of_halfDescent (t + 1) E hentry hprefix
          have htime : ((t + 1 : ℕ) : ℝ) ≤ (N : ℝ) := by
            exact_mod_cast ht
          have hE : 0 ≤ E := by
            exact run.postEntryLossTrace_nonneg 0 |>.trans hentry
          have hscale : 4 * E * run.etaInfinity * ((t + 1 : ℕ) : ℝ) ≤
              4 * E * run.etaInfinity * N := by
            exact mul_le_mul_of_nonneg_left htime (by positivity)
          have hdistance : trainableEuclideanDistance (run.postEntryTrajectory 0)
              (run.postEntryTrajectory (t + 1)) ≤ rho :=
            run.trainableEuclideanDistance_postEntry_le_of_manuscript_budget_uniform
              (t + 1) E rho hrho hInfinity hKick henergy (hscale.trans hbudget) (t + 1) le_rfl
          have hprevious := ih t (Nat.lt_succ_self t) ((Nat.le_succ t).trans ht)
          have hlast := hdescent t (Nat.lt_of_succ_le ht) hprevious.1 hprevious.2
          have hrate_nonneg : 0 ≤ learningRate run.etaKick run.etaInfinity (t + 1) / 2 := by
            exact div_nonneg
              (lt_of_lt_of_le hInfinity (etaInfinity_lt_learningRate hInfinity hKick).le).le
              (by norm_num)
          refine ⟨hdistance, ?_⟩
          calc
            run.postEntryLossTrace (t + 1) ≤ run.postEntryLossTrace t -
                learningRate run.etaKick run.etaInfinity (t + 1) / 2 *
                  trainableNormSq (run.parameterGradient (run.postEntryTrajectory t)) := hlast
            _ ≤ run.postEntryLossTrace t := by
              exact sub_le_self _ (mul_nonneg hrate_nonneg (trainableNormSq_nonneg _))
            _ ≤ E := hprevious.2

/-- Local descent and PL required only on the stopped region yield a finite
post-entry contraction. -/
theorem ScheduledMMNNRun.postEntryPrefixOneStepDescent_of_local_stoppedRegion
    {n r : ℕ} (run : ScheduledMMNNRun n r) (N : ℕ) (E rho nmu : ℝ)
    (hrho : 0 ≤ rho) (hInfinity : 0 < run.etaInfinity)
    (hKick : run.etaInfinity < run.etaKick) (hnmu : 0 ≤ nmu)
    (hrate : run.etaInfinity * nmu / 2 ≤ 1)
    (hentry : run.postEntryLossTrace 0 ≤ E)
    (hbudget : 4 * E * run.etaInfinity * N ≤ rho ^ 2)
    (hdescent : ∀ t < N,
      trainableEuclideanDistance (run.postEntryTrajectory 0) (run.postEntryTrajectory t) ≤ rho →
      run.postEntryLossTrace t ≤ E →
      run.postEntryLossTrace (t + 1) ≤ run.postEntryLossTrace t -
        learningRate run.etaKick run.etaInfinity (t + 1) / 2 *
          trainableNormSq (run.parameterGradient (run.postEntryTrajectory t)))
    (hpl : ∀ t < N,
      trainableEuclideanDistance (run.postEntryTrajectory 0) (run.postEntryTrajectory t) ≤ rho →
      run.postEntryLossTrace t ≤ E →
      nmu * run.postEntryLossTrace t ≤
        trainableNormSq (run.parameterGradient (run.postEntryTrajectory t))) :
    PrefixOneStepDescent run.postEntryLossTrace (run.etaInfinity * nmu / 2) N := by
  have hregion := run.postEntry_stoppedRegion_of_local_halfDescent N E rho hrho hInfinity hKick
    hentry hbudget hdescent
  exact run.postEntryPrefixOneStepDescent_of_local_halfDescent_pl N E rho nmu hrho hInfinity
    hKick hnmu hrate hentry hbudget
      (fun t ht _ => hdescent t ht (hregion t (Nat.le_of_lt ht)).1
        (hregion t (Nat.le_of_lt ht)).2)
      (fun t ht _ => hpl t ht (hregion t (Nat.le_of_lt ht)).1
        (hregion t (Nat.le_of_lt ht)).2)

/-- The stopped-region hypotheses also export the manuscript's exponential
post-entry decay through the certified finite prefix. -/
theorem ScheduledMMNNRun.postEntry_exponential_bound_of_local_stoppedRegion
    {n r : ℕ} (run : ScheduledMMNNRun n r) (N : ℕ) (E rho nmu : ℝ)
    (hrho : 0 ≤ rho) (hInfinity : 0 < run.etaInfinity)
    (hKick : run.etaInfinity < run.etaKick) (hnmu : 0 ≤ nmu)
    (hrate : run.etaInfinity * nmu / 2 ≤ 1)
    (hentry : run.postEntryLossTrace 0 ≤ E)
    (hbudget : 4 * E * run.etaInfinity * N ≤ rho ^ 2)
    (hdescent : ∀ t < N,
      trainableEuclideanDistance (run.postEntryTrajectory 0) (run.postEntryTrajectory t) ≤ rho →
      run.postEntryLossTrace t ≤ E →
      run.postEntryLossTrace (t + 1) ≤ run.postEntryLossTrace t -
        learningRate run.etaKick run.etaInfinity (t + 1) / 2 *
          trainableNormSq (run.parameterGradient (run.postEntryTrajectory t)))
    (hpl : ∀ t < N,
      trainableEuclideanDistance (run.postEntryTrajectory 0) (run.postEntryTrajectory t) ≤ rho →
      run.postEntryLossTrace t ≤ E →
      nmu * run.postEntryLossTrace t ≤
        trainableNormSq (run.parameterGradient (run.postEntryTrajectory t)))
    {t : ℕ} (ht : t ≤ N) :
    run.postEntryLossTrace t ≤
      Real.exp (-(run.etaInfinity * nmu / 2) * (t : ℝ)) * run.postEntryLossTrace 0 := by
  exact
    (run.postEntryPrefixOneStepDescent_of_local_stoppedRegion N E rho nmu hrho hInfinity hKick
      hnmu hrate hentry hbudget hdescent hpl).exponential_bound ht

/-- The exact paper-horizon conclusion needs the local estimates only while
the trajectory remains in the declared stopped region. -/
theorem ScheduledMMNNRun.postEntry_captureBy_paperHorizon_of_local_stoppedRegion
    {n r : ℕ} (run : ScheduledMMNNRun n r) (E rho nmu epsilon : ℝ)
    (hrho : 0 ≤ rho) (hInfinity : 0 < run.etaInfinity)
    (hKick : run.etaInfinity < run.etaKick) (hnmu : 0 < nmu)
    (hrate : run.etaInfinity * nmu / 2 ≤ 1) (hepsilon : 0 < epsilon)
    (hentry : run.postEntryLossTrace 0 ≤ E)
    (hbudget : 4 * E * run.etaInfinity *
      paperHorizon (run.postEntryLossTrace 0) epsilon (run.etaInfinity * nmu / 2) ≤ rho ^ 2)
    (hdescent : ∀ t <
      paperHorizon (run.postEntryLossTrace 0) epsilon (run.etaInfinity * nmu / 2),
      trainableEuclideanDistance (run.postEntryTrajectory 0) (run.postEntryTrajectory t) ≤ rho →
      run.postEntryLossTrace t ≤ E →
      run.postEntryLossTrace (t + 1) ≤ run.postEntryLossTrace t -
        learningRate run.etaKick run.etaInfinity (t + 1) / 2 *
          trainableNormSq (run.parameterGradient (run.postEntryTrajectory t)))
    (hpl : ∀ t <
      paperHorizon (run.postEntryLossTrace 0) epsilon (run.etaInfinity * nmu / 2),
      trainableEuclideanDistance (run.postEntryTrajectory 0) (run.postEntryTrajectory t) ≤ rho →
      run.postEntryLossTrace t ≤ E →
      nmu * run.postEntryLossTrace t ≤
        trainableNormSq (run.parameterGradient (run.postEntryTrajectory t))) :
    HitsBy run.postEntryLossTrace epsilon
      (paperHorizon (run.postEntryLossTrace 0) epsilon (run.etaInfinity * nmu / 2)) := by
  by_cases hcaptured : run.postEntryLossTrace 0 ≤ epsilon
  · exact ⟨0, Nat.zero_le _, hcaptured⟩
  · apply PrefixOneStepDescent.captureBy_paperHorizon
      (run.postEntryPrefixOneStepDescent_of_local_stoppedRegion
        (paperHorizon (run.postEntryLossTrace 0) epsilon (run.etaInfinity * nmu / 2))
        E rho nmu hrho hInfinity hKick hnmu.le hrate hentry hbudget hdescent hpl)
    · exact hepsilon
    · exact lt_of_not_ge hcaptured
    · exact div_pos (mul_pos hInfinity hnmu) (by norm_num)
    · rfl

end

end MMNNTrain
