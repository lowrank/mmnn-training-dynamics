import MMNNTrain.Dynamics.Schedules.ScheduledFixedFilterCaptureHorizon
import MMNNTrain.Dynamics.Descent.CandidateTaylorDescent

/-!
# Noncircular stopped-path closure for the fixed-filter argument

A step margin and a Taylor estimate are needed only at accepted iterates.
Half descent there, plus the manuscript path-energy budget, inductively
keeps the complete prefix accepted.  No global accepted-path or global
half-descent premise is assumed.
-/

namespace MMNNTrain

open MeasureTheory

noncomputable section

/-- Local complete-step and segment-Taylor estimates close the stopped path,
yielding exactly the three global prefix facts consumed by the fixed-filter
horizon theorem. -/
theorem ScheduledMMNNRun.postEntry_fixedFilter_stoppedPathClosure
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
      (run.postEntryTrajectory t) ≤ acceptedRadius) ∧
    (∀ t < N, trainableEuclideanDistance (run.postEntryTrajectory t)
      (run.postEntryTrajectory (t + 1)) ≤ stepRadius) ∧
    (∀ t < N, run.postEntryLossTrace (t + 1) ≤ run.postEntryLossTrace t -
      learningRate run.etaKick run.etaInfinity (t + 1) / 2 *
        trainableNormSq (run.parameterGradient (run.postEntryTrajectory t))) := by
  have hlocalDescent (t : ℕ) (ht : t < N)
      (haccepted : trainableEuclideanDistance (run.postEntryTrajectory 0)
        (run.postEntryTrajectory t) ≤ acceptedRadius) :
      run.postEntryLossTrace (t + 1) ≤ run.postEntryLossTrace t -
        learningRate run.etaKick run.etaInfinity (t + 1) / 2 *
          trainableNormSq (run.parameterGradient (run.postEntryTrajectory t)) := by
    have hsegment : ∀ s : ℝ, 0 ≤ s → s ≤ 1 →
        trainableEuclideanDistance (run.postEntryTrajectory 0)
          (run.postEntryCandidateSegment t s) ≤ radius := by
      intro s hs hsone
      exact run.postEntryCandidateSegment_center_distance_le t s
        acceptedRadius stepRadius radius hstepRadius hs hsone haccepted
          (hstepLocal t ht haccepted) hmargin
    exact run.postEntry_halfDescent_of_candidateTaylor t H radius hH hInfinity
      hKick hstable hsegment (hTaylor t ht)
  have haccepted := run.trainableEuclideanDistance_postEntry_le_of_local_halfDescent
    N E acceptedRadius hacceptedRadius hInfinity hKick hentry hpathBudget
      hlocalDescent
  refine ⟨haccepted, ?_, ?_⟩
  · intro t ht
    exact hstepLocal t ht (haccepted t ht.le)
  · intro t ht
    exact hlocalDescent t ht (haccepted t ht.le)

/-- The actual fixed-filter capture theorem with stopped-path acceptance and
half descent derived from local, rather than global-prefix, assumptions. -/
theorem ScheduledMMNNRun.postEntry_captureBy_paperHorizon_of_localFixedFilterBudgets
    {n r : ℕ} (run : ScheduledMMNNRun n r) (hn : n ≠ 0)
    (hgradient : ∀ parameters,
      run.parameterGradient parameters =
        populationGradient run.fixed parameters run.target.eval)
    {mu eps : ℝ} (hmu : 0 < mu) (heps : 0 < eps)
    (hInfinity : 0 < run.etaInfinity)
    (hKick : run.etaInfinity < run.etaKick)
    (hrate : run.etaInfinity * ((n : ℝ) * mu) / 2 ≤ 1)
    (hstepNorm : ∀ m,
      learningRate run.etaKick run.etaInfinity (m + 1) *
        ‖simultaneousGDTangentOperator run.fixed run.postEntryTrajectory m‖ ≤ 2)
    (N : ℕ)
    (hN : N = paperHorizon (run.postEntryLossTrace 0) eps
      (run.etaInfinity * ((n : ℝ) * mu) / 2))
    (E radius acceptedRadius stepRadius centerOutputCap rowEnergy delta H : ℝ)
    (hdelta : 0 ≤ delta) (hradius : 0 ≤ radius)
    (hacceptedRadius : 0 ≤ acceptedRadius)
    (hcenterCap : 0 ≤ centerOutputCap)
    (houtput : ∀ k,
      |(run.postEntryTrajectory 0).outputAmplitude k| ≤ centerOutputCap)
    (hrow : ∀ k, (∑ i, run.fixed.outerWeight k i ^ 2) ≤ rowEnergy)
    (hstepRadius : 0 ≤ stepRadius)
    (hmargin : acceptedRadius + stepRadius ≤ radius)
    (hH : 0 ≤ H) (hstable : 2 * run.etaInfinity * H ≤ 1)
    (hpathBudget : 4 * E * run.etaInfinity * N ≤ acceptedRadius ^ 2)
    (hstepLocal : ∀ t < N,
      trainableEuclideanDistance (run.postEntryTrajectory 0)
        (run.postEntryTrajectory t) ≤ acceptedRadius →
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
              trainableNormSq (run.parameterGradient (run.postEntryTrajectory t)))
    (hmove : ∀ m ≤ N,
      ‖normalizedL2TangentOperator run.fixed (run.postEntryTrajectory m) -
        normalizedL2TangentOperator run.fixed (run.postEntryTrajectory 0)‖ ≤ delta)
    (hentry : run.postEntryLossTrace 0 ≤ E)
    (hentryFilter : ‖positiveRidgeLowFilter
        (populationL2TangentOperator run.fixed (run.postEntryTrajectory 0))
        (populationL2TangentOperator_quadratic_nonneg run.fixed
          (run.postEntryTrajectory 0))
        (mul_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)) hmu)
        (residualL2 run.fixed (run.postEntryTrajectory 0)
          run.target.continuous_eval)‖ ≤ Real.sqrt eps / 32)
    (hdriftBudget :
      4 * ((n : ℝ) * delta) * (N : ℝ) * run.etaInfinity * Real.sqrt (2 * E) ≤
        Real.sqrt eps / 32)
    (hTaylorBudget :
      2 * scheduledFixedFilterHessianCap n (centerOutputCap + radius) rowEnergy *
        run.etaInfinity * E ≤ Real.sqrt eps / 32)
    (hdeltaSmall : delta ≤ mu / 8) :
    HitsBy run.postEntryLossTrace eps
      (paperHorizon (run.postEntryLossTrace 0) eps
        (run.etaInfinity * ((n : ℝ) * mu) / 2)) := by
  obtain ⟨haccepted, hstep, hdescent⟩ :=
    run.postEntry_fixedFilter_stoppedPathClosure N E acceptedRadius stepRadius
      radius H hacceptedRadius hstepRadius hmargin hH hInfinity hKick
      hstable hentry hpathBudget hstepLocal hTaylor
  have hcomplete : ∀ m < N,
      trainableEuclideanDistance (run.postEntryTrajectory m)
        (simultaneousStep (run.postEntryTrajectory m)
          (populationGradient run.fixed (run.postEntryTrajectory m) run.target.eval)
          (learningRate run.etaKick run.etaInfinity (m + 1))) ≤ stepRadius := by
    intro m hm
    simpa only [run.postEntry_step_eq m, hgradient] using hstep m hm
  exact run.postEntry_captureBy_paperHorizon_of_fixedFilterBudgets
    hn hgradient hmu heps hInfinity hKick hrate hstepNorm N hN
      E radius acceptedRadius stepRadius centerOutputCap rowEnergy delta
      hdelta hradius hcenterCap houtput hrow hstepRadius
      (fun m hm ↦ haccepted m hm.le) hcomplete hmargin hmove hentry
      hdescent hentryFilter hdriftBudget hTaylorBudget hdeltaSmall

#print axioms ScheduledMMNNRun.postEntry_captureBy_paperHorizon_of_localFixedFilterBudgets

end

end MMNNTrain
