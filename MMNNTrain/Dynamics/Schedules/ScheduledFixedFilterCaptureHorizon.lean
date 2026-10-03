import MMNNTrain.Dynamics.Schedules.ScheduledFixedFilterCaptureOrPLPrefix
import MMNNTrain.Dynamics.StoppedPath.StoppedTrajectoryPrefix

/-!
# Finite-horizon hitting from the actual fixed-filter alternative

The filter argument provides capture-or-PL at each iterate, rather than an
unconditional PL inequality.  If no iterate captures, the PL branch holds
through the prefix and half descent gives the paper-horizon contraction.
-/

namespace MMNNTrain

open MeasureTheory

noncomputable section

/-- A finite capture-or-PL alternative and half descent force capture by
the paper horizon.  This purely deterministic handoff uses no stopped-ball
assumption beyond the hypotheses that produced those two estimates. -/
theorem ScheduledMMNNRun.postEntry_captureBy_paperHorizon_of_captureOrPL
    {n r : ℕ} (run : ScheduledMMNNRun n r) (hn : n ≠ 0) {mu eps : ℝ}
    (hmu : 0 < mu) (heps : 0 < eps)
    (hInfinity : 0 < run.etaInfinity)
    (hKick : run.etaInfinity < run.etaKick)
    (hrate : run.etaInfinity * ((n : ℝ) * mu) / 2 ≤ 1)
    (N : ℕ)
    (hN : N = paperHorizon (run.postEntryLossTrace 0) eps
      (run.etaInfinity * ((n : ℝ) * mu) / 2))
    (hdescent : ∀ t < N,
      run.postEntryLossTrace (t + 1) ≤ run.postEntryLossTrace t -
        learningRate run.etaKick run.etaInfinity (t + 1) / 2 *
          trainableNormSq (run.parameterGradient (run.postEntryTrajectory t)))
    (hchoice : ∀ t ≤ N, run.postEntryLossTrace t ≤ eps ∨
      (n : ℝ) * mu * run.postEntryLossTrace t ≤
        trainableNormSq (run.parameterGradient (run.postEntryTrajectory t))) :
    HitsBy run.postEntryLossTrace eps
      (paperHorizon (run.postEntryLossTrace 0) eps
        (run.etaInfinity * ((n : ℝ) * mu) / 2)) := by
  by_cases hhit : ∃ t ≤ N, run.postEntryLossTrace t ≤ eps
  · rcases hhit with ⟨t, ht, hcap⟩
    exact ⟨t, hN ▸ ht, hcap⟩
  · have hpl : ∀ t < N,
        (n : ℝ) * mu * run.postEntryLossTrace t ≤
          trainableNormSq (run.parameterGradient (run.postEntryTrajectory t)) := by
      intro t ht
      rcases hchoice t ht.le with hcap | hpl
      · exact False.elim (hhit ⟨t, ht.le, hcap⟩)
      · exact hpl
    have hprefix : PrefixOneStepDescent run.postEntryLossTrace
        (run.etaInfinity * ((n : ℝ) * mu) / 2) N := by
      refine ⟨run.postEntryLossTrace_nonneg 0,
        div_nonneg (mul_nonneg hInfinity.le
          (mul_nonneg (Nat.cast_nonneg n) hmu.le)) (by norm_num),
        hrate, ?_⟩
      intro t ht
      have hsched : run.etaInfinity ≤
          learningRate run.etaKick run.etaInfinity (t + 1) :=
        (learningRate_postEntry_bounds
          (Nat.succ_le_succ (Nat.zero_le t)) hInfinity hKick).1.le
      have hgradient : 0 ≤ trainableNormSq
          (run.parameterGradient (run.postEntryTrajectory t)) :=
        trainableNormSq_nonneg _
      have hscaledPL : (run.etaInfinity / 2) *
          ((n : ℝ) * mu * run.postEntryLossTrace t) ≤
          (run.etaInfinity / 2) *
            trainableNormSq (run.parameterGradient (run.postEntryTrajectory t)) :=
        mul_le_mul_of_nonneg_left (hpl t ht) (by positivity)
      have hscaledRate : (run.etaInfinity / 2) *
          trainableNormSq (run.parameterGradient (run.postEntryTrajectory t)) ≤
          learningRate run.etaKick run.etaInfinity (t + 1) / 2 *
            trainableNormSq (run.parameterGradient (run.postEntryTrajectory t)) := by
        apply mul_le_mul_of_nonneg_right _ hgradient
        linarith
      calc
        run.postEntryLossTrace (t + 1) ≤ run.postEntryLossTrace t -
            learningRate run.etaKick run.etaInfinity (t + 1) / 2 *
              trainableNormSq (run.parameterGradient (run.postEntryTrajectory t)) :=
          hdescent t ht
        _ ≤ run.postEntryLossTrace t -
            run.etaInfinity * ((n : ℝ) * mu) / 2 * run.postEntryLossTrace t := by
          have hcharge : run.etaInfinity * ((n : ℝ) * mu) / 2 *
              run.postEntryLossTrace t ≤
              learningRate run.etaKick run.etaInfinity (t + 1) / 2 *
                trainableNormSq (run.parameterGradient (run.postEntryTrajectory t)) := by
            calc
              _ = (run.etaInfinity / 2) *
                  ((n : ℝ) * mu * run.postEntryLossTrace t) := by ring
              _ ≤ _ := hscaledPL
              _ ≤ _ := hscaledRate
          exact sub_le_sub_left hcharge _
        _ = (1 - run.etaInfinity * ((n : ℝ) * mu) / 2) *
            run.postEntryLossTrace t := by ring
    have hentryAbove : eps < run.postEntryLossTrace 0 := by
      exact lt_of_not_ge (fun hcap ↦ hhit ⟨0, Nat.zero_le N, hcap⟩)
    have hratePos : 0 < run.etaInfinity * ((n : ℝ) * mu) / 2 := by
      exact div_pos (mul_pos hInfinity
        (mul_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)) hmu)) (by norm_num)
    have hcaptured := hprefix.captureBy_paperHorizon heps hentryAbove hratePos hN
    exact False.elim (hhit hcaptured)

/-- The concrete fixed-filter entry, drift, and Taylor budgets, together with
tracked stopped-ball geometry and half descent, imply actual finite-horizon
capture for the scheduled simultaneous-GD run. -/
theorem ScheduledMMNNRun.postEntry_captureBy_paperHorizon_of_fixedFilterBudgets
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
    (E radius acceptedRadius stepRadius centerOutputCap rowEnergy delta : ℝ)
    (hdelta : 0 ≤ delta) (hradius : 0 ≤ radius) (hcenterCap : 0 ≤ centerOutputCap)
    (houtput : ∀ k,
      |(run.postEntryTrajectory 0).outputAmplitude k| ≤ centerOutputCap)
    (hrow : ∀ k, (∑ i, run.fixed.outerWeight k i ^ 2) ≤ rowEnergy)
    (hstepRadius : 0 ≤ stepRadius)
    (haccepted : ∀ m < N,
      trainableEuclideanDistance (run.postEntryTrajectory 0)
        (run.postEntryTrajectory m) ≤ acceptedRadius)
    (hcomplete : ∀ m < N,
      trainableEuclideanDistance (run.postEntryTrajectory m)
        (simultaneousStep (run.postEntryTrajectory m)
          (populationGradient run.fixed (run.postEntryTrajectory m) run.target.eval)
          (learningRate run.etaKick run.etaInfinity (m + 1))) ≤ stepRadius)
    (hmargin : acceptedRadius + stepRadius ≤ radius)
    (hmove : ∀ m ≤ N,
      ‖normalizedL2TangentOperator run.fixed (run.postEntryTrajectory m) -
        normalizedL2TangentOperator run.fixed (run.postEntryTrajectory 0)‖ ≤ delta)
    (hentry : run.postEntryLossTrace 0 ≤ E)
    (hdescent : ∀ m < N,
      run.postEntryLossTrace (m + 1) ≤ run.postEntryLossTrace m -
        learningRate run.etaKick run.etaInfinity (m + 1) / 2 *
          trainableNormSq (run.parameterGradient (run.postEntryTrajectory m)))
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
  apply run.postEntry_captureBy_paperHorizon_of_captureOrPL hn hmu heps
    hInfinity hKick hrate N hN hdescent
  exact run.capture_or_populationGradient_pl_of_fixedFilterBudgets
    hn hgradient hmu heps.le hInfinity hKick hstepNorm N E radius
      acceptedRadius stepRadius centerOutputCap rowEnergy delta hdelta
      hradius hcenterCap houtput hrow hstepRadius haccepted hcomplete hmargin
      hmove hentry hdescent hentryFilter hdriftBudget hTaylorBudget hdeltaSmall

#print axioms ScheduledMMNNRun.postEntry_captureBy_paperHorizon_of_fixedFilterBudgets

end

end MMNNTrain
