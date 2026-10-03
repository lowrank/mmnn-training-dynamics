import MMNNTrain.Dynamics.Schedules.ScheduledFixedFilterFullLowResidualBudget
import MMNNTrain.Model.Operators.PositiveRidgeActualMovingPL

/-!
# Actual capture-or-PL on a scheduled finite prefix

This result module keeps the rational comparison and the manuscript's smooth
spectral cutoff variants of the same finite-prefix implication together. Both
freeze the filter at the entry tangent operator; their distinct entry margins
and the shared drift/Taylor budget are stated in the corresponding theorems.
-/

namespace MMNNTrain

open MeasureTheory

noncomputable section

/-- At every point of a finite scheduled GD prefix, either the loss has
reached `eps`, or the actual four-block population gradient obeys PL.
The hypotheses expose precisely the entry, drift, and quadratic-Taylor
budgets needed by the fixed-filter argument. -/
theorem ScheduledMMNNRun.capture_or_populationGradient_pl_of_fixedFilterBudgets
    {n r : ℕ} (run : ScheduledMMNNRun n r) (hn : n ≠ 0)
    (hgradient : ∀ parameters,
      run.parameterGradient parameters =
        populationGradient run.fixed parameters run.target.eval)
    {mu eps : ℝ} (hmu : 0 < mu) (heps : 0 ≤ eps)
    (hInfinity : 0 < run.etaInfinity)
    (hKick : run.etaInfinity < run.etaKick)
    (hstepNorm : ∀ m,
      learningRate run.etaKick run.etaInfinity (m + 1) *
        ‖simultaneousGDTangentOperator run.fixed run.postEntryTrajectory m‖ ≤ 2)
    (N : ℕ) (E radius acceptedRadius stepRadius centerOutputCap rowEnergy delta : ℝ)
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
    ∀ m ≤ N, run.postEntryLossTrace m ≤ eps ∨
      (n : ℝ) * mu * run.postEntryLossTrace m ≤
        trainableNormSq (run.parameterGradient (run.postEntryTrajectory m)) := by
  intro m hm
  have hnpos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
  have hmu' : 0 < (n : ℝ) * mu := mul_pos hnpos hmu
  have hprefix := run.positiveRidgeLowFilter_residual_fullPrefixBudget
    hn hgradient hmu' hInfinity hKick hstepNorm m E radius acceptedRadius
      stepRadius centerOutputCap rowEnergy delta hdelta hradius hcenterCap
      houtput hrow hstepRadius
      (fun t ht ↦ haccepted t (lt_of_lt_of_le ht hm))
      (fun t ht ↦ hcomplete t (lt_of_lt_of_le ht hm)) hmargin
      (fun t ht ↦ hmove t (Nat.le_trans ht.le hm)) hentry
      (fun t ht ↦ hdescent t (lt_of_lt_of_le ht hm))
  have hdriftPrefix :
      4 * ((n : ℝ) * delta) * (m : ℝ) * run.etaInfinity * Real.sqrt (2 * E) ≤
        Real.sqrt eps / 32 := by
    have hcoeff :
        0 ≤ 4 * ((n : ℝ) * delta) * run.etaInfinity * Real.sqrt (2 * E) := by
      positivity
    have hmreal : (m : ℝ) ≤ N := by exact_mod_cast hm
    calc
      4 * ((n : ℝ) * delta) * (m : ℝ) * run.etaInfinity * Real.sqrt (2 * E) =
          (4 * ((n : ℝ) * delta) * run.etaInfinity * Real.sqrt (2 * E)) * m := by ring
      _ ≤ (4 * ((n : ℝ) * delta) * run.etaInfinity * Real.sqrt (2 * E)) * N :=
        mul_le_mul_of_nonneg_left hmreal hcoeff
      _ = 4 * ((n : ℝ) * delta) * (N : ℝ) * run.etaInfinity * Real.sqrt (2 * E) := by ring
      _ ≤ Real.sqrt eps / 32 := hdriftBudget
  have hlow : ‖positiveRidgeLowFilter
        (populationL2TangentOperator run.fixed (run.postEntryTrajectory 0))
        (populationL2TangentOperator_quadratic_nonneg run.fixed
          (run.postEntryTrajectory 0))
        (mul_pos hnpos hmu)
        (residualL2 run.fixed (run.postEntryTrajectory m)
          run.target.continuous_eval)‖ ≤ Real.sqrt eps / 8 := by
    have hprefix' : ‖positiveRidgeLowFilter
        (populationL2TangentOperator run.fixed (run.postEntryTrajectory 0))
        (populationL2TangentOperator_quadratic_nonneg run.fixed
          (run.postEntryTrajectory 0))
        (mul_pos hnpos hmu)
        (residualL2 run.fixed (run.postEntryTrajectory m)
          run.target.continuous_eval)‖ ≤
      ‖positiveRidgeLowFilter
        (populationL2TangentOperator run.fixed (run.postEntryTrajectory 0))
        (populationL2TangentOperator_quadratic_nonneg run.fixed
          (run.postEntryTrajectory 0))
        (mul_pos hnpos hmu)
        (residualL2 run.fixed (run.postEntryTrajectory 0)
          run.target.continuous_eval)‖ +
      4 * ((n : ℝ) * delta) * (m : ℝ) * run.etaInfinity * Real.sqrt (2 * E) +
      2 * scheduledFixedFilterHessianCap n (centerOutputCap + radius) rowEnergy *
        run.etaInfinity * E := by
      simpa only [simultaneousGDTangentOperator, simultaneousGDResidualL2] using hprefix
    calc
      _ ≤ _ := hprefix'
      _ ≤ Real.sqrt eps / 32 + Real.sqrt eps / 32 + Real.sqrt eps / 32 := by
        gcongr
      _ ≤ Real.sqrt eps / 8 := by
        have hsqrt := Real.sqrt_nonneg eps
        linarith
  have hmovePL : ‖populationL2TangentOperator run.fixed (run.postEntryTrajectory m) -
      populationL2TangentOperator run.fixed (run.postEntryTrajectory 0)‖ ≤
        (n : ℝ) * mu / 8 := by
    calc
      _ = (n : ℝ) * ‖normalizedL2TangentOperator run.fixed
            (run.postEntryTrajectory m) - normalizedL2TangentOperator run.fixed
              (run.postEntryTrajectory 0)‖ := by
        rw [populationL2TangentOperator, populationL2TangentOperator, ← smul_sub,
          norm_smul, Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg n)]
      _ ≤ (n : ℝ) * delta :=
        mul_le_mul_of_nonneg_left (hmove m hm) (Nat.cast_nonneg n)
      _ ≤ (n : ℝ) * mu / 8 := by
        have hh := mul_le_mul_of_nonneg_left hdeltaSmall (Nat.cast_nonneg n)
        nlinarith
  by_cases hcap : run.postEntryLossTrace m ≤ eps
  · exact Or.inl hcap
  · right
    have habove : eps < populationLoss run.fixed (run.postEntryTrajectory m)
        run.target.eval := by
      have hh : eps < run.postEntryLossTrace m := lt_of_not_ge hcap
      change eps < populationLoss run.fixed (run.postEntryTrajectory m)
        run.target.eval at hh
      exact hh
    have hpl := populationGradient_pl_above_threshold_of_positiveRidgeLowFilter
      run.fixed run.target (run.postEntryTrajectory 0) (run.postEntryTrajectory m)
        hn hmu heps habove hmovePL hlow
    change (n : ℝ) * mu * populationLoss run.fixed (run.postEntryTrajectory m)
      run.target.eval ≤
        trainableNormSq (run.parameterGradient (run.postEntryTrajectory m))
    simpa only [hgradient] using hpl

/-- A smooth-filter residual estimate and normalized kernel drift give the
capture-or-PL alternative pointwise across a finite prefix. -/
theorem ScheduledMMNNRun.capture_or_populationGradient_pl_of_smoothLowFilterPrefix
    {n r : ℕ} (run : ScheduledMMNNRun n r) (hn : n ≠ 0)
    (hgradient : ∀ parameters,
      run.parameterGradient parameters =
        populationGradient run.fixed parameters run.target.eval)
    {mu eps : ℝ} (hmu : 0 < mu) (heps : 0 ≤ eps)
    (chi : ℝ → ℝ) (hcut : TeXSmoothSpectralCutoff chi) (N : ℕ)
    (hmove : ∀ m ≤ N,
      ‖normalizedL2TangentOperator run.fixed (run.postEntryTrajectory m) -
        normalizedL2TangentOperator run.fixed (run.postEntryTrajectory 0)‖ ≤ mu / 8)
    (hlow : ∀ m ≤ N,
      ‖normalizedTangentSmoothSpectralLowFilter run.fixed
        (run.postEntryTrajectory 0) chi mu
        (residualL2 run.fixed (run.postEntryTrajectory m)
          run.target.continuous_eval)‖ ≤ Real.sqrt eps / 8) :
    ∀ m ≤ N, run.postEntryLossTrace m ≤ eps ∨
      (n : ℝ) * mu * run.postEntryLossTrace m ≤
        trainableNormSq (run.parameterGradient (run.postEntryTrajectory m)) := by
  intro m hm
  by_cases hcap : run.postEntryLossTrace m ≤ eps
  · exact Or.inl hcap
  · right
    have habove : eps < populationLoss run.fixed (run.postEntryTrajectory m)
        run.target.eval := by
      have hh : eps < run.postEntryLossTrace m := lt_of_not_ge hcap
      change eps < populationLoss run.fixed (run.postEntryTrajectory m)
        run.target.eval at hh
      exact hh
    have hpl := populationGradient_pl_above_threshold_of_smoothSpectralLowFilter
      run.fixed run.target (run.postEntryTrajectory 0) (run.postEntryTrajectory m)
        hn hmu heps habove chi hcut (hmove m hm) (hlow m hm)
    change (n : ℝ) * mu * populationLoss run.fixed (run.postEntryTrajectory m)
      run.target.eval ≤
        trainableNormSq (run.parameterGradient (run.postEntryTrajectory m))
    simpa only [hgradient] using hpl

/-- The manuscript's compactly supported smooth spectral cutoff gives the
same capture-or-PL conclusion.  Its initial low-filter charge is `1/16`
(from strict-reference reconstruction); drift and Taylor each cost `1/32`,
so the three-source prefix recurrence reaches exactly the `1/8` threshold of
the smooth moving-kernel PL lemma. -/
theorem ScheduledMMNNRun.capture_or_populationGradient_pl_of_smoothFilterBudgets
    {n r : ℕ} (run : ScheduledMMNNRun n r) (hn : n ≠ 0)
    (hgradient : ∀ parameters,
      run.parameterGradient parameters =
        populationGradient run.fixed parameters run.target.eval)
    {mu eps : ℝ} (hmu : 0 < mu) (heps : 0 ≤ eps)
    (hInfinity : 0 < run.etaInfinity)
    (hKick : run.etaInfinity < run.etaKick)
    (hstepNorm : ∀ m,
      learningRate run.etaKick run.etaInfinity (m + 1) *
        ‖simultaneousGDTangentOperator run.fixed run.postEntryTrajectory m‖ ≤ 2)
    (chi : ℝ → ℝ) (hcut : TeXSmoothSpectralCutoff chi)
    (N : ℕ) (E radius acceptedRadius stepRadius centerOutputCap rowEnergy delta : ℝ)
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
    (hentryFilter : ‖normalizedTangentSmoothSpectralLowFilter run.fixed
        (run.postEntryTrajectory 0) chi mu
        (simultaneousGDResidualL2 run.fixed run.target run.postEntryTrajectory 0)‖ ≤
      Real.sqrt eps / 16)
    (hdriftBudget :
      4 * ((n : ℝ) * delta) * (N : ℝ) * run.etaInfinity * Real.sqrt (2 * E) ≤
        Real.sqrt eps / 32)
    (hTaylorBudget :
      2 * scheduledFixedFilterHessianCap n (centerOutputCap + radius) rowEnergy *
        run.etaInfinity * E ≤ Real.sqrt eps / 32)
    (hdeltaSmall : delta ≤ mu / 8) :
    ∀ m ≤ N, run.postEntryLossTrace m ≤ eps ∨
      (n : ℝ) * mu * run.postEntryLossTrace m ≤
        trainableNormSq (run.parameterGradient (run.postEntryTrajectory m)) := by
  have hlow : ∀ m ≤ N, ‖normalizedTangentSmoothSpectralLowFilter run.fixed
      (run.postEntryTrajectory 0) chi mu
      (simultaneousGDResidualL2 run.fixed run.target run.postEntryTrajectory m)‖ ≤
        Real.sqrt eps / 8 := by
    intro m hm
    have hprefix := run.smoothSpectralLowFilter_residual_fullPrefixBudget
      hn hgradient chi hcut hmu hInfinity hKick m
      (fun t _ ↦ hstepNorm t) E radius acceptedRadius
        stepRadius centerOutputCap rowEnergy delta hdelta hradius hcenterCap
        houtput hrow hstepRadius
        (fun t ht ↦ haccepted t (lt_of_lt_of_le ht hm))
        (fun t ht ↦ hcomplete t (lt_of_lt_of_le ht hm)) hmargin
        (fun t ht ↦ hmove t (Nat.le_trans ht.le hm)) hentry
        (fun t ht ↦ hdescent t (lt_of_lt_of_le ht hm))
    have hdriftPrefix :
        4 * ((n : ℝ) * delta) * (m : ℝ) * run.etaInfinity * Real.sqrt (2 * E) ≤
          Real.sqrt eps / 32 := by
      have hcoeff :
          0 ≤ 4 * ((n : ℝ) * delta) * run.etaInfinity * Real.sqrt (2 * E) := by
        positivity
      have hmreal : (m : ℝ) ≤ N := by exact_mod_cast hm
      calc
        4 * ((n : ℝ) * delta) * (m : ℝ) * run.etaInfinity * Real.sqrt (2 * E) =
            (4 * ((n : ℝ) * delta) * run.etaInfinity * Real.sqrt (2 * E)) * m := by ring
        _ ≤ (4 * ((n : ℝ) * delta) * run.etaInfinity * Real.sqrt (2 * E)) * N :=
          mul_le_mul_of_nonneg_left hmreal hcoeff
        _ = 4 * ((n : ℝ) * delta) * (N : ℝ) * run.etaInfinity * Real.sqrt (2 * E) := by
          norm_cast
          ring
        _ ≤ Real.sqrt eps / 32 := hdriftBudget
    have hprefix' : ‖normalizedTangentSmoothSpectralLowFilter run.fixed
        (run.postEntryTrajectory 0) chi mu
        (simultaneousGDResidualL2 run.fixed run.target run.postEntryTrajectory m)‖ ≤
      ‖normalizedTangentSmoothSpectralLowFilter run.fixed
        (run.postEntryTrajectory 0) chi mu
        (simultaneousGDResidualL2 run.fixed run.target run.postEntryTrajectory 0)‖ +
      4 * ((n : ℝ) * delta) * (m : ℝ) * run.etaInfinity * Real.sqrt (2 * E) +
      2 * scheduledFixedFilterHessianCap n (centerOutputCap + radius) rowEnergy *
        run.etaInfinity * E := by
      simpa only [normalizedTangentSmoothSpectralLowFilterCLM_apply] using hprefix
    calc
      _ ≤ _ := hprefix'
      _ ≤ Real.sqrt eps / 16 + Real.sqrt eps / 32 + Real.sqrt eps / 32 := by
        gcongr
      _ = Real.sqrt eps / 8 := by ring
  have hmovePL : ∀ m ≤ N, ‖normalizedL2TangentOperator run.fixed
      (run.postEntryTrajectory m) - normalizedL2TangentOperator run.fixed
        (run.postEntryTrajectory 0)‖ ≤ mu / 8 := by
    intro m hm
    calc
      _ ≤ delta := hmove m hm
      _ ≤ mu / 8 := hdeltaSmall
  exact run.capture_or_populationGradient_pl_of_smoothLowFilterPrefix
    hn hgradient hmu heps chi hcut N hmovePL hlow

#print axioms ScheduledMMNNRun.capture_or_populationGradient_pl_of_fixedFilterBudgets
#print axioms ScheduledMMNNRun.capture_or_populationGradient_pl_of_smoothLowFilterPrefix
#print axioms ScheduledMMNNRun.capture_or_populationGradient_pl_of_smoothFilterBudgets

end

end MMNNTrain
