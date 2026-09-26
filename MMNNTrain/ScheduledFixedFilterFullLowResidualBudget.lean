import MMNNTrain.ScheduledFixedFilterTrackedCapsDescentPrefix
import MMNNTrain.ActualFixedFilterMovingDriftBudget

/-!
# The manuscript's three-source low-filter residual budget

Entry filtered residual, moving tangent-operator drift, and nonlinear
Taylor forcing are all charged explicitly on a finite scheduled GD prefix.
The two imported bridge modules must be committed with this file for a clean
checkout; the statement does not assume a separate low-residual estimate.
-/

namespace MMNNTrain

open MeasureTheory

noncomputable section

/-- The actual rational-low residual is bounded by its entry value plus
`4 n δ j η∞ sqrt(2E)` from normalized-kernel movement and `2 Hf η∞ E` from Taylor
forcing, with `Hf` the tracked stopped-ball network Hessian cap. -/
theorem ScheduledMMNNRun.positiveRidgeLowFilter_residual_fullPrefixBudget
    {n r : ℕ} (run : ScheduledMMNNRun n r) (hn : n ≠ 0)
    (hgradient : ∀ parameters,
      run.parameterGradient parameters =
        populationGradient run.fixed parameters run.target.eval)
    {mu : ℝ} (hmu : 0 < mu)
    (hInfinity : 0 < run.etaInfinity)
    (hKick : run.etaInfinity < run.etaKick)
    (hstepNorm : ∀ m,
      learningRate run.etaKick run.etaInfinity (m + 1) *
        ‖simultaneousGDTangentOperator run.fixed run.postEntryTrajectory m‖ ≤ 2)
    (j : ℕ) (E radius acceptedRadius stepRadius centerOutputCap rowEnergy delta : ℝ)
    (hdelta : 0 ≤ delta) (hradius : 0 ≤ radius) (hcenterCap : 0 ≤ centerOutputCap)
    (houtput : ∀ k,
      |(run.postEntryTrajectory 0).outputAmplitude k| ≤ centerOutputCap)
    (hrow : ∀ k, (∑ i, run.fixed.outerWeight k i ^ 2) ≤ rowEnergy)
    (hstepRadius : 0 ≤ stepRadius)
    (haccepted : ∀ m < j,
      trainableEuclideanDistance (run.postEntryTrajectory 0)
        (run.postEntryTrajectory m) ≤ acceptedRadius)
    (hcomplete : ∀ m < j,
      trainableEuclideanDistance (run.postEntryTrajectory m)
        (simultaneousStep (run.postEntryTrajectory m)
          (populationGradient run.fixed (run.postEntryTrajectory m) run.target.eval)
          (learningRate run.etaKick run.etaInfinity (m + 1))) ≤ stepRadius)
    (hmargin : acceptedRadius + stepRadius ≤ radius)
    (hmove : ∀ m < j,
      ‖normalizedL2TangentOperator run.fixed (run.postEntryTrajectory m) -
        normalizedL2TangentOperator run.fixed (run.postEntryTrajectory 0)‖ ≤ delta)
    (hentry : run.postEntryLossTrace 0 ≤ E)
    (hdescent : ∀ m < j,
      run.postEntryLossTrace (m + 1) ≤ run.postEntryLossTrace m -
        learningRate run.etaKick run.etaInfinity (m + 1) / 2 *
          trainableNormSq (run.parameterGradient (run.postEntryTrajectory m))) :
    ‖positiveRidgeLowFilter
        (simultaneousGDTangentOperator run.fixed run.postEntryTrajectory 0)
        (populationL2TangentOperator_quadratic_nonneg run.fixed
          (run.postEntryTrajectory 0)) hmu
        (simultaneousGDResidualL2 run.fixed run.target run.postEntryTrajectory j)‖ ≤
      ‖positiveRidgeLowFilter
        (simultaneousGDTangentOperator run.fixed run.postEntryTrajectory 0)
        (populationL2TangentOperator_quadratic_nonneg run.fixed
          (run.postEntryTrajectory 0)) hmu
        (simultaneousGDResidualL2 run.fixed run.target run.postEntryTrajectory 0)‖ +
        4 * ((n : ℝ) * delta) * (j : ℝ) * run.etaInfinity * Real.sqrt (2 * E) +
          2 * scheduledFixedFilterHessianCap n (centerOutputCap + radius) rowEnergy *
            run.etaInfinity * E := by
  have hbase := run.positiveRidgeLowFilter_residual_bound_of_trackedCaps_halfDescent
    hn hgradient hmu hInfinity hKick hstepNorm j E radius acceptedRadius stepRadius
    centerOutputCap rowEnergy hradius hcenterCap houtput hrow hstepRadius haccepted
    hcomplete hmargin hentry hdescent
  let eta : ℕ → ℝ := fun m ↦ learningRate run.etaKick run.etaInfinity (m + 1)
  let drift : ℕ → ℝ := fun m ↦
    ‖simultaneousGDTangentOperator run.fixed run.postEntryTrajectory m -
      simultaneousGDTangentOperator run.fixed run.postEntryTrajectory 0‖
  let residual : ℕ → ℝ := fun m ↦
    ‖simultaneousGDResidualL2 run.fixed run.target run.postEntryTrajectory m‖
  have hstep (m : ℕ) (hm : m < j) :
      0 ≤ eta m ∧ eta m ≤ 2 * run.etaInfinity := by
    have hb := learningRate_postEntry_bounds
      (Nat.succ_le_succ (Nat.zero_le m)) hInfinity hKick
    exact ⟨(lt_trans hInfinity hb.1).le, hb.2.le⟩
  have hdrift (m : ℕ) (hm : m < j) :
      0 ≤ drift m ∧ drift m ≤ (n : ℝ) * delta := by
    constructor
    · exact norm_nonneg _
    · calc
        drift m = ‖(n : ℝ) •
            (normalizedL2TangentOperator run.fixed (run.postEntryTrajectory m) -
              normalizedL2TangentOperator run.fixed (run.postEntryTrajectory 0))‖ := by
          simp only [drift, simultaneousGDTangentOperator,
            populationL2TangentOperator, smul_sub]
        _ = (n : ℝ) * ‖normalizedL2TangentOperator run.fixed
            (run.postEntryTrajectory m) -
              normalizedL2TangentOperator run.fixed
                (run.postEntryTrajectory 0)‖ := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg n)]
        _ ≤ (n : ℝ) * delta :=
          mul_le_mul_of_nonneg_left (hmove m hm) (Nat.cast_nonneg n)
  have hresidual (m : ℕ) (hm : m < j) :
      0 ≤ residual m ∧ residual m ≤ Real.sqrt (2 * E) :=
    ⟨norm_nonneg _,
      run.norm_postEntryResidualL2_le_of_halfDescent j E hInfinity hKick
        hentry hdescent m hm.le⟩
  have hsum := sum_movingOperatorForcing_le j eta drift residual ((n : ℝ) * delta)
    run.etaInfinity E (mul_nonneg (Nat.cast_nonneg n) hdelta) hInfinity.le
    hstep hdrift hresidual
  calc
    _ ≤ ‖positiveRidgeLowFilter
          (simultaneousGDTangentOperator run.fixed run.postEntryTrajectory 0)
          (populationL2TangentOperator_quadratic_nonneg run.fixed
            (run.postEntryTrajectory 0)) hmu
          (simultaneousGDResidualL2 run.fixed run.target run.postEntryTrajectory 0)‖ +
        (∑ m ∈ Finset.range j, |eta m| * (2 * drift m * residual m)) +
          2 * scheduledFixedFilterHessianCap n (centerOutputCap + radius) rowEnergy *
            run.etaInfinity * E := by
      simpa only [eta, drift, residual] using hbase
    _ ≤ _ := by
      exact add_le_add (add_le_add (le_refl _) hsum) (le_refl _)

/-- The smooth-cutoff version of the explicit three-source prefix budget.
It is the exact residual estimate consumed by the manuscript's smooth-filter
PL lemma `lem: decay ii`. -/
theorem ScheduledMMNNRun.smoothSpectralLowFilter_residual_fullPrefixBudget
    {n r : ℕ} (run : ScheduledMMNNRun n r) (hn : n ≠ 0)
    (hgradient : ∀ parameters,
      run.parameterGradient parameters =
        populationGradient run.fixed parameters run.target.eval)
    (chi : ℝ → ℝ) (hcut : TeXSmoothSpectralCutoff chi)
    {mu : ℝ} (hmu : 0 < mu)
    (hInfinity : 0 < run.etaInfinity)
    (hKick : run.etaInfinity < run.etaKick)
    (hstepNorm : ∀ m,
      learningRate run.etaKick run.etaInfinity (m + 1) *
        ‖simultaneousGDTangentOperator run.fixed run.postEntryTrajectory m‖ ≤ 2)
    (j : ℕ) (E radius acceptedRadius stepRadius centerOutputCap rowEnergy delta : ℝ)
    (hdelta : 0 ≤ delta) (hradius : 0 ≤ radius) (hcenterCap : 0 ≤ centerOutputCap)
    (houtput : ∀ k,
      |(run.postEntryTrajectory 0).outputAmplitude k| ≤ centerOutputCap)
    (hrow : ∀ k, (∑ i, run.fixed.outerWeight k i ^ 2) ≤ rowEnergy)
    (hstepRadius : 0 ≤ stepRadius)
    (haccepted : ∀ m < j,
      trainableEuclideanDistance (run.postEntryTrajectory 0)
        (run.postEntryTrajectory m) ≤ acceptedRadius)
    (hcomplete : ∀ m < j,
      trainableEuclideanDistance (run.postEntryTrajectory m)
        (simultaneousStep (run.postEntryTrajectory m)
          (populationGradient run.fixed (run.postEntryTrajectory m) run.target.eval)
          (learningRate run.etaKick run.etaInfinity (m + 1))) ≤ stepRadius)
    (hmargin : acceptedRadius + stepRadius ≤ radius)
    (hmove : ∀ m < j,
      ‖normalizedL2TangentOperator run.fixed (run.postEntryTrajectory m) -
        normalizedL2TangentOperator run.fixed (run.postEntryTrajectory 0)‖ ≤ delta)
    (hentry : run.postEntryLossTrace 0 ≤ E)
    (hdescent : ∀ m < j,
      run.postEntryLossTrace (m + 1) ≤ run.postEntryLossTrace m -
        learningRate run.etaKick run.etaInfinity (m + 1) / 2 *
          trainableNormSq (run.parameterGradient (run.postEntryTrajectory m))) :
    ‖normalizedTangentSmoothSpectralLowFilterCLM run.fixed
        (run.postEntryTrajectory 0) chi mu
        (simultaneousGDResidualL2 run.fixed run.target run.postEntryTrajectory j)‖ ≤
      ‖normalizedTangentSmoothSpectralLowFilterCLM run.fixed
        (run.postEntryTrajectory 0) chi mu
        (simultaneousGDResidualL2 run.fixed run.target run.postEntryTrajectory 0)‖ +
        4 * ((n : ℝ) * delta) * (j : ℝ) * run.etaInfinity * Real.sqrt (2 * E) +
          2 * scheduledFixedFilterHessianCap n (centerOutputCap + radius) rowEnergy *
            run.etaInfinity * E := by
  have hbase := run.smoothSpectralLowFilter_residual_bound_of_trackedCaps_halfDescent
    hn hgradient chi hcut hmu hInfinity hKick hstepNorm j E radius acceptedRadius
    stepRadius centerOutputCap rowEnergy hradius hcenterCap houtput hrow hstepRadius
    haccepted hcomplete hmargin hentry hdescent
  let eta : ℕ → ℝ := fun m ↦ learningRate run.etaKick run.etaInfinity (m + 1)
  let drift : ℕ → ℝ := fun m ↦
    ‖simultaneousGDTangentOperator run.fixed run.postEntryTrajectory m -
      simultaneousGDTangentOperator run.fixed run.postEntryTrajectory 0‖
  let residual : ℕ → ℝ := fun m ↦
    ‖simultaneousGDResidualL2 run.fixed run.target run.postEntryTrajectory m‖
  have hstep (m : ℕ) (hm : m < j) :
      0 ≤ eta m ∧ eta m ≤ 2 * run.etaInfinity := by
    have hb := learningRate_postEntry_bounds
      (Nat.succ_le_succ (Nat.zero_le m)) hInfinity hKick
    exact ⟨(lt_trans hInfinity hb.1).le, hb.2.le⟩
  have hdrift (m : ℕ) (hm : m < j) :
      0 ≤ drift m ∧ drift m ≤ (n : ℝ) * delta := by
    constructor
    · exact norm_nonneg _
    · calc
        drift m = ‖(n : ℝ) •
            (normalizedL2TangentOperator run.fixed (run.postEntryTrajectory m) -
              normalizedL2TangentOperator run.fixed (run.postEntryTrajectory 0))‖ := by
          simp only [drift, simultaneousGDTangentOperator,
            populationL2TangentOperator, smul_sub]
        _ = (n : ℝ) * ‖normalizedL2TangentOperator run.fixed
            (run.postEntryTrajectory m) -
              normalizedL2TangentOperator run.fixed
                (run.postEntryTrajectory 0)‖ := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg n)]
        _ ≤ (n : ℝ) * delta :=
          mul_le_mul_of_nonneg_left (hmove m hm) (Nat.cast_nonneg n)
  have hresidual (m : ℕ) (hm : m < j) :
      0 ≤ residual m ∧ residual m ≤ Real.sqrt (2 * E) :=
    ⟨norm_nonneg _,
      run.norm_postEntryResidualL2_le_of_halfDescent j E hInfinity hKick
        hentry hdescent m hm.le⟩
  have hsum := sum_movingOperatorForcing_le j eta drift residual ((n : ℝ) * delta)
    run.etaInfinity E (mul_nonneg (Nat.cast_nonneg n) hdelta) hInfinity.le
    hstep hdrift hresidual
  calc
    _ ≤ ‖normalizedTangentSmoothSpectralLowFilterCLM run.fixed
          (run.postEntryTrajectory 0) chi mu
          (simultaneousGDResidualL2 run.fixed run.target run.postEntryTrajectory 0)‖ +
        (∑ m ∈ Finset.range j, |eta m| * (2 * drift m * residual m)) +
          2 * scheduledFixedFilterHessianCap n (centerOutputCap + radius) rowEnergy *
            run.etaInfinity * E := by
      simpa only [eta, drift, residual] using hbase
    _ ≤ _ := by
      exact add_le_add (add_le_add (le_refl _) hsum) (le_refl _)

end

end MMNNTrain

#print axioms MMNNTrain.ScheduledMMNNRun.positiveRidgeLowFilter_residual_fullPrefixBudget
#print axioms MMNNTrain.ScheduledMMNNRun.smoothSpectralLowFilter_residual_fullPrefixBudget
