import MMNNTrain.Dynamics.Descent.ActualFixedFilterQuadraticTaylorPrefix
import MMNNTrain.Dynamics.StoppedPath.StoppedTrajectoryPrefix

/-!
# The fixed-filter Taylor charge from finite-prefix half descent

The already-proved scheduled-run half-descent theorem telescopes the exact
weighted gradient energy.  Combined with the quadratic network-output
remainder, it replaces the Taylor sum by `2 Hf η∞ E`.  This does not charge
the moving-kernel forcing, which remains displayed separately.
-/

namespace MMNNTrain

open MeasureTheory Set

noncomputable section

/-- On an actual scheduled population-gradient run, a finite-prefix
half-descent estimate pays the full quadratic Taylor forcing in the fixed
rational-filter residual recurrence. -/
theorem ScheduledMMNNRun.positiveRidgeLowFilter_residual_bound_of_halfDescent
    {n r : ℕ} (run : ScheduledMMNNRun n r) (hn : n ≠ 0)
    (hgradient : ∀ parameters,
      run.parameterGradient parameters =
        populationGradient run.fixed parameters run.target.eval)
    {mu : ℝ} (hmu : 0 < mu)
    (hInfinity : 0 < run.etaInfinity)
    (hKick : run.etaInfinity < run.etaKick)
    (hstep : ∀ m,
      learningRate run.etaKick run.etaInfinity (m + 1) *
        ‖simultaneousGDTangentOperator run.fixed run.postEntryTrajectory m‖ ≤ 2)
    (j : ℕ) (E Hf : ℝ) (hHf : 0 ≤ Hf)
    (hentry : run.postEntryLossTrace 0 ≤ E)
    (hdescent : ∀ m < j,
      run.postEntryLossTrace (m + 1) ≤ run.postEntryLossTrace m -
        learningRate run.etaKick run.etaInfinity (m + 1) / 2 *
          trainableNormSq (run.parameterGradient (run.postEntryTrajectory m)))
    (hsecond : ∀ m < j, ∀ x t, t ∈ Icc (0 : ℝ) 1 →
      |networkSecondVariationAlong run.fixed (run.postEntryTrajectory m)
        (populationGradient run.fixed (run.postEntryTrajectory m) run.target.eval)
        (-learningRate run.etaKick run.etaInfinity (m + 1) * t) x| ≤
          Hf * trainableNormSq
            (populationGradient run.fixed (run.postEntryTrajectory m) run.target.eval)) :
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
        (∑ m ∈ Finset.range j,
          |learningRate run.etaKick run.etaInfinity (m + 1)| *
            (2 * ‖simultaneousGDTangentOperator run.fixed run.postEntryTrajectory m -
              simultaneousGDTangentOperator run.fixed run.postEntryTrajectory 0‖ *
                ‖simultaneousGDResidualL2 run.fixed run.target
                  run.postEntryTrajectory m‖)) +
          2 * Hf * run.etaInfinity * E := by
  let eta : ℕ → ℝ := fun m ↦ learningRate run.etaKick run.etaInfinity (m + 1)
  let theta := run.postEntryTrajectory
  let gradientSq : ℕ → ℝ := fun m ↦
    trainableNormSq (populationGradient run.fixed (theta m) run.target.eval)
  have hGD : IsExactSimultaneousGD
      (fun parameters ↦ populationGradient run.fixed parameters run.target.eval)
        eta theta := by
    intro m
    simpa only [eta, theta, hgradient] using run.postEntry_exact_update m
  have hstep' : ∀ m, 0 ≤ eta m ∧
      eta m * ‖simultaneousGDTangentOperator run.fixed theta m‖ ≤ 2 := by
    intro m
    constructor
    · have hb := learningRate_postEntry_bounds
        (Nat.succ_le_succ (Nat.zero_le m)) hInfinity hKick
      exact (lt_trans hInfinity hb.1).le
    · exact hstep m
  have hTaylor := simultaneousGD_positiveRidgeLowFilter_residual_bound_of_quadraticTaylorPrefix
    run.fixed run.target theta eta hn hGD hmu hstep' j Hf hHf hsecond
  have hquad :
      (∑ m ∈ Finset.range j, (Hf * gradientSq m) * eta m ^ 2 / 2) ≤
        Hf * run.etaInfinity *
          (∑ m ∈ Finset.range j, eta m * gradientSq m) := by
    apply sum_quadraticTaylorPrefix_le_weightedGradientEnergy j eta gradientSq
      Hf run.etaInfinity hHf
    · intro m hm
      have hb := learningRate_postEntry_bounds
        (Nat.succ_le_succ (Nat.zero_le m)) hInfinity hKick
      exact ⟨(lt_trans hInfinity hb.1).le, hb.2.le⟩
    · intro m hm
      exact trainableNormSq_nonneg _
  have henergy : (∑ m ∈ Finset.range j, eta m * gradientSq m) ≤ 2 * E := by
    have hrun := run.postEntryWeightedGradientEnergy_le_of_halfDescent
      j E hentry hdescent
    simpa only [ScheduledMMNNRun.postEntryWeightedGradientEnergy, eta, theta,
      gradientSq, hgradient] using hrun
  have hTaylorBudget :
      (∑ m ∈ Finset.range j, (Hf * gradientSq m) * eta m ^ 2 / 2) ≤
        2 * Hf * run.etaInfinity * E := by
    calc
      _ ≤ Hf * run.etaInfinity *
            (∑ m ∈ Finset.range j, eta m * gradientSq m) := hquad
      _ ≤ Hf * run.etaInfinity * (2 * E) :=
        mul_le_mul_of_nonneg_left henergy (mul_nonneg hHf hInfinity.le)
      _ = 2 * Hf * run.etaInfinity * E := by ring
  calc
    _ ≤ ‖positiveRidgeLowFilter
          (simultaneousGDTangentOperator run.fixed run.postEntryTrajectory 0)
          (populationL2TangentOperator_quadratic_nonneg run.fixed
            (run.postEntryTrajectory 0)) hmu
          (simultaneousGDResidualL2 run.fixed run.target run.postEntryTrajectory 0)‖ +
        (∑ m ∈ Finset.range j,
          |learningRate run.etaKick run.etaInfinity (m + 1)| *
            (2 * ‖simultaneousGDTangentOperator run.fixed run.postEntryTrajectory m -
              simultaneousGDTangentOperator run.fixed run.postEntryTrajectory 0‖ *
                ‖simultaneousGDResidualL2 run.fixed run.target
                  run.postEntryTrajectory m‖)) +
        (∑ m ∈ Finset.range j,
          (Hf * gradientSq m) * eta m ^ 2 / 2) := by
      simpa only [eta, theta, gradientSq, Finset.sum_add_distrib, add_assoc] using hTaylor
    _ ≤ _ := by
      exact add_le_add (le_refl _) hTaylorBudget

end

end MMNNTrain

#print axioms MMNNTrain.ScheduledMMNNRun.positiveRidgeLowFilter_residual_bound_of_halfDescent
