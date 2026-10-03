import MMNNTrain.Dynamics.Descent.ActualFixedFilterDescentTaylorBudget

/-!
## Mathematical correspondence

Role: Actual-run moving-drift proof support.
Mathematical content: Half-descent bounds the post-entry loss and residual; summing kernel movement
bounds the moving-operator forcing.
Lean entry: `sum_movingOperatorForcing_le`.
Manuscript references (secondary): `lem: Plow e_m`, `lem: decay ii`.
A supporting module is not by itself a proof of the full referenced paper statement.
-/

/-!
# The moving-kernel charge in a scheduled finite prefix

Half descent controls every residual norm by the entry energy.  The
fixed-filter commutator sum then has exactly the manuscript's finite-horizon
charge `4 δ N η∞ sqrt(2E)` when the unnormalized tangent drift is at most
`δ` on the prefix.
-/

namespace MMNNTrain

open MeasureTheory

noncomputable section

/-- Half descent makes the post-entry losses nonincreasing on its prefix. -/
theorem ScheduledMMNNRun.postEntryLossTrace_le_entry_of_halfDescent
    {n r : ℕ} (run : ScheduledMMNNRun n r) (j : ℕ)
    (hInfinity : 0 < run.etaInfinity) (hKick : run.etaInfinity < run.etaKick)
    (hdescent : ∀ m < j,
      run.postEntryLossTrace (m + 1) ≤ run.postEntryLossTrace m -
        learningRate run.etaKick run.etaInfinity (m + 1) / 2 *
          trainableNormSq (run.parameterGradient (run.postEntryTrajectory m))) :
    ∀ m ≤ j, run.postEntryLossTrace m ≤ run.postEntryLossTrace 0 := by
  intro m hm
  induction m with
  | zero => exact le_rfl
  | succ m ih =>
      have hrate : 0 ≤ learningRate run.etaKick run.etaInfinity (m + 1) := by
        have hb := learningRate_postEntry_bounds
          (Nat.succ_le_succ (Nat.zero_le m)) hInfinity hKick
        exact (lt_trans hInfinity hb.1).le
      have hdrop := hdescent m (Nat.lt_of_succ_le hm)
      have hsq := trainableNormSq_nonneg
        (run.parameterGradient (run.postEntryTrajectory m))
      have hmono : run.postEntryLossTrace (m + 1) ≤ run.postEntryLossTrace m := by
        nlinarith [mul_nonneg (div_nonneg hrate (by norm_num : (0 : ℝ) ≤ 2)) hsq]
      exact hmono.trans (ih (Nat.le_of_succ_le hm))

/-- The literal source-`L²` residual stays below the square root of twice
the entry loss bound on a half-descent prefix. -/
theorem ScheduledMMNNRun.norm_postEntryResidualL2_le_of_halfDescent
    {n r : ℕ} (run : ScheduledMMNNRun n r) (j : ℕ) (E : ℝ)
    (hInfinity : 0 < run.etaInfinity) (hKick : run.etaInfinity < run.etaKick)
    (hentry : run.postEntryLossTrace 0 ≤ E)
    (hdescent : ∀ m < j,
      run.postEntryLossTrace (m + 1) ≤ run.postEntryLossTrace m -
        learningRate run.etaKick run.etaInfinity (m + 1) / 2 *
          trainableNormSq (run.parameterGradient (run.postEntryTrajectory m)))
    (m : ℕ) (hm : m ≤ j) :
    ‖simultaneousGDResidualL2 run.fixed run.target run.postEntryTrajectory m‖ ≤
      Real.sqrt (2 * E) := by
  let e := simultaneousGDResidualL2 run.fixed run.target run.postEntryTrajectory m
  have hLoss : run.postEntryLossTrace m ≤ E :=
    (run.postEntryLossTrace_le_entry_of_halfDescent j hInfinity hKick hdescent m hm).trans
      hentry
  have hnorm : ‖e‖ ^ 2 = 2 * run.postEntryLossTrace m := by
    rw [← real_inner_self_eq_norm_sq]
    simpa only [e, simultaneousGDResidualL2, ScheduledMMNNRun.postEntryLossTrace,
      ScheduledMMNNRun.lossTrace, populationLossTrace,
      ScheduledMMNNRun.postEntryTrajectory] using
      (residualL2_inner_self_eq_two_populationLoss run.fixed
        (run.postEntryTrajectory m) run.target.continuous_eval)
  have hsq : ‖e‖ ^ 2 ≤ 2 * E := by rw [hnorm]; linarith
  have hsqrt := Real.sqrt_le_sqrt hsq
  simpa only [Real.sqrt_sq_eq_abs, abs_of_nonneg (norm_nonneg e)] using hsqrt

/-- The scalar moving-operator forcing has the TeX finite-prefix charge. -/
theorem sum_movingOperatorForcing_le
    (j : ℕ) (eta drift residual : ℕ → ℝ) (delta etaInfinity E : ℝ)
    (hdelta : 0 ≤ delta) (hInfinity : 0 ≤ etaInfinity)
    (hstep : ∀ m < j, 0 ≤ eta m ∧ eta m ≤ 2 * etaInfinity)
    (hdrift : ∀ m < j, 0 ≤ drift m ∧ drift m ≤ delta)
    (hresidual : ∀ m < j, 0 ≤ residual m ∧ residual m ≤ Real.sqrt (2 * E)) :
    (∑ m ∈ Finset.range j, |eta m| * (2 * drift m * residual m)) ≤
      4 * delta * (j : ℝ) * etaInfinity * Real.sqrt (2 * E) := by
  have hroot : 0 ≤ Real.sqrt (2 * E) := Real.sqrt_nonneg _
  calc
    _ ≤ ∑ _m ∈ Finset.range j,
        4 * delta * etaInfinity * Real.sqrt (2 * E) := by
      apply Finset.sum_le_sum
      intro m hm
      have hs := hstep m (Finset.mem_range.mp hm)
      have hd := hdrift m (Finset.mem_range.mp hm)
      have hr := hresidual m (Finset.mem_range.mp hm)
      rw [abs_of_nonneg hs.1]
      calc
        eta m * (2 * drift m * residual m) ≤
            (2 * etaInfinity) * (2 * delta * Real.sqrt (2 * E)) := by
          gcongr
          · exact mul_nonneg (mul_nonneg (by norm_num) hd.1) hr.1
          · exact hs.2
          · exact hr.1
          · exact hd.2
          · exact hr.2
        _ = 4 * delta * etaInfinity * Real.sqrt (2 * E) := by ring
    _ = 4 * delta * (j : ℝ) * etaInfinity * Real.sqrt (2 * E) := by
      simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      ring

#print axioms ScheduledMMNNRun.postEntryLossTrace_le_entry_of_halfDescent
#print axioms ScheduledMMNNRun.norm_postEntryResidualL2_le_of_halfDescent
#print axioms sum_movingOperatorForcing_le

end

end MMNNTrain
