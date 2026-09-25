import MMNNTrain.PositiveRidgeLowFilter

/-!
# A fixed entry filter along an exact residual recursion

The entry filter is held fixed while the tangent operator moves.  This is the
deterministic core of the low-spectral-residual argument in `MMNN_GD.tex`:
one controls a filtered residual along accepted updates, not an arbitrary
residual at every point of the stopped ball.  The nonlinear Taylor remainder
and the exact residual update are explicit hypotheses here.
-/

namespace MMNNTrain

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The fixed-filter commutator, evaluated on one residual. -/
def fixedEntryFilterCommutator (P K : E →L[ℝ] E) (e : E) : E :=
  P (K e) - K (P e)

/-- A fixed filter applied to an exact nonlinear residual update obeys the
contractive recurrence plus commutator and Taylor forcings. -/
theorem fixedEntryFilter_step_bound
    (P K : E →L[ℝ] E) (e eNext remainder : E) (eta : ℝ)
    (hupdate : eNext = e - eta • K e + remainder)
    (hcontract : ∀ v : E, ‖v - eta • K v‖ ≤ ‖v‖) :
    ‖P eNext‖ ≤ ‖P e‖ + ‖eta • fixedEntryFilterCommutator P K e‖ +
      ‖P remainder‖ := by
  have hidentity : P eNext =
      (P e - eta • K (P e)) - eta • fixedEntryFilterCommutator P K e +
        P remainder := by
    rw [hupdate, map_add, map_sub, map_smul]
    unfold fixedEntryFilterCommutator
    module
  calc
    ‖P eNext‖ = ‖(P e - eta • K (P e)) -
        eta • fixedEntryFilterCommutator P K e + P remainder‖ := by rw [hidentity]
    _ ≤ ‖P e - eta • K (P e)‖ +
        ‖eta • fixedEntryFilterCommutator P K e‖ + ‖P remainder‖ := by
      calc
        _ ≤ ‖(P e - eta • K (P e)) -
            eta • fixedEntryFilterCommutator P K e‖ + ‖P remainder‖ := norm_add_le _ _
        _ ≤ (‖P e - eta • K (P e)‖ +
            ‖eta • fixedEntryFilterCommutator P K e‖) + ‖P remainder‖ := by
          gcongr
          exact norm_sub_le _ _
    _ ≤ ‖P e‖ + ‖eta • fixedEntryFilterCommutator P K e‖ +
        ‖P remainder‖ := by gcongr; exact hcontract (P e)

/-- Iterating the exact filtered step gives the manuscript's entry value
plus the accumulated commutator and Taylor forcing. -/
theorem fixedEntryFilter_residual_bound
    (P : E →L[ℝ] E) (K : ℕ → E →L[ℝ] E)
    (e remainder : ℕ → E) (eta : ℕ → ℝ)
    (hupdate : ∀ m, e (m + 1) = e m - eta m • K m (e m) + remainder m)
    (hcontract : ∀ m (v : E), ‖v - eta m • K m v‖ ≤ ‖v‖)
    (j : ℕ) :
    ‖P (e j)‖ ≤ ‖P (e 0)‖ +
      ∑ m ∈ Finset.range j,
        (‖eta m • fixedEntryFilterCommutator P (K m) (e m)‖ +
          ‖P (remainder m)‖) := by
  induction j with
  | zero => simp
  | succ j ih =>
      have hstep := fixedEntryFilter_step_bound P (K j) (e j) (e (j + 1))
        (remainder j) (eta j) (hupdate j) (hcontract j)
      rw [Finset.sum_range_succ]
      linarith

/-- If the fixed filter commutes with the entry operator, the commutator
cost is at most twice the moving-operator error. -/
theorem norm_fixedEntryFilterCommutator_le_two_opNorm_drift
    (P K₀ K : E →L[ℝ] E) (e : E)
    (hcommute : P.comp K₀ = K₀.comp P) (hP : ‖P‖ ≤ 1) :
    ‖fixedEntryFilterCommutator P K e‖ ≤ 2 * ‖K - K₀‖ * ‖e‖ := by
  have hentry : P (K₀ e) = K₀ (P e) := by
    have h := congrArg (fun T : E →L[ℝ] E ↦ T e) hcommute
    simpa using h
  have hsplit : fixedEntryFilterCommutator P K e =
      P ((K - K₀) e) - (K - K₀) (P e) := by
    unfold fixedEntryFilterCommutator
    simp only [sub_apply, map_sub]
    rw [hentry]
    abel
  rw [hsplit]
  have hleft : ‖P ((K - K₀) e)‖ ≤ ‖K - K₀‖ * ‖e‖ := by
    calc
      ‖P ((K - K₀) e)‖ ≤ ‖P‖ * ‖(K - K₀) e‖ := P.le_opNorm _
      _ ≤ ‖P‖ * (‖K - K₀‖ * ‖e‖) := by
        gcongr
        exact (K - K₀).le_opNorm e
      _ ≤ ‖K - K₀‖ * ‖e‖ := by
        simpa using mul_le_mul_of_nonneg_right hP (mul_nonneg (norm_nonneg _) (norm_nonneg _))
  have hright : ‖(K - K₀) (P e)‖ ≤ ‖K - K₀‖ * ‖e‖ := by
    calc
      ‖(K - K₀) (P e)‖ ≤ ‖K - K₀‖ * ‖P e‖ := (K - K₀).le_opNorm _
      _ ≤ ‖K - K₀‖ * (‖P‖ * ‖e‖) := by
        gcongr
        exact P.le_opNorm e
      _ ≤ ‖K - K₀‖ * ‖e‖ := by
        gcongr
        simpa using mul_le_mul_of_nonneg_right hP (norm_nonneg e)
  calc
    ‖P ((K - K₀) e) - (K - K₀) (P e)‖ ≤
        ‖P ((K - K₀) e)‖ + ‖(K - K₀) (P e)‖ := norm_sub_le _ _
    _ ≤ 2 * ‖K - K₀‖ * ‖e‖ := by nlinarith

end

end MMNNTrain

#print axioms MMNNTrain.fixedEntryFilter_step_bound
#print axioms MMNNTrain.fixedEntryFilter_residual_bound
#print axioms MMNNTrain.norm_fixedEntryFilterCommutator_le_two_opNorm_drift
