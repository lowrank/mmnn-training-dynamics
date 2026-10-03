import MMNNTrain.Model.Operators.PositiveRidgeLowFilter
import MMNNTrain.Model.Operators.FiniteSourceRidgeQuadraticSpectral

/-!
## Mathematical correspondence

Role: Fixed-filter residual-recursion scaffold.
Mathematical content: A fixed-filter residual recurrence is controlled by the accumulated commutator
and forcing terms.
Lean entry: `finiteRangeSmoothSpectralMultiplier_residual_bound_of_drift_prefix`.
Manuscript references (secondary): `lem: reduction i`, `lem: Plow e_m`.
A supporting module is not by itself a proof of the full referenced paper statement.
-/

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

/-- The combined commutator and Taylor forcing in the fixed-filter update of
TeX Lemma `lem: Plow e_m`. -/
def fixedEntryFilterForcing (P K : E →L[ℝ] E) (e remainder : E) (eta : ℝ) : E :=
  -eta • fixedEntryFilterCommutator P K e + P remainder

/-- One fixed-filter update is bounded by its previous value and the norm of
the combined forcing term used in the manuscript. -/
theorem fixedEntryFilter_step_bound_combined
    (P K : E →L[ℝ] E) (e eNext remainder : E) (eta : ℝ)
    (hupdate : eNext = e - eta • K e + remainder)
    (hcontract : ∀ v : E, ‖v - eta • K v‖ ≤ ‖v‖) :
    ‖P eNext‖ ≤ ‖P e‖ + ‖fixedEntryFilterForcing P K e remainder eta‖ := by
  have hidentity :
      P eNext = (P e - eta • K (P e)) + fixedEntryFilterForcing P K e remainder eta := by
    rw [hupdate, map_add, map_sub, map_smul]
    unfold fixedEntryFilterForcing fixedEntryFilterCommutator
    module
  calc
    ‖P eNext‖ =
        ‖(P e - eta • K (P e)) + fixedEntryFilterForcing P K e remainder eta‖ := by
      rw [hidentity]
    _ ≤ ‖P e - eta • K (P e)‖ +
        ‖fixedEntryFilterForcing P K e remainder eta‖ := norm_add_le _ _
    _ ≤ ‖P e‖ + ‖fixedEntryFilterForcing P K e remainder eta‖ :=
      add_le_add (hcontract (P e)) (le_refl _)

/-- Prefix form of the fixed-filter recurrence with the single combined
forcing norm appearing in TeX Lemma `lem: Plow e_m`. -/
theorem fixedEntryFilter_residual_bound_prefix_combined
    (P : E →L[ℝ] E) (K : ℕ → E →L[ℝ] E)
    (e remainder : ℕ → E) (eta : ℕ → ℝ) (j : ℕ)
    (hupdate : ∀ m < j,
      e (m + 1) = e m - eta m • K m (e m) + remainder m)
    (hcontract : ∀ m < j, ∀ v : E, ‖v - eta m • K m v‖ ≤ ‖v‖) :
    ‖P (e j)‖ ≤ ‖P (e 0)‖ +
      ∑ m ∈ Finset.range j,
        ‖fixedEntryFilterForcing P (K m) (e m) (remainder m) (eta m)‖ := by
  induction j with
  | zero => simp
  | succ j ih =>
      have hprev : ∀ m < j,
          e (m + 1) = e m - eta m • K m (e m) + remainder m := by
        intro m hm
        exact hupdate m (Nat.lt_trans hm (Nat.lt_succ_self j))
      have hcontractPrev : ∀ m < j, ∀ v : E,
          ‖v - eta m • K m v‖ ≤ ‖v‖ := by
        intro m hm v
        exact hcontract m (Nat.lt_trans hm (Nat.lt_succ_self j)) v
      have hstep := fixedEntryFilter_step_bound_combined P (K j) (e j) (e (j + 1))
        (remainder j) (eta j) (hupdate j (Nat.lt_succ_self j))
        (hcontract j (Nat.lt_succ_self j))
      rw [Finset.sum_range_succ]
      linarith [ih hprev hcontractPrev]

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

/-- The smooth finite-range cutoff version of the fixed-filter recurrence
used by TeX Lemma `lem: Plow e_m`.  The filter's reference operator and the
moving operators in the residual update are intentionally separate. -/
theorem finiteRangeSmoothSpectralMultiplier_residual_bound_prefix_combined
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (S : E →L[ℝ] E) [FiniteDimensional ℝ S.toLinearMap.range]
    (hself : IsSelfAdjoint S) (chi : ℝ → ℝ) (mu : ℝ)
    (K : ℕ → E →L[ℝ] E) (e remainder : ℕ → E) (eta : ℕ → ℝ) (j : ℕ)
    (hupdate : ∀ m < j,
      e (m + 1) = e m - eta m • K m (e m) + remainder m)
    (hcontract : ∀ m < j, ∀ v : E, ‖v - eta m • K m v‖ ≤ ‖v‖) :
    ‖finiteRangeSmoothSpectralMultiplierCLM S hself chi mu (e j)‖ ≤
      ‖finiteRangeSmoothSpectralMultiplierCLM S hself chi mu (e 0)‖ +
        ∑ m ∈ Finset.range j,
          ‖fixedEntryFilterForcing
            (finiteRangeSmoothSpectralMultiplierCLM S hself chi mu)
            (K m) (e m) (remainder m) (eta m)‖ := by
  exact fixedEntryFilter_residual_bound_prefix_combined
    (finiteRangeSmoothSpectralMultiplierCLM S hself chi mu) K e remainder eta j
    hupdate hcontract

/-- Drift-budget form of the smooth finite-range cutoff recurrence.  It is
the reusable stability corollary behind the scheduled actual-trajectory
specialization of TeX `lem: decay ii`. -/
theorem finiteRangeSmoothSpectralMultiplier_residual_bound_of_drift_prefix
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (S : E →L[ℝ] E) [FiniteDimensional ℝ S.toLinearMap.range]
    (hself : IsSelfAdjoint S) (hpositive : ∀ x : E, 0 ≤ inner ℝ (S x) x)
    (chi : ℝ → ℝ) (hchi_zero : chi 0 = 1)
    (hchi_range : ∀ t : ℝ, 0 ≤ t → 0 ≤ chi t ∧ chi t ≤ 1)
    {mu : ℝ} (hmu : 0 < mu) (scale : ℝ)
    (K : ℕ → E →L[ℝ] E) (hentryScale : K 0 = scale • S)
    (e remainder : ℕ → E) (eta : ℕ → ℝ) (j : ℕ)
    (hupdate : ∀ m < j,
      e (m + 1) = e m - eta m • K m (e m) + remainder m)
    (hcontract : ∀ m < j, ∀ v : E, ‖v - eta m • K m v‖ ≤ ‖v‖) :
    ‖finiteRangeSmoothSpectralMultiplierCLM S hself chi mu (e j)‖ ≤
      ‖finiteRangeSmoothSpectralMultiplierCLM S hself chi mu (e 0)‖ +
        ∑ m ∈ Finset.range j,
          (|eta m| * (2 * ‖K m - K 0‖ * ‖e m‖) + ‖remainder m‖) := by
  let P := finiteRangeSmoothSpectralMultiplierCLM S hself chi mu
  have hP : ‖P‖ ≤ 1 :=
    finiteRangeSmoothSpectralMultiplierCLM_opNorm_le_one
      S hself hpositive chi hchi_zero hchi_range hmu
  have hcommuteS : P.comp S = S.comp P :=
    finiteRangeSmoothSpectralMultiplierCLM_commutes S hself chi mu
  have hcommute : P.comp (K 0) = (K 0).comp P := by
    rw [hentryScale, ContinuousLinearMap.comp_smul, ContinuousLinearMap.smul_comp,
      hcommuteS]
  have hbase := finiteRangeSmoothSpectralMultiplier_residual_bound_prefix_combined
    S hself chi mu K e remainder eta j hupdate hcontract
  calc
    ‖P (e j)‖ ≤ ‖P (e 0)‖ +
        ∑ m ∈ Finset.range j,
          ‖fixedEntryFilterForcing P (K m) (e m) (remainder m) (eta m)‖ := hbase
    _ ≤ ‖P (e 0)‖ +
        ∑ m ∈ Finset.range j,
          (|eta m| * (2 * ‖K m - K 0‖ * ‖e m‖) + ‖remainder m‖) := by
      apply add_le_add (le_refl _)
      apply Finset.sum_le_sum
      intro m hm
      have hcomm := norm_fixedEntryFilterCommutator_le_two_opNorm_drift
        P (K 0) (K m) (e m) hcommute hP
      have hrem : ‖P (remainder m)‖ ≤ ‖remainder m‖ := by
        calc
          ‖P (remainder m)‖ ≤ ‖P‖ * ‖remainder m‖ := P.le_opNorm _
          _ ≤ 1 * ‖remainder m‖ :=
            mul_le_mul_of_nonneg_right hP (norm_nonneg _)
          _ = ‖remainder m‖ := one_mul _
      have hforcing :
          ‖fixedEntryFilterForcing P (K m) (e m) (remainder m) (eta m)‖ ≤
            |eta m| * (2 * ‖K m - K 0‖ * ‖e m‖) + ‖remainder m‖ := by
        unfold fixedEntryFilterForcing
        calc
          _ ≤ ‖-eta m • fixedEntryFilterCommutator P (K m) (e m)‖ +
              ‖P (remainder m)‖ := norm_add_le _ _
          _ = |eta m| * ‖fixedEntryFilterCommutator P (K m) (e m)‖ +
              ‖P (remainder m)‖ := by
            rw [norm_smul, Real.norm_eq_abs]
            simp
          _ ≤ |eta m| * (2 * ‖K m - K 0‖ * ‖e m‖) + ‖remainder m‖ :=
            add_le_add (mul_le_mul_of_nonneg_left hcomm (abs_nonneg _)) hrem
      exact hforcing

end

end MMNNTrain

#print axioms MMNNTrain.fixedEntryFilter_step_bound
#print axioms MMNNTrain.fixedEntryFilter_residual_bound
#print axioms MMNNTrain.norm_fixedEntryFilterCommutator_le_two_opNorm_drift
#print axioms MMNNTrain.finiteRangeSmoothSpectralMultiplier_residual_bound_prefix_combined
#print axioms MMNNTrain.finiteRangeSmoothSpectralMultiplier_residual_bound_of_drift_prefix
