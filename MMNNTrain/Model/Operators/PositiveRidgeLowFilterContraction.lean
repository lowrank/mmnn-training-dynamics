import MMNNTrain.Model.Operators.PositiveRidgeLowFilter
import MMNNTrain.Dynamics.Descent.FixedEntryFilterResidualRecursion

/-!
# Contractive rational entry filter

The resolvent-defined low filter is a contraction and commutes with its entry
operator. These are the exact operator inputs for a fixed-filter residual
recursion, without choosing a spectral basis or a smooth cutoff.
-/

namespace MMNNTrain

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- The positive ridge resolvent is also a left inverse of its shift. -/
theorem positiveRidgeResolvent_mul_positiveRidgeShift
    (K : E →L[ℝ] E) (hpositive : ∀ f : E, 0 ≤ inner ℝ (K f) f)
    {mu : ℝ} (hmu : 0 < mu) :
    positiveRidgeResolvent K hpositive hmu * positiveRidgeShift K mu = 1 := by
  change (positiveRidgeShift_isUnit K hpositive hmu).unit.inv *
    positiveRidgeShift K mu = 1
  simpa only [← Units.inv_eq_val_inv] using
    (positiveRidgeShift_isUnit K hpositive hmu).val_inv_mul

/-- The rational low filter commutes with the fixed entry operator. -/
theorem positiveRidgeLowFilter_commutes
    (K : E →L[ℝ] E) (hpositive : ∀ f : E, 0 ≤ inner ℝ (K f) f)
    {mu : ℝ} (hmu : 0 < mu) :
    (positiveRidgeLowFilter K hpositive hmu).comp K =
      K.comp (positiveRidgeLowFilter K hpositive hmu) := by
  let S := positiveRidgeShift K mu
  let R := positiveRidgeResolvent K hpositive hmu
  have hSinj : Function.Injective S := by
    intro u v huv
    have hRSh := congrArg R huv
    have hRS := positiveRidgeResolvent_mul_positiveRidgeShift K hpositive hmu
    have hRSapply (x : E) : R (S x) = x := by
      have h := congrArg (fun T : E →L[ℝ] E ↦ T x) hRS
      simpa only [mul_apply_eq_comp, one_apply_eq_self] using h
    simpa only [hRSapply] using hRSh
  have hSK (f : E) : S (K f) = K (S f) := by
    dsimp [S, positiveRidgeShift]
    simp only [add_apply, smul_apply,
      ContinuousLinearMap.id_apply, map_add, map_smul]
  have hSR (f : E) : S (R f) = f := by
    change K (R f) + mu • R f = f
    exact positiveRidgeResolvent_apply K hpositive hmu f
  have hRK (f : E) : R (K f) = K (R f) := by
    apply hSinj
    rw [hSK, hSR, hSR]
  ext f
  simp only [ContinuousLinearMap.comp_apply, positiveRidgeLowFilter,
    smul_apply, map_smul]
  exact congrArg (mu • ·) (hRK f)

/-- Positivity alone makes the rational low filter contractive. -/
theorem positiveRidgeLowFilter_opNorm_le_one
    (K : E →L[ℝ] E) (hpositive : ∀ f : E, 0 ≤ inner ℝ (K f) f)
    {mu : ℝ} (hmu : 0 < mu) :
    ‖positiveRidgeLowFilter K hpositive hmu‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
  intro f
  let u := positiveRidgeResolvent K hpositive hmu f
  have hresolve : K u + mu • u = f := by
    simpa only [u] using positiveRidgeResolvent_apply K hpositive hmu f
  have henergy : mu * ‖u‖ ^ 2 ≤ inner ℝ f u := by
    calc
      mu * ‖u‖ ^ 2 ≤ inner ℝ (K u) u + mu * ‖u‖ ^ 2 :=
        le_add_of_nonneg_left (hpositive u)
      _ = inner ℝ f u := by
        rw [← hresolve, inner_add_left, real_inner_smul_left,
          real_inner_self_eq_norm_sq]
  have hquad : mu * ‖u‖ ^ 2 ≤ ‖f‖ * ‖u‖ :=
    henergy.trans (real_inner_le_norm f u)
  have hlinear : mu * ‖u‖ ≤ ‖f‖ := by
    by_cases hu : ‖u‖ = 0
    · simp [hu]
    · have hup : 0 < ‖u‖ := lt_of_le_of_ne (norm_nonneg u) (Ne.symm hu)
      by_contra h
      have hpos : 0 < mu * ‖u‖ - ‖f‖ := sub_pos.mpr (lt_of_not_ge h)
      nlinarith [mul_pos hpos hup]
  calc
    ‖positiveRidgeLowFilter K hpositive hmu f‖ = mu * ‖u‖ := by
      rw [positiveRidgeLowFilter_apply, norm_smul, Real.norm_eq_abs,
        abs_of_pos hmu]
    _ ≤ ‖f‖ := hlinear
    _ = 1 * ‖f‖ := by ring

/-- The concrete rational entry filter has the manuscript's twice-drift
commutator charge against any later tangent operator. -/
theorem norm_positiveRidgeLowFilter_commutator_le_two_opNorm_drift
    (K₀ K : E →L[ℝ] E) (hpositive : ∀ f : E, 0 ≤ inner ℝ (K₀ f) f)
    {mu : ℝ} (hmu : 0 < mu) (e : E) :
    ‖fixedEntryFilterCommutator
        (positiveRidgeLowFilter K₀ hpositive hmu) K e‖ ≤
      2 * ‖K - K₀‖ * ‖e‖ :=
  norm_fixedEntryFilterCommutator_le_two_opNorm_drift
    (positiveRidgeLowFilter K₀ hpositive hmu) K₀ K e
    (positiveRidgeLowFilter_commutes K₀ hpositive hmu)
    (positiveRidgeLowFilter_opNorm_le_one K₀ hpositive hmu)

/-- The fixed rational low residual is bounded by its entry value, the
accumulated moving-kernel forcing, and the nonlinear Taylor remainder. -/
theorem positiveRidgeLowFilter_residual_bound_of_drift
    (K : ℕ → E →L[ℝ] E)
    (hpositive : ∀ f : E, 0 ≤ inner ℝ (K 0 f) f)
    {mu : ℝ} (hmu : 0 < mu)
    (e remainder : ℕ → E) (eta : ℕ → ℝ)
    (hupdate : ∀ m, e (m + 1) = e m - eta m • K m (e m) + remainder m)
    (hcontract : ∀ m (v : E), ‖v - eta m • K m v‖ ≤ ‖v‖)
    (j : ℕ) :
    ‖positiveRidgeLowFilter (K 0) hpositive hmu (e j)‖ ≤
      ‖positiveRidgeLowFilter (K 0) hpositive hmu (e 0)‖ +
        ∑ m ∈ Finset.range j,
          (|eta m| * (2 * ‖K m - K 0‖ * ‖e m‖) + ‖remainder m‖) := by
  let P := positiveRidgeLowFilter (K 0) hpositive hmu
  have hP : ‖P‖ ≤ 1 := positiveRidgeLowFilter_opNorm_le_one (K 0) hpositive hmu
  have hterm (m : ℕ) :
      ‖eta m • fixedEntryFilterCommutator P (K m) (e m)‖ +
          ‖P (remainder m)‖ ≤
        |eta m| * (2 * ‖K m - K 0‖ * ‖e m‖) + ‖remainder m‖ := by
    have hcomm := norm_positiveRidgeLowFilter_commutator_le_two_opNorm_drift
      (K 0) (K m) hpositive hmu (e m)
    have hrem : ‖P (remainder m)‖ ≤ ‖remainder m‖ := by
      calc
        ‖P (remainder m)‖ ≤ ‖P‖ * ‖remainder m‖ := P.le_opNorm _
        _ ≤ 1 * ‖remainder m‖ :=
          mul_le_mul_of_nonneg_right hP (norm_nonneg _)
        _ = ‖remainder m‖ := one_mul _
    calc
      _ = |eta m| * ‖fixedEntryFilterCommutator P (K m) (e m)‖ +
          ‖P (remainder m)‖ := by rw [norm_smul, Real.norm_eq_abs]
      _ ≤ |eta m| * (2 * ‖K m - K 0‖ * ‖e m‖) + ‖remainder m‖ :=
        add_le_add (mul_le_mul_of_nonneg_left hcomm (abs_nonneg _)) hrem
  have hbase := fixedEntryFilter_residual_bound P K e remainder eta hupdate hcontract j
  calc
    ‖P (e j)‖ ≤ ‖P (e 0)‖ +
        ∑ m ∈ Finset.range j,
          (‖eta m • fixedEntryFilterCommutator P (K m) (e m)‖ +
            ‖P (remainder m)‖) := hbase
    _ ≤ ‖P (e 0)‖ +
        ∑ m ∈ Finset.range j,
          (|eta m| * (2 * ‖K m - K 0‖ * ‖e m‖) + ‖remainder m‖) := by
      exact add_le_add (le_refl _) (Finset.sum_le_sum (by
        intro m hm
        exact hterm m))

#print axioms positiveRidgeLowFilter_commutes
#print axioms positiveRidgeLowFilter_opNorm_le_one
#print axioms norm_positiveRidgeLowFilter_commutator_le_two_opNorm_drift
#print axioms positiveRidgeLowFilter_residual_bound_of_drift

end

end MMNNTrain
