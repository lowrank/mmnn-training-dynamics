import MMNNTrain.Scaffold.OperatorTheory.Ridge.FiniteRankRidgeResolvent
import MMNNTrain.Model.Target.TargetParametrixResolventTransfer

/-!
The positive-ridge energy interface for a finite-rank covariance `T T†`.
These deterministic Hilbert-space facts make a future high-sector target
reconstruction usable without asserting that such a reconstruction exists.
-/

namespace MMNNTrain

noncomputable section

/-- The finite-rank covariance resolvent is also a left inverse of its
positive ridge shift. -/
theorem finiteRankCovarianceResolvent_mul_shift
    {E H : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (T : E →L[ℝ] H) {mu : ℝ} (hmu : 0 < mu) :
    finiteRankCovarianceResolvent T mu hmu * finiteRankCovarianceShift T mu = 1 := by
  change (finiteRankCovarianceShift_isUnit T hmu).unit.inv *
    finiteRankCovarianceShift T mu = 1
  simpa only [← Units.inv_eq_val_inv] using
    (finiteRankCovarianceShift_isUnit T hmu).val_inv_mul

/-- The positive finite-rank covariance resolvent is self-adjoint. -/
theorem finiteRankCovarianceResolvent_isSelfAdjoint
    {E H : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (T : E →L[ℝ] H) {mu : ℝ} (hmu : 0 < mu) :
    IsSelfAdjoint (finiteRankCovarianceResolvent T mu hmu) := by
  apply LinearMap.IsSymmetric.isSelfAdjoint
  intro u v
  let A := finiteRankCovarianceShift T mu
  let R := finiteRankCovarianceResolvent T mu hmu
  have hresolve (f : H) : A (R f) = f := by
    have h := congrArg (fun S : H →L[ℝ] H ↦ S f)
      (finiteRankCovarianceShift_mul_resolvent T hmu)
    simpa only [A, R, mul_apply_eq_comp, one_apply_eq_self] using h
  calc
    inner ℝ (R u) v = inner ℝ (R u) (A (R v)) := by rw [hresolve v]
    _ = inner ℝ (A (R u)) (R v) := by
      exact (finiteRankCovarianceShift_isSelfAdjoint T mu).isSymmetric _ _ |>.symm
    _ = inner ℝ u (R v) := by rw [hresolve u]

/-- The finite-rank covariance resolvent has nonnegative quadratic form. -/
theorem finiteRankCovarianceResolvent_quadratic_nonneg
    {E H : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (T : E →L[ℝ] H) {mu : ℝ} (hmu : 0 < mu) (f : H) :
    0 ≤ inner ℝ (finiteRankCovarianceResolvent T mu hmu f) f := by
  let A := finiteRankCovarianceShift T mu
  let R := finiteRankCovarianceResolvent T mu hmu
  have hresolve : A (R f) = f := by
    have h := congrArg (fun S : H →L[ℝ] H ↦ S f)
      (finiteRankCovarianceShift_mul_resolvent T hmu)
    simpa only [A, R, mul_apply_eq_comp, one_apply_eq_self] using h
  have hshift_nonneg : 0 ≤ inner ℝ (A (R f)) (R f) := by
    exact (mul_nonneg hmu.le (sq_nonneg _)).trans
      (finiteRankCovarianceShift_quadratic_lower T mu (R f))
  calc
    0 ≤ inner ℝ (A (R f)) (R f) := hshift_nonneg
    _ = inner ℝ f (R f) := by rw [hresolve]
    _ = inner ℝ (R f) f := real_inner_comm _ _

/-- The finite-rank covariance resolvent satisfies the sharp scalar
ridge-energy estimate. -/
theorem finiteRankCovarianceResolvent_quadratic_le_norm_sq
    {E H : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (T : E →L[ℝ] H) {mu : ℝ} (hmu : 0 < mu) (f : H) :
    mu * inner ℝ (finiteRankCovarianceResolvent T mu hmu f) f ≤ ‖f‖ ^ 2 := by
  let C := T.comp (ContinuousLinearMap.adjoint T)
  let A := finiteRankCovarianceShift T mu
  let R := finiteRankCovarianceResolvent T mu hmu
  have hresolve : A (R f) = f := by
    have h := congrArg (fun S : H →L[ℝ] H ↦ S f)
      (finiteRankCovarianceShift_mul_resolvent T hmu)
    simpa only [A, R, mul_apply_eq_comp, one_apply_eq_self] using h
  have hC_nonneg : 0 ≤ inner ℝ (C (R f)) (R f) := by
    dsimp [C]
    rw [← ContinuousLinearMap.adjoint_inner_right T (ContinuousLinearMap.adjoint T (R f))
        (R f), real_inner_self_eq_norm_sq]
    exact sq_nonneg _
  have hC_sq_nonneg : 0 ≤ inner ℝ (C (R f)) (C (R f)) := by
    rw [real_inner_self_eq_norm_sq]
    exact sq_nonneg _
  have hdifference :
      inner ℝ (A (R f)) (A (R f)) - mu * inner ℝ (R f) (A (R f)) =
        inner ℝ (C (R f)) (C (R f)) + mu * inner ℝ (C (R f)) (R f) := by
    dsimp [A, C, finiteRankCovarianceShift]
    simp only [add_apply, smul_apply, ContinuousLinearMap.id_apply,
      ContinuousLinearMap.comp_apply, inner_add_left, inner_add_right,
      real_inner_smul_left, real_inner_smul_right]
    rw [real_inner_comm (R f) (T (ContinuousLinearMap.adjoint T (R f)))]
    ring
  have hmain : mu * inner ℝ (R f) (A (R f)) ≤ inner ℝ (A (R f)) (A (R f)) := by
    nlinarith [hdifference, mul_nonneg hmu.le hC_nonneg]
  calc
    mu * inner ℝ (R f) f = mu * inner ℝ (R f) (A (R f)) := by rw [hresolve]
    _ ≤ inner ℝ (A (R f)) (A (R f)) := hmain
    _ = ‖f‖ ^ 2 := by rw [hresolve, real_inner_self_eq_norm_sq]

/-- At half ridge, the resolvent energy of a difference is bounded by the
energy of its second term and the norm square of its first term. -/
theorem finiteRankCovarianceHalfRidgeResolvent_quadratic_sub_le
    {E H : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (T : E →L[ℝ] H) {mu : ℝ} (hmu : 0 < mu) (u v : H) :
    mu * inner ℝ (finiteRankCovarianceResolvent T (mu / 2) (by linarith) (u - v)) (u - v) ≤
      2 * mu * inner ℝ (finiteRankCovarianceResolvent T (mu / 2) (by linarith) v) v +
        4 * ‖u‖ ^ 2 := by
  let R := finiteRankCovarianceResolvent T (mu / 2) (by linarith)
  have hhalf : 0 < mu / 2 := by linarith
  have hadd := resolvent_quadratic_add_le R
    (finiteRankCovarianceResolvent_isSelfAdjoint T hhalf)
    (fun f ↦ finiteRankCovarianceResolvent_quadratic_nonneg T hhalf f) u (-v)
  have hscaled := mul_le_mul_of_nonneg_left hadd hmu.le
  have hu := finiteRankCovarianceResolvent_quadratic_le_norm_sq T hhalf u
  have hneg : inner ℝ (R (-v)) (-v) = inner ℝ (R v) v := by
    simp only [map_neg, inner_neg_left, inner_neg_right, neg_neg]
  change mu * inner ℝ (R (u - v)) (u - v) ≤
    2 * mu * inner ℝ (R v) v + 4 * ‖u‖ ^ 2
  rw [sub_eq_add_neg]
  calc
    mu * inner ℝ (R (u + -v)) (u + -v) ≤
        mu * (2 * inner ℝ (R u) u + 2 * inner ℝ (R (-v)) (-v)) := hscaled
    _ = 4 * ((mu / 2) * inner ℝ (R u) u) +
        2 * mu * inner ℝ (R (-v)) (-v) := by ring
    _ ≤ 4 * ‖u‖ ^ 2 + 2 * mu * inner ℝ (R v) v := by
      rw [hneg]
      exact add_le_add (mul_le_mul_of_nonneg_left hu (by norm_num)) (le_refl _)
    _ = 2 * mu * inner ℝ (R v) v + 4 * ‖u‖ ^ 2 := by ring

/-- The finite-rank ridge resolvent contracts covariance-range energy. -/
theorem finiteRankCovarianceResolvent_covariance_range_le
    {E H : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (T : E →L[ℝ] H) {mu : ℝ} (hmu : 0 < mu) (h : H) :
    inner ℝ (finiteRankCovarianceResolvent T mu hmu
      (T (ContinuousLinearMap.adjoint T h))) (T (ContinuousLinearMap.adjoint T h)) ≤
      inner ℝ (T (ContinuousLinearMap.adjoint T h)) h := by
  let C := T.comp (ContinuousLinearMap.adjoint T)
  let A := finiteRankCovarianceShift T mu
  let R := finiteRankCovarianceResolvent T mu hmu
  have hright (f : H) : A (R f) = f := by
    have h' := congrArg (fun S : H →L[ℝ] H ↦ S f)
      (finiteRankCovarianceShift_mul_resolvent T hmu)
    simpa only [A, R, mul_apply_eq_comp, one_apply_eq_self] using h'
  have hleft (f : H) : R (A f) = f := by
    have h' := congrArg (fun S : H →L[ℝ] H ↦ S f)
      (finiteRankCovarianceResolvent_mul_shift T hmu)
    simpa only [A, R, mul_apply_eq_comp, one_apply_eq_self] using h'
  have hdecompose : C h = A h - mu • h := by
    change C h = C h + mu • h - mu • h
    rw [add_sub_cancel_right]
  have hRCh : R (C h) = h - mu • R h := by
    rw [hdecompose, map_sub, map_smul, hleft]
  have hcross : 0 ≤ inner ℝ (R h) (C h) := by
    calc
      inner ℝ (R h) (C h) = inner ℝ (R h) (A h - mu • h) := by rw [hdecompose]
      _ = inner ℝ (R h) (A h) - mu * inner ℝ (R h) h := by
        rw [inner_sub_right, real_inner_smul_right]
      _ = inner ℝ (A (R h)) h - mu * inner ℝ (R h) h := by
        change inner ℝ (R h) (finiteRankCovarianceShift T mu h) -
            mu * inner ℝ (R h) h =
          inner ℝ (finiteRankCovarianceShift T mu (R h)) h -
            mu * inner ℝ (R h) h
        apply congrArg (fun x : ℝ ↦ x - mu * inner ℝ (R h) h)
        exact (finiteRankCovarianceShift_isSelfAdjoint T mu).isSymmetric (R h) h |>.symm
      _ = ‖h‖ ^ 2 - mu * inner ℝ (R h) h := by
        rw [hright, real_inner_self_eq_norm_sq]
      _ ≥ 0 := sub_nonneg.mpr
        (finiteRankCovarianceResolvent_quadratic_le_norm_sq T hmu h)
  calc
    inner ℝ (R (C h)) (C h) = inner ℝ (h - mu • R h) (C h) := by rw [hRCh]
    _ = inner ℝ h (C h) - mu * inner ℝ (R h) (C h) := by
      rw [inner_sub_left, real_inner_smul_left]
    _ ≤ inner ℝ h (C h) := sub_le_self _ (mul_nonneg hmu.le hcross)
    _ = inner ℝ (C h) h := real_inner_comm _ _

/-- The finite-rank covariance resolvent at half ridge obeys the
target-parametrix quadratic estimate. -/
theorem finiteRankCovarianceHalfRidgeResolvent_quadratic_le_of_reconstruction
    {E H : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (T : E →L[ℝ] H) {mu : ℝ} (hmu : 0 < mu) (v h remainder : H)
    (hreconstruct : v = T (ContinuousLinearMap.adjoint T h) + remainder) :
    mu * inner ℝ (finiteRankCovarianceResolvent T (mu / 2) (by linarith) v) v ≤
      2 * mu * ‖h‖ * (‖v‖ + ‖remainder‖) + 4 * ‖remainder‖ ^ 2 := by
  have hhalf : 0 < mu / 2 := by linarith
  exact resolvent_quadratic_le_of_parametrix_norm
    (T.comp (ContinuousLinearMap.adjoint T))
    (finiteRankCovarianceResolvent T (mu / 2) hhalf) hmu
    (finiteRankCovarianceResolvent_isSelfAdjoint T hhalf)
    (finiteRankCovarianceResolvent_quadratic_nonneg T hhalf)
    (finiteRankCovarianceResolvent_covariance_range_le T hhalf)
    (by
      simpa only [div_eq_mul_inv, mul_assoc] using
        finiteRankCovarianceResolvent_quadratic_le_norm_sq T hhalf)
    v h remainder hreconstruct

end

end MMNNTrain
