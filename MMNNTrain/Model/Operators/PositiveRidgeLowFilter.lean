import MMNNTrain.Model.Operators.NormalizedL2TangentOperator
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.Positive

/-!
## Mathematical correspondence

Role: Operator/filter scaffold (legacy flat location).
Mathematical content: Defines a positive-ridge resolvent and low filter and proves resolvent
quadratic estimates and complementary coercivity.
Lean entry: `positiveRidgeLowFilter_relative_complement_coercive`.
Manuscript references (secondary): `lem: filters`, `lem: operator facts`.
A supporting module is not by itself a proof of the full referenced paper statement.
-/

/-!
The rational low filter associated to a positive ridge.

For a positive operator `K`, the exact filter `μ (K + μ I)⁻¹` replaces a
spectral-calculus cutoff by a resolvent expression.  Its squared norm is
bounded by the same ridge quadratic form which arises in the target and
conditional-Gaussian estimates.  This is deterministic Hilbert-space algebra;
it does not supply an upper resolvent estimate, a covariance comparison, or a
stopped-dynamics argument.
-/

namespace MMNNTrain

noncomputable section

/-- The positive ridge shift of a continuous real-Hilbert operator. -/
def positiveRidgeShift {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (K : E →L[ℝ] E) (mu : ℝ) : E →L[ℝ] E :=
  K + mu • ContinuousLinearMap.id ℝ E

/-- Positivity makes every strictly positive ridge shift invertible. -/
theorem positiveRidgeShift_isUnit
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (K : E →L[ℝ] E) (hpositive : ∀ f : E, 0 ≤ inner ℝ (K f) f)
    {mu : ℝ} (hmu : 0 < mu) :
    IsUnit (positiveRidgeShift K mu) := by
  apply ContinuousLinearMap.isUnit_of_forall_le_norm_inner_map _ (c := ⟨mu, hmu.le⟩) hmu
  intro f
  change ‖f‖ ^ 2 * mu ≤ ‖inner ℝ (positiveRidgeShift K mu f) f‖
  rw [positiveRidgeShift, add_apply, smul_apply, ContinuousLinearMap.id_apply,
    inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq]
  simp only [Real.norm_eq_abs]
  rw [abs_of_nonneg]
  · calc
      ‖f‖ ^ 2 * mu = mu * ‖f‖ ^ 2 := by ring
      _ ≤ inner ℝ (K f) f + mu * ‖f‖ ^ 2 :=
        le_add_of_nonneg_left (hpositive f)
  · exact add_nonneg (hpositive f) (mul_nonneg hmu.le (sq_nonneg _))

/-- The exact resolvent selected by the positive ridge shift. -/
noncomputable def positiveRidgeResolvent
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (K : E →L[ℝ] E) (hpositive : ∀ f : E, 0 ≤ inner ℝ (K f) f)
    {mu : ℝ} (hmu : 0 < mu) : E →L[ℝ] E :=
  (positiveRidgeShift_isUnit K hpositive hmu).unit.inv

/-- The positive ridge resolvent solves its shifted equation. -/
theorem positiveRidgeShift_mul_resolvent
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (K : E →L[ℝ] E) (hpositive : ∀ f : E, 0 ≤ inner ℝ (K f) f)
    {mu : ℝ} (hmu : 0 < mu) :
    positiveRidgeShift K mu * positiveRidgeResolvent K hpositive hmu = 1 := by
  change positiveRidgeShift K mu *
    (positiveRidgeShift_isUnit K hpositive hmu).unit.inv = 1
  simpa only [← Units.inv_eq_val_inv] using
    (positiveRidgeShift_isUnit K hpositive hmu).mul_val_inv

/-- Pointwise form of the positive ridge resolvent equation. -/
theorem positiveRidgeResolvent_apply
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (K : E →L[ℝ] E) (hpositive : ∀ f : E, 0 ≤ inner ℝ (K f) f)
    {mu : ℝ} (hmu : 0 < mu) (f : E) :
    K (positiveRidgeResolvent K hpositive hmu f) +
        mu • positiveRidgeResolvent K hpositive hmu f = f := by
  change positiveRidgeShift K mu (positiveRidgeResolvent K hpositive hmu f) = f
  have h := congrArg (fun S : E →L[ℝ] E ↦ S f)
    (positiveRidgeShift_mul_resolvent K hpositive hmu)
  simpa only [mul_apply_eq_comp, one_apply_eq_self] using h

/-- The rational low filter `μ (K + μ I)⁻¹`.  It is defined without choosing
an eigenbasis or a hard spectral projector. -/
noncomputable def positiveRidgeLowFilter
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (K : E →L[ℝ] E) (hpositive : ∀ f : E, 0 ≤ inner ℝ (K f) f)
    {mu : ℝ} (hmu : 0 < mu) : E →L[ℝ] E :=
  mu • positiveRidgeResolvent K hpositive hmu

/-- Pointwise form of the rational low filter. -/
theorem positiveRidgeLowFilter_apply
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (K : E →L[ℝ] E) (hpositive : ∀ f : E, 0 ≤ inner ℝ (K f) f)
    {mu : ℝ} (hmu : 0 < mu) (f : E) :
    positiveRidgeLowFilter K hpositive hmu f =
      mu • positiveRidgeResolvent K hpositive hmu f :=
  by
    simp only [positiveRidgeLowFilter, smul_apply]

/-- The rational low-filter energy is bounded by the ridge quadratic form.
This is the finite-line replacement for the scalar filter estimate
`χ(t)^2 ≤ 3 / (1 + t)` in the manuscript. -/
theorem sq_norm_positiveRidgeLowFilter_le_resolvent_quadratic
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (K : E →L[ℝ] E) (hpositive : ∀ f : E, 0 ≤ inner ℝ (K f) f)
    {mu : ℝ} (hmu : 0 < mu) (f : E) :
    ‖positiveRidgeLowFilter K hpositive hmu f‖ ^ 2 ≤
      mu * inner ℝ (positiveRidgeResolvent K hpositive hmu f) f := by
  let R := positiveRidgeResolvent K hpositive hmu
  have hresolve : K (R f) + mu • R f = f := by
    simpa only [R] using positiveRidgeResolvent_apply K hpositive hmu f
  have hinner : inner ℝ (R f) f =
      inner ℝ (K (R f)) (R f) + mu * inner ℝ (R f) (R f) := by
    calc
      inner ℝ (R f) f = inner ℝ (R f) (K (R f) + mu • R f) :=
        congrArg (inner ℝ (R f)) hresolve.symm
      _ = inner ℝ (K (R f)) (R f) + mu * inner ℝ (R f) (R f) := by
        rw [inner_add_right, real_inner_smul_right, real_inner_comm (R f) (K (R f))]
  have hnonneg : 0 ≤ mu * inner ℝ (K (R f)) (R f) :=
    mul_nonneg hmu.le (hpositive (R f))
  calc
    ‖positiveRidgeLowFilter K hpositive hmu f‖ ^ 2 =
        inner ℝ (positiveRidgeLowFilter K hpositive hmu f)
          (positiveRidgeLowFilter K hpositive hmu f) :=
      (real_inner_self_eq_norm_sq _).symm
    _ = mu * mu * inner ℝ (R f) (R f) := by
      change inner ℝ (mu • R f) (mu • R f) = mu * mu * inner ℝ (R f) (R f)
      rw [real_inner_smul_left, real_inner_smul_right]
      ring_nf
    _ ≤ mu * inner ℝ (R f) f := by
      rw [hinner]
      nlinarith
    _ = mu * inner ℝ (positiveRidgeResolvent K hpositive hmu f) f := by
      simp only [R]

/-- Any already-established upper ridge quadratic estimate immediately bounds
the rational low residual.  No spectral selector, eigenbasis, or commuting
covariance hypothesis is introduced by this transfer. -/
theorem sq_norm_positiveRidgeLowFilter_le_of_resolvent_quadratic
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (K : E →L[ℝ] E) (hpositive : ∀ f : E, 0 ≤ inner ℝ (K f) f)
    {mu budget : ℝ} (hmu : 0 < mu) (f : E)
    (hquadratic : mu * inner ℝ (positiveRidgeResolvent K hpositive hmu f) f ≤ budget) :
    ‖positiveRidgeLowFilter K hpositive hmu f‖ ^ 2 ≤ budget :=
  (sq_norm_positiveRidgeLowFilter_le_resolvent_quadratic K hpositive hmu f).trans hquadratic

/-- The complement of the rational low filter has positive `K`-energy at the
ridge scale.  This is the high-pass coercivity replacement for the sharp
spectral projection in the manuscript. -/
theorem positiveRidgeLowFilter_complement_coercive
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (K : E →L[ℝ] E) (hself : IsSelfAdjoint K)
    (hpositive : ∀ f : E, 0 ≤ inner ℝ (K f) f)
    {mu : ℝ} (hmu : 0 < mu) (f : E) :
    mu * ‖f - positiveRidgeLowFilter K hpositive hmu f‖ ^ 2 ≤ inner ℝ (K f) f := by
  let R := positiveRidgeResolvent K hpositive hmu
  have hresolve : K (R f) + mu • R f = f := by
    simpa only [R] using positiveRidgeResolvent_apply K hpositive hmu f
  have hcross (u v : E) : inner ℝ (K u) v = inner ℝ (K v) u := by
    calc
      inner ℝ (K u) v = inner ℝ u (K.adjoint v) :=
        (ContinuousLinearMap.adjoint_inner_right K u v).symm
      _ = inner ℝ u (K v) := by rw [hself.adjoint_eq]
      _ = inner ℝ (K v) u := real_inner_comm _ _
  have hcomplement : f - positiveRidgeLowFilter K hpositive hmu f = K (R f) := by
    calc
      f - positiveRidgeLowFilter K hpositive hmu f = f - mu • R f := by
        rw [positiveRidgeLowFilter_apply]
      _ = (K (R f) + mu • R f) - mu • R f :=
        congrArg (fun v ↦ v - mu • R f) hresolve.symm
      _ = K (R f) := add_sub_cancel_right _ _
  have henergy : inner ℝ (K f) f =
      inner ℝ (K (K (R f))) (K (R f)) +
        2 * mu * inner ℝ (K (R f)) (K (R f)) +
          mu ^ 2 * inner ℝ (K (R f)) (R f) := by
    calc
      inner ℝ (K f) f =
          inner ℝ (K (K (R f) + mu • R f)) (K (R f) + mu • R f) :=
        congrArg₂ (inner ℝ) (congrArg K hresolve.symm) hresolve.symm
      _ = inner ℝ (K (K (R f))) (K (R f)) +
          2 * mu * inner ℝ (K (R f)) (K (R f)) +
            mu ^ 2 * inner ℝ (K (R f)) (R f) := by
        simp_rw [map_add, map_smul, inner_add_left, inner_add_right,
          real_inner_smul_left, real_inner_smul_right, hcross (K (R f)) (R f)]
        ring
  have hfirst : 0 ≤ inner ℝ (K (K (R f))) (K (R f)) := hpositive (K (R f))
  have hmiddle : 0 ≤ mu * inner ℝ (K (R f)) (K (R f)) := by
    apply mul_nonneg hmu.le
    rw [real_inner_self_eq_norm_sq]
    exact sq_nonneg _
  have hlast : 0 ≤ mu ^ 2 * inner ℝ (K (R f)) (R f) :=
    mul_nonneg (sq_nonneg _) (hpositive (R f))
  calc
    mu * ‖f - positiveRidgeLowFilter K hpositive hmu f‖ ^ 2 =
        mu * ‖K (R f)‖ ^ 2 := by rw [hcomplement]
    _ = mu * inner ℝ (K (R f)) (K (R f)) := by
      rw [real_inner_self_eq_norm_sq]
    _ ≤ inner ℝ (K f) f := by
      rw [henergy]
      nlinarith

/-- A relative rational-low-filter bound yields a relative high-pass energy
lower bound.  This is the triangle-inequality form consumed by a residual
filter argument. -/
theorem positiveRidgeLowFilter_relative_complement_coercive
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (K : E →L[ℝ] E) (hself : IsSelfAdjoint K)
    (hpositive : ∀ f : E, 0 ≤ inner ℝ (K f) f)
    {mu delta : ℝ} (hmu : 0 < mu) (hdelta_nonneg : 0 ≤ delta) (hdelta : delta ≤ 1)
    (f : E) (hlow : ‖positiveRidgeLowFilter K hpositive hmu f‖ ≤ delta * ‖f‖) :
    mu * (1 - delta) ^ 2 * ‖f‖ ^ 2 ≤ inner ℝ (K f) f := by
  have htriangle : ‖f‖ ≤ ‖f - positiveRidgeLowFilter K hpositive hmu f‖ +
      ‖positiveRidgeLowFilter K hpositive hmu f‖ := by
    calc
      ‖f‖ = ‖(f - positiveRidgeLowFilter K hpositive hmu f) +
          positiveRidgeLowFilter K hpositive hmu f‖ := by rw [sub_add_cancel]
      _ ≤ ‖f - positiveRidgeLowFilter K hpositive hmu f‖ +
          ‖positiveRidgeLowFilter K hpositive hmu f‖ := norm_add_le _ _
  have hdelta_norm_nonneg : 0 ≤ delta * ‖f‖ :=
    mul_nonneg hdelta_nonneg (norm_nonneg _)
  have hcomplement_lower : (1 - delta) * ‖f‖ ≤
      ‖f - positiveRidgeLowFilter K hpositive hmu f‖ := by
    linarith
  have hcomplement_lower_nonneg : 0 ≤ (1 - delta) * ‖f‖ :=
    mul_nonneg (sub_nonneg.mpr hdelta) (norm_nonneg _)
  have hsquare : (1 - delta) ^ 2 * ‖f‖ ^ 2 ≤
      ‖f - positiveRidgeLowFilter K hpositive hmu f‖ ^ 2 := by
    calc
      (1 - delta) ^ 2 * ‖f‖ ^ 2 = ((1 - delta) * ‖f‖) ^ 2 := by ring
      _ ≤ ‖f - positiveRidgeLowFilter K hpositive hmu f‖ ^ 2 :=
        (sq_le_sq₀ hcomplement_lower_nonneg (norm_nonneg _)).mpr hcomplement_lower
  calc
    mu * (1 - delta) ^ 2 * ‖f‖ ^ 2 = mu * ((1 - delta) ^ 2 * ‖f‖ ^ 2) := by ring
    _ ≤ mu * ‖f - positiveRidgeLowFilter K hpositive hmu f‖ ^ 2 :=
      mul_le_mul_of_nonneg_left hsquare hmu.le
    _ ≤ inner ℝ (K f) f :=
      positiveRidgeLowFilter_complement_coercive K hself hpositive hmu f

end

end MMNNTrain
