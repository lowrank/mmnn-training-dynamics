import Mathlib.Analysis.InnerProductSpace.Adjoint

/-!
The scalar finite-dimensional resolvent calculation used by a low-spectral
cutoff.  This module deliberately assumes a supplied resolvent identity; it
does not construct an inverse, compare covariances, or make an analytic,
empirical, or adaptive claim.
-/

namespace MMNNTrain

noncomputable section

/-- On an eigenvector, a supplied resolvent identity gives the exact scalar
quadratic-form formula.  This is the finite algebra behind spectral
calculus; a later application must separately construct `R`. -/
theorem resolvent_quadratic_eq_sq_norm_divisor_on_eigenvector
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (K R : E →L[ℝ] E) (mu kappa : ℝ) (x : E)
    (hself : IsSelfAdjoint K)
    (hresolve : K (R x) + mu • R x = x)
    (heigen : K x = kappa • x) :
    (kappa + mu) * inner ℝ (R x) x = ‖x‖ ^ 2 := by
  have hcross : inner ℝ (K (R x)) x = inner ℝ (R x) (K x) := by
    calc
      inner ℝ (K (R x)) x = inner ℝ (R x) (K.adjoint x) :=
        (ContinuousLinearMap.adjoint_inner_right K (R x) x).symm
      _ = inner ℝ (R x) (K x) := by rw [hself.adjoint_eq]
  calc
    (kappa + mu) * inner ℝ (R x) x =
        inner ℝ (K (R x)) x + inner ℝ (mu • R x) x := by
      rw [hcross, heigen, real_inner_smul_right, real_inner_smul_left]
      ring
    _ = inner ℝ (K (R x) + mu • R x) x := (inner_add_left _ _ _).symm
    _ = inner ℝ x x := by rw [hresolve]
    _ = ‖x‖ ^ 2 := real_inner_self_eq_norm_sq x

/-- The scalar cutoff `kappa ≤ 2 * mu` is dominated by three times the
resolvent quadratic form on its eigenvector.  The positivity premise is
explicit so this statement can be used with any later finite-dimensional
resolvent construction. -/
theorem sq_norm_le_three_mul_mu_resolvent_quadratic_of_eigenvalue_le_two_mul
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (K R : E →L[ℝ] E) {mu kappa : ℝ} (x : E)
    (hself : IsSelfAdjoint K)
    (hresolve : K (R x) + mu • R x = x)
    (heigen : K x = kappa • x)
    (hRpositive : 0 ≤ inner ℝ (R x) x)
    (hkappa : kappa ≤ 2 * mu) :
    ‖x‖ ^ 2 ≤ 3 * mu * inner ℝ (R x) x := by
  have hscalar : kappa + mu ≤ 3 * mu := by linarith
  calc
    ‖x‖ ^ 2 = (kappa + mu) * inner ℝ (R x) x :=
      (resolvent_quadratic_eq_sq_norm_divisor_on_eigenvector K R mu kappa x
        hself hresolve heigen).symm
    _ ≤ (3 * mu) * inner ℝ (R x) x :=
      mul_le_mul_of_nonneg_right hscalar hRpositive
    _ = 3 * mu * inner ℝ (R x) x := by ring

end

end MMNNTrain
