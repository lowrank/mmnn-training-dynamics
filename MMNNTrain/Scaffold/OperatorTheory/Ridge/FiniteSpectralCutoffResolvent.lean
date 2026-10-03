import MMNNTrain.Scaffold.OperatorTheory.Ridge.FiniteResolventLowEigenvector
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
Finite-dimensional diagonal spectral-cutoff algebra.  The statements here
require an already supplied positive operator, resolvent identity, and
orthonormal eigenbasis.  They do not construct these data for MMNN.
-/

namespace MMNNTrain

open scoped BigOperators

noncomputable section

/-- The finite spectral multiplier associated to an orthonormal basis. -/
def finiteSpectralCutoff {ι E : Type*} [Fintype ι] [DecidableEq ι]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (b : OrthonormalBasis ι ℝ E) (chi : ι → ℝ) (f : E) : E :=
  ∑ i, (chi i * inner ℝ (b i) f) • b i

private theorem positive_shift_injective
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (K : E →L[ℝ] E) {mu : ℝ} (hpositive : ∀ y : E, 0 ≤ inner ℝ (K y) y)
    (hmu : 0 < mu) {y : E} (hy : K y + mu • y = 0) : y = 0 := by
  have hinner := congrArg (fun z => inner ℝ z y) hy
  have hsum : inner ℝ (K y) y + mu * ‖y‖ ^ 2 = 0 := by
    simpa only [inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq,
      inner_zero_left] using hinner
  have hsq : ‖y‖ ^ 2 = 0 := by
    nlinarith [hpositive y, sq_nonneg ‖y‖]
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp hsq)

/-- A positive shifted resolvent acts diagonally on an eigenvector. -/
private theorem resolvent_apply_eigenvector
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (K R : E →L[ℝ] E) {mu kappa : ℝ} (x : E)
    (hpositive : ∀ y : E, 0 ≤ inner ℝ (K y) y) (hmu : 0 < mu)
    (hresolve : ∀ y : E, K (R y) + mu • R y = y)
    (heigen : K x = kappa • x) (hdenom : kappa + mu ≠ 0) :
    R x = (kappa + mu)⁻¹ • x := by
  have hscaled :
      K ((kappa + mu)⁻¹ • x) + mu • ((kappa + mu)⁻¹ • x) = x := by
    rw [map_smul, heigen]
    simp only [smul_smul]
    have hinv : (kappa + mu)⁻¹ * (kappa + mu) = 1 := inv_mul_cancel₀ hdenom
    calc
      ((kappa + mu)⁻¹ * kappa) • x + (mu * (kappa + mu)⁻¹) • x =
          ((kappa + mu)⁻¹ * (kappa + mu)) • x := by
            rw [← add_smul]
            ring
      _ = x := by rw [hinv, one_smul]
  have hzero :
      K (R x - (kappa + mu)⁻¹ • x) + mu • (R x - (kappa + mu)⁻¹ • x) = 0 := by
    calc
      K (R x - (kappa + mu)⁻¹ • x) + mu • (R x - (kappa + mu)⁻¹ • x) =
          (K (R x) + mu • R x) -
            (K ((kappa + mu)⁻¹ • x) + mu • ((kappa + mu)⁻¹ • x)) := by
            simp only [map_sub, map_smul]
            module
      _ = 0 := by rw [hresolve x, hscaled, sub_self]
  exact sub_eq_zero.mp (positive_shift_injective K hpositive hmu hzero)

/-- A diagonal finite spectral cutoff is bounded by its supplied resolvent
quadratic form.  The scalar premise is exactly the pointwise cutoff bound;
all analytic work is isolated in the hypotheses. -/
theorem finiteSpectralCutoff_sq_norm_le_resolvent_quadratic
    {ι E : Type*} [Fintype ι] [DecidableEq ι]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (b : OrthonormalBasis ι ℝ E) (K R : E →L[ℝ] E)
    (chi kappa : ι → ℝ) {mu C : ℝ} (f : E)
    (hpositive : ∀ y : E, 0 ≤ inner ℝ (K y) y) (hmu : 0 < mu)
    (hresolve : ∀ y : E, K (R y) + mu • R y = y)
    (heigen : ∀ i, K (b i) = kappa i • b i)
    (hdenom : ∀ i, kappa i + mu ≠ 0)
    (hcut : ∀ i, chi i ^ 2 ≤ C * mu * (kappa i + mu)⁻¹) :
    ‖finiteSpectralCutoff b chi f‖ ^ 2 ≤ C * mu * inner ℝ (R f) f := by
  have hRapply : R f = ∑ i, ((kappa i + mu)⁻¹ * inner ℝ (b i) f) • b i := by
    calc
      R f = R (∑ i, inner ℝ (b i) f • b i) :=
        congrArg R (b.sum_repr' f).symm
      _ = ∑ i, (inner ℝ (b i) f) • R (b i) := by
        simp only [map_sum, map_smul]
      _ = ∑ i, ((kappa i + mu)⁻¹ * inner ℝ (b i) f) • b i := by
        apply Finset.sum_congr rfl
        intro i _
        rw [resolvent_apply_eigenvector K R (b i) hpositive hmu hresolve
          (heigen i) (hdenom i), smul_smul]
        ring
  have hcutoff_inner :
      inner ℝ (finiteSpectralCutoff b chi f) (finiteSpectralCutoff b chi f) =
        ∑ i, chi i ^ 2 * (inner ℝ (b i) f) ^ 2 := by
    rw [finiteSpectralCutoff, b.orthonormal.inner_sum]
    apply Finset.sum_congr rfl
    intro i _
    simp only [starRingEnd_apply, star_trivial]
    ring
  have hresolvent_inner :
      inner ℝ (R f) f = ∑ i, (kappa i + mu)⁻¹ * (inner ℝ (b i) f) ^ 2 := by
    calc
      inner ℝ (R f) f = inner ℝ
          (∑ i, ((kappa i + mu)⁻¹ * inner ℝ (b i) f) • b i) f := by
            rw [hRapply]
      _ = inner ℝ (∑ i, ((kappa i + mu)⁻¹ * inner ℝ (b i) f) • b i)
          (∑ i, inner ℝ (b i) f • b i) :=
            congrArg (inner ℝ (∑ i, ((kappa i + mu)⁻¹ * inner ℝ (b i) f) • b i))
              (b.sum_repr' f).symm
      _ = ∑ i, (kappa i + mu)⁻¹ * (inner ℝ (b i) f) ^ 2 := by
        rw [b.orthonormal.inner_sum]
        apply Finset.sum_congr rfl
        intro i _
        simp only [starRingEnd_apply, star_trivial]
        ring
  rw [← real_inner_self_eq_norm_sq, hcutoff_inner, hresolvent_inner,
    Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  calc
    chi i ^ 2 * inner ℝ (b i) f ^ 2 ≤
        (C * mu * (kappa i + mu)⁻¹) * inner ℝ (b i) f ^ 2 :=
      mul_le_mul_of_nonneg_right (hcut i) (sq_nonneg _)
    _ = C * mu * ((kappa i + mu)⁻¹ * inner ℝ (b i) f ^ 2) := by ring

end

end MMNNTrain
