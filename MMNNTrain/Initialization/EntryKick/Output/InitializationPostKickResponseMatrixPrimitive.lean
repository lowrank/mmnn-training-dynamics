import MMNNTrain.Model.Operators.TangentAlgebra
import Mathlib.Analysis.InnerProductSpace.Rayleigh
import Mathlib.Analysis.InnerProductSpace.Symmetric

/-!
# Minimal post-kick response and matrix-field primitives

These two finite sums are the cosine response and its sine-weighted matrix
derivative.  They are self-contained: the larger, currently untracked
fixed-point Gaussian-tail development is not a dependency of deterministic
post-kick transport.
-/

namespace MMNNTrain

noncomputable section

/-- Projection of the outer-weight cosine response onto a hidden direction. -/
def postKickAnchoredResponseProjection {n r : ℕ}
    (W : Fin n → Fin r → ℝ) (B : Fin n → ℝ)
    (z u : Fin r → ℝ) (A : Fin n → ℝ) : ℝ :=
  ∑ k, ((∑ i, u i * W k i) *
    Real.cos (B k + ∑ i, W k i * z i)) * A k

/-- Quadratic projection of the sine-weighted outer-row matrix field. -/
def postKickAnchoredMatrixFieldQuadratic {n r : ℕ}
    (W : Fin n → Fin r → ℝ) (B : Fin n → ℝ)
    (z u : Fin r → ℝ) (A : Fin n → ℝ) : ℝ :=
  ∑ k, ((∑ i, u i * W k i) ^ 2 *
    Real.sin (B k + ∑ i, W k i * z i)) * A k

/-- The initialized response vector at a fixed hidden site. -/
def postKickAnchoredResponseField {n r : ℕ}
    (W : Fin n → Fin r → ℝ) (B : Fin n → ℝ)
    (z : Fin r → ℝ) (A : Fin n → ℝ) (i : Fin r) : ℝ :=
  ∑ k, A k * Real.cos (B k + ∑ j, W k j * z j) * W k i

/-- The scalar directional response is the dot product with its response
vector. -/
theorem postKickAnchoredResponseProjection_eq_dot
    {n r : ℕ} (W : Fin n → Fin r → ℝ) (B : Fin n → ℝ)
    (z u : Fin r → ℝ) (A : Fin n → ℝ) :
    postKickAnchoredResponseProjection W B z u A =
      ∑ i, u i * postKickAnchoredResponseField W B z A i := by
  unfold postKickAnchoredResponseProjection postKickAnchoredResponseField
  calc
    _ = ∑ k, (∑ i, u i * W k i) *
        (Real.cos (B k + ∑ i, W k i * z i) * A k) := by
      apply Finset.sum_congr rfl
      intro k _
      ring
    _ = ∑ k, ∑ i, (u i * W k i) *
        (Real.cos (B k + ∑ j, W k j * z j) * A k) := by
      apply Finset.sum_congr rfl
      intro k _
      rw [Finset.sum_mul]
    _ = ∑ i, u i * ∑ k,
        A k * Real.cos (B k + ∑ j, W k j * z j) * W k i := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k _
      ring

/-- Finite-dimensional Cauchy--Schwarz for the row and response projections. -/
theorem postKick_abs_fin_dot_le_sqrt_energy_mul_sqrt_energy
    {r : ℕ} (u w : Fin r → ℝ) :
    |∑ i, u i * w i| ≤
      Real.sqrt (∑ i, u i ^ 2) * Real.sqrt (∑ i, w i ^ 2) := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin r)) u w
  have hu : 0 ≤ ∑ i, u i ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hsqrt := Real.sqrt_le_sqrt h
  simpa only [Real.sqrt_sq_eq_abs, Real.sqrt_mul hu] using hsqrt

/-- A vector norm is controlled by all of its unit-direction projections. -/
theorem postKick_finiteVector_sum_sq_le_of_unit_dot
    {r : ℕ} (v : Fin r → ℝ) {L : ℝ} (hL : 0 ≤ L)
    (hproj : ∀ u : Fin r → ℝ, (∑ i, u i ^ 2) = 1 →
      |∑ i, u i * v i| ≤ L) :
    (∑ i, v i ^ 2) ≤ L ^ 2 := by
  let S := ∑ i, v i ^ 2
  have hS : 0 ≤ S := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  by_cases hzero : S = 0
  · simpa [S, hzero] using sq_nonneg L
  · have hSpos : 0 < S := lt_of_le_of_ne hS (Ne.symm hzero)
    let s := Real.sqrt S
    have hs : 0 < s := Real.sqrt_pos.2 hSpos
    let u : Fin r → ℝ := fun i ↦ v i / s
    have hu : (∑ i, u i ^ 2) = 1 := by
      dsimp [u]
      calc
        (∑ i, (v i / s) ^ 2) = (∑ i, v i ^ 2) / s ^ 2 := by
          simp_rw [div_pow]
          rw [← Finset.sum_div]
        _ = S / s ^ 2 := by rfl
        _ = 1 := by
          dsimp [s]
          rw [Real.sq_sqrt hS, div_self hzero]
    have hdot : (∑ i, u i * v i) = s := by
      dsimp [u]
      calc
        (∑ i, v i / s * v i) = ∑ i, v i ^ 2 / s := by
          apply Finset.sum_congr rfl
          intro i _
          field_simp [hs.ne']
        _ = (∑ i, v i ^ 2) / s := by
          exact (Finset.sum_div Finset.univ (fun i ↦ v i ^ 2) s).symm
        _ = S / s := by rfl
        _ = s := by
          have hsSq : s ^ 2 = S := by
            dsimp [s]
            exact Real.sq_sqrt hS
          rw [← hsSq]
          field_simp [hs.ne']
    have hbound := hproj u hu
    have hsle : s ≤ L := by
      have habs : |s| ≤ L := by simpa only [hdot] using hbound
      simpa only [abs_of_nonneg hs.le] using habs
    have hsquared := (sq_le_sq₀ hs.le hL).mpr hsle
    change S ≤ L ^ 2
    simpa only [s, Real.sq_sqrt hS] using hsquared

/-- The Euclidean norm of the response field follows from its unit-direction
projection bounds. -/
theorem postKickAnchoredResponseField_norm_le_of_unit_projections
    {n r : ℕ} (W : Fin n → Fin r → ℝ) (B : Fin n → ℝ)
    (z : Fin r → ℝ) (A : Fin n → ℝ) {L : ℝ} (hL : 0 ≤ L)
    (hunit : ∀ u : Fin r → ℝ, (∑ i, u i ^ 2) = 1 →
      |postKickAnchoredResponseProjection W B z u A| ≤ L) :
    ‖(WithLp.toLp 2 (fun i ↦ postKickAnchoredResponseField W B z A i) :
      EuclideanSpace ℝ (Fin r))‖ ≤ L := by
  have hsum := postKick_finiteVector_sum_sq_le_of_unit_dot
    (fun i ↦ postKickAnchoredResponseField W B z A i) hL (by
      intro u hu
      rw [← postKickAnchoredResponseProjection_eq_dot]
      exact hunit u hu)
  apply (sq_le_sq₀ (norm_nonneg _) hL).mp
  rw [EuclideanSpace.real_norm_sq_eq]
  simpa using hsum

/-- The symmetric operator represented by the sine-weighted outer rows. -/
def postKickAnchoredMatrixFieldOperator {n r : ℕ}
    (W : Fin n → Fin r → ℝ) (B : Fin n → ℝ) (z : Fin r → ℝ)
    (A : Fin n → ℝ) : EuclideanSpace ℝ (Fin r) →L[ℝ] EuclideanSpace ℝ (Fin r) :=
  ∑ k, (A k * Real.sin (B k + ∑ i, W k i * z i)) •
    InnerProductSpace.rankOne ℝ
      ((WithLp.toLp 2 (fun i ↦ W k i)) : EuclideanSpace ℝ (Fin r))
      ((WithLp.toLp 2 (fun i ↦ W k i)) : EuclideanSpace ℝ (Fin r))

theorem postKickAnchoredMatrixFieldOperator_inner
    {n r : ℕ} (W : Fin n → Fin r → ℝ) (B : Fin n → ℝ)
    (z : Fin r → ℝ) (A : Fin n → ℝ) (u : EuclideanSpace ℝ (Fin r)) :
    inner ℝ (postKickAnchoredMatrixFieldOperator W B z A u) u =
      postKickAnchoredMatrixFieldQuadratic W B z (fun i ↦ u i) A := by
  simp [postKickAnchoredMatrixFieldOperator, postKickAnchoredMatrixFieldQuadratic,
    InnerProductSpace.rankOne_apply, PiLp.inner_apply]
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k hk
  have hdot : (∑ i, u i * W k i) = ∑ i, W k i * u i := by
    apply Finset.sum_congr rfl
    intro i hi
    ring
  calc
    (∑ i, u i * (A k * Real.sin (B k + ∑ i, W k i * z i) *
        ((∑ x, u x * W k x) * W k i))) =
        (∑ i, u i * W k i) *
          (A k * Real.sin (B k + ∑ i, W k i * z i) * ∑ x, u x * W k x) := by
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro i hi
      ring
    _ = A k * (Real.sin (B k + ∑ i, W k i * z i) *
        (∑ i, u i * W k i) ^ 2) := by ring_nf
    _ = A k * (Real.sin (B k + ∑ i, W k i * z i) *
        (∑ i, W k i * u i) ^ 2) := by
      conv_rhs => rw [← hdot]
    _ = (∑ i, u i * W k i) ^ 2 *
        Real.sin (B k + ∑ i, W k i * z i) * A k := by
      conv_lhs => rw [← hdot]
      ring

theorem postKickAnchoredMatrixFieldOperator_isSymmetric
    {n r : ℕ} (W : Fin n → Fin r → ℝ) (B : Fin n → ℝ)
    (z : Fin r → ℝ) (A : Fin n → ℝ) :
    (postKickAnchoredMatrixFieldOperator W B z A).toLinearMap.IsSymmetric := by
  unfold postKickAnchoredMatrixFieldOperator
  simp only [ContinuousLinearMap.toLinearMap_sum]
  apply LinearMap.isSymmetric_sum (s := Finset.univ)
  intro k hk
  apply LinearMap.IsSymmetric.smul
  · simp
  · exact InnerProductSpace.isSymmetric_rankOne_self _

/-- Unit Rayleigh bounds control the operator norm of a symmetric operator. -/
theorem postKick_symmetric_opNorm_le_of_unit_rayleigh
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (T : E →L[ℝ] E) (hT : (T : E →ₗ[ℝ] E).IsSymmetric)
    {C : ℝ} (hC : 0 ≤ C)
    (hquad : ∀ x, ‖x‖ = 1 → |inner ℝ (T x) x| ≤ C) :
    ‖T‖ ≤ C := by
  rw [ContinuousLinearMap.norm_eq_iSup_rayleighQuotient T hT]
  apply ciSup_le
  intro x
  by_cases hx : x = 0
  · simpa [hx] using hC
  have hxnorm : 0 < ‖x‖ := norm_pos_iff.mpr hx
  let c : ℝ := ‖x‖⁻¹
  have hc : c ≠ 0 := by simp [c, hxnorm.ne']
  have hcx : ‖c • x‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos]
    · dsimp [c]
      exact inv_mul_cancel₀ hxnorm.ne'
    · positivity
  have hreal (y : E) : T.reApplyInnerSelf y = inner ℝ (T y) y := by
    simpa using hT.coe_reApplyInnerSelf_apply y
  calc
    |T.rayleighQuotient x| = |T.rayleighQuotient (c • x)| := by
      rw [T.rayleigh_smul x hc]
    _ = |inner ℝ (T (c • x)) (c • x)| := by
      rw [ContinuousLinearMap.rayleighQuotient, hcx, one_pow, div_one, hreal]
    _ ≤ C := hquad (c • x) hcx

/-- All unit quadratic projections bound the symmetric matrix field's
operator norm. -/
theorem postKickAnchoredMatrixFieldOperator_norm_le_of_unit_quadratic
    {n r : ℕ} (W : Fin n → Fin r → ℝ) (B : Fin n → ℝ)
    (z : Fin r → ℝ) (A : Fin n → ℝ) {C : ℝ} (hC : 0 ≤ C)
    (hunit : ∀ u : Fin r → ℝ, (∑ i, u i ^ 2) = 1 →
      |postKickAnchoredMatrixFieldQuadratic W B z u A| ≤ C) :
    ‖postKickAnchoredMatrixFieldOperator W B z A‖ ≤ C := by
  apply postKick_symmetric_opNorm_le_of_unit_rayleigh _
    (postKickAnchoredMatrixFieldOperator_isSymmetric W B z A) hC
  intro u hu
  have hcoords : (∑ i, u i ^ 2) = 1 := by
    calc
      (∑ i, u i ^ 2) = ‖u‖ ^ 2 := (EuclideanSpace.real_norm_sq_eq u).symm
      _ = 1 ^ 2 := congrArg (fun t : ℝ ↦ t ^ 2) hu
      _ = 1 := by ring
  rw [postKickAnchoredMatrixFieldOperator_inner]
  exact hunit (fun i ↦ u i) hcoords

#print axioms postKick_abs_fin_dot_le_sqrt_energy_mul_sqrt_energy
#print axioms postKick_finiteVector_sum_sq_le_of_unit_dot
#print axioms postKickAnchoredMatrixFieldOperator_norm_le_of_unit_quadratic

end

end MMNNTrain
