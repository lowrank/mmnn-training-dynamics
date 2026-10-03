import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.Positive

/-!
The finite-rank ridge resolvent identity.  For a finite-rank map `T`, the
ridge inverse of `T T†` is represented using the finite source Gram
`T† T`.  This is deterministic Hilbert-space algebra: it supplies no
population lower bound, empirical comparison, or random estimate.
-/

namespace MMNNTrain

noncomputable section

private theorem positive_ridge_isUnit
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (A : E →L[ℝ] E) (hA : ∀ x : E, 0 ≤ inner ℝ (A x) x)
    {mu : ℝ} (hmu : 0 < mu) :
    IsUnit (A + mu • ContinuousLinearMap.id ℝ E) := by
  apply ContinuousLinearMap.isUnit_of_forall_le_norm_inner_map _ (c := ⟨mu, hmu.le⟩) hmu
  intro x
  change ‖x‖ ^ 2 * mu ≤ ‖inner ℝ ((A + mu • ContinuousLinearMap.id ℝ E) x) x‖
  rw [add_apply, smul_apply, ContinuousLinearMap.id_apply, inner_add_left,
    real_inner_smul_left, real_inner_self_eq_norm_sq]
  simp only [Real.norm_eq_abs]
  rw [abs_of_nonneg]
  · calc
      ‖x‖ ^ 2 * mu = mu * ‖x‖ ^ 2 := by ring
      _ ≤ inner ℝ (A x) x + mu * ‖x‖ ^ 2 := le_add_of_nonneg_left (hA x)
  · exact add_nonneg (hA x) (mul_nonneg hmu.le (sq_nonneg _))

/-- The finite source Gram of a bounded Hilbert-space map. -/
def finiteRankGramShift
    {E H : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (T : E →L[ℝ] H) (mu : ℝ) : E →L[ℝ] E :=
  (ContinuousLinearMap.adjoint T).comp T + mu • ContinuousLinearMap.id ℝ E

/-- The finite source Gram ridge is invertible at every positive ridge. -/
theorem finiteRankGramShift_isUnit
    {E H : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (T : E →L[ℝ] H) {mu : ℝ} (hmu : 0 < mu) :
    IsUnit (finiteRankGramShift T mu) := by
  apply positive_ridge_isUnit ((ContinuousLinearMap.adjoint T).comp T) ?_ hmu
  intro x
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_left,
    real_inner_self_eq_norm_sq]
  exact sq_nonneg _

/-- The exact finite source-Gram ridge resolvent. -/
noncomputable def finiteRankGramResolvent
    {E H : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (T : E →L[ℝ] H) (mu : ℝ) (hmu : 0 < mu) : E →L[ℝ] E :=
  (finiteRankGramShift_isUnit T hmu).unit.inv

/-- The finite source-Gram resolvent solves its shifted equation. -/
theorem finiteRankGramResolvent_apply
    {E H : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (T : E →L[ℝ] H) {mu : ℝ} (hmu : 0 < mu) (x : E) :
    finiteRankGramShift T mu (finiteRankGramResolvent T mu hmu x) = x := by
  change (finiteRankGramShift T mu)
    ((finiteRankGramShift_isUnit T hmu).unit.inv x) = x
  have h := congrArg (fun S : E →L[ℝ] E => S x)
    (finiteRankGramShift_isUnit T hmu).mul_val_inv
  simpa only [← Units.inv_eq_val_inv, mul_apply_eq_comp, one_apply_eq_self] using h

/-- The target covariance ridge associated to a finite source map. -/
def finiteRankCovarianceShift
    {E H : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (T : E →L[ℝ] H) (mu : ℝ) : H →L[ℝ] H :=
  T.comp (ContinuousLinearMap.adjoint T) + mu • ContinuousLinearMap.id ℝ H

/-- A finite-rank covariance ridge shift is self-adjoint. -/
theorem finiteRankCovarianceShift_isSelfAdjoint
    {E H : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (T : E →L[ℝ] H) (mu : ℝ) :
    IsSelfAdjoint (finiteRankCovarianceShift T mu) := by
  have hcovariance : IsSelfAdjoint (T.comp (ContinuousLinearMap.adjoint T)) :=
    (ContinuousLinearMap.isPositive_self_comp_adjoint T).isSelfAdjoint
  rw [finiteRankCovarianceShift, ContinuousLinearMap.isSelfAdjoint_iff']
  simp only [map_add, map_smul, hcovariance.adjoint_eq, ContinuousLinearMap.adjoint_id]

/-- The positive ridge gives the elementary lower quadratic form of a
finite-rank covariance shift. -/
theorem finiteRankCovarianceShift_quadratic_lower
    {E H : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (T : E →L[ℝ] H) (mu : ℝ) (f : H) :
    mu * ‖f‖ ^ 2 ≤ inner ℝ (finiteRankCovarianceShift T mu f) f := by
  rw [finiteRankCovarianceShift, add_apply, smul_apply, ContinuousLinearMap.id_apply,
    ContinuousLinearMap.comp_apply, inner_add_left, real_inner_smul_left,
    real_inner_self_eq_norm_sq]
  have hnonneg : 0 ≤ inner ℝ (T (ContinuousLinearMap.adjoint T f)) f := by
    rw [← ContinuousLinearMap.adjoint_inner_right T (ContinuousLinearMap.adjoint T f) f,
      real_inner_self_eq_norm_sq]
    exact sq_nonneg _
  linarith

/-- The finite-rank target covariance ridge is invertible at every positive
ridge, including when the covariance itself has a large kernel. -/
theorem finiteRankCovarianceShift_isUnit
    {E H : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (T : E →L[ℝ] H) {mu : ℝ} (hmu : 0 < mu) :
    IsUnit (finiteRankCovarianceShift T mu) := by
  apply positive_ridge_isUnit (T.comp (ContinuousLinearMap.adjoint T)) ?_ hmu
  intro x
  rw [ContinuousLinearMap.comp_apply,
    ← ContinuousLinearMap.adjoint_inner_right T (ContinuousLinearMap.adjoint T x) x,
    real_inner_self_eq_norm_sq]
  exact sq_nonneg _

/-- The exact target covariance ridge resolvent. -/
noncomputable def finiteRankCovarianceResolvent
    {E H : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (T : E →L[ℝ] H) (mu : ℝ) (hmu : 0 < mu) : H →L[ℝ] H :=
  (finiteRankCovarianceShift_isUnit T hmu).unit.inv

/-- The finite-rank covariance resolvent solves its positive shifted equation. -/
theorem finiteRankCovarianceShift_mul_resolvent
    {E H : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (T : E →L[ℝ] H) {mu : ℝ} (hmu : 0 < mu) :
    finiteRankCovarianceShift T mu * finiteRankCovarianceResolvent T mu hmu = 1 := by
  change finiteRankCovarianceShift T mu *
    (finiteRankCovarianceShift_isUnit T hmu).unit.inv = 1
  simpa only [← Units.inv_eq_val_inv] using
    (finiteRankCovarianceShift_isUnit T hmu).mul_val_inv

/-- The Woodbury candidate formed from the finite source Gram. -/
noncomputable def finiteRankCovarianceResolventWoodbury
    {E H : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (T : E →L[ℝ] H) (mu : ℝ) (hmu : 0 < mu) : H →L[ℝ] H :=
  mu⁻¹ • (ContinuousLinearMap.id ℝ H -
    T.comp ((finiteRankGramResolvent T mu hmu).comp (ContinuousLinearMap.adjoint T)))

/-- The finite source-Gram Woodbury candidate is a right inverse of the
target covariance ridge. -/
theorem finiteRankCovarianceShift_comp_Woodbury
    {E H : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (T : E →L[ℝ] H) {mu : ℝ} (hmu : 0 < mu) :
    finiteRankCovarianceShift T mu ∘L
      finiteRankCovarianceResolventWoodbury T mu hmu = ContinuousLinearMap.id ℝ H := by
  apply ContinuousLinearMap.ext
  intro f
  let u := finiteRankGramResolvent T mu hmu (ContinuousLinearMap.adjoint T f)
  have hresolve : ContinuousLinearMap.adjoint T (T u) + mu • u =
      ContinuousLinearMap.adjoint T f := by
    dsimp [u]
    exact finiteRankGramResolvent_apply T hmu (ContinuousLinearMap.adjoint T f)
  have houter : T (ContinuousLinearMap.adjoint T f) =
      T (ContinuousLinearMap.adjoint T (T u)) + mu • T u := by
    calc
      T (ContinuousLinearMap.adjoint T f) =
          T (ContinuousLinearMap.adjoint T (T u) + mu • u) :=
        congrArg T hresolve.symm
      _ = T (ContinuousLinearMap.adjoint T (T u)) + mu • T u := by
        rw [map_add, map_smul]
  simp only [finiteRankCovarianceShift, finiteRankCovarianceResolventWoodbury,
    ContinuousLinearMap.comp_apply, add_apply, smul_apply,
    ContinuousLinearMap.id_apply, sub_apply, map_smul, map_sub]
  have hmu0 : mu ≠ 0 := ne_of_gt hmu
  change mu⁻¹ •
      (T (ContinuousLinearMap.adjoint T f) + mu • f -
        (T (ContinuousLinearMap.adjoint T (T u)) + mu • T u)) = f
  rw [houter]
  have hinv : mu⁻¹ * mu = 1 := inv_mul_cancel₀ hmu0
  calc
    mu⁻¹ • ((T (ContinuousLinearMap.adjoint T (T u)) + mu • T u) + mu • f -
      (T (ContinuousLinearMap.adjoint T (T u)) + mu • T u)) =
        mu⁻¹ • (mu • f) := by module
    _ = f := by rw [smul_smul, hinv, one_smul]

/-- Exact Woodbury resolvent identity for a finite-rank covariance.  It
replaces an infinite-dimensional covariance inverse by the finite source
Gram inverse. -/
theorem finiteRankCovarianceResolvent_eq_Woodbury
    {E H : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (T : E →L[ℝ] H) {mu : ℝ} (hmu : 0 < mu) :
    finiteRankCovarianceResolvent T mu hmu =
      finiteRankCovarianceResolventWoodbury T mu hmu := by
  have hinv : finiteRankCovarianceResolvent T mu hmu ∘L
      finiteRankCovarianceShift T mu = ContinuousLinearMap.id ℝ H := by
    change (finiteRankCovarianceShift_isUnit T hmu).unit.inv *
      finiteRankCovarianceShift T mu = 1
    simpa only [← Units.inv_eq_val_inv] using
      (finiteRankCovarianceShift_isUnit T hmu).val_inv_mul
  calc
    finiteRankCovarianceResolvent T mu hmu =
        finiteRankCovarianceResolvent T mu hmu ∘L ContinuousLinearMap.id ℝ H := by
          rw [ContinuousLinearMap.comp_id]
    _ = finiteRankCovarianceResolvent T mu hmu ∘L
          (finiteRankCovarianceShift T mu ∘L
            finiteRankCovarianceResolventWoodbury T mu hmu) := by
          rw [finiteRankCovarianceShift_comp_Woodbury]
    _ = (finiteRankCovarianceResolvent T mu hmu ∘L
          finiteRankCovarianceShift T mu) ∘L
          finiteRankCovarianceResolventWoodbury T mu hmu := by
          rw [ContinuousLinearMap.comp_assoc]
    _ = finiteRankCovarianceResolventWoodbury T mu hmu := by
          rw [hinv, ContinuousLinearMap.id_comp]

end

end MMNNTrain
