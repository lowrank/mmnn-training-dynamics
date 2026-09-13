import Mathlib.Analysis.InnerProductSpace.SingularValues

/-!
# The rank-five consequence of a singular-value margin

This finite-dimensional interface records only the algebraic consequence of a
fifth-singular-value lower bound.  It deliberately does not assert the
analytic uniform lower bound needed for the hidden-Taylor response map.
-/

namespace MMNNTrain

noncomputable section

/-- A strictly positive fifth singular value (zero-based index `4`) forces the
range to have dimension at least five. -/
theorem finrank_range_ge_five_of_singularValue_four_pos
    {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    (T : E →ₗ[ℝ] F) (h : 0 < T.singularValues 4) :
    5 ≤ Module.finrank ℝ T.range := by
  exact Nat.succ_le_iff.2 (T.singularValues_pos_iff_lt_finrank_range.mp h)

/-- A positive numerical lower bound on the fifth singular value has the same
rank-five consequence. -/
theorem finrank_range_ge_five_of_singularValue_four_lower_bound
    {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    (T : E →ₗ[ℝ] F) {σ : ℝ} (hσ : 0 < σ) (h : σ ≤ T.singularValues 4) :
    5 ≤ Module.finrank ℝ T.range :=
  finrank_range_ge_five_of_singularValue_four_pos T (hσ.trans_le h)

/-- The Gram operator has the squared fifth singular value as an eigenvalue
whenever that singular value is positive. -/
theorem hasEigenvalue_adjoint_comp_self_singularValue_four_sq_of_singularValue_four_pos
    {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    (T : E →ₗ[ℝ] F) (h : 0 < T.singularValues 4) :
    Module.End.HasEigenvalue (LinearMap.adjoint T ∘ₗ T) (T.singularValues 4 ^ 2) := by
  apply T.hasEigenvalue_adjoint_comp_self_sq_singularValues
  exact (T.singularValues_pos_iff_lt_finrank_range.mp h).trans_le
    (LinearMap.finrank_range_le T)

/-- A positive fifth singular-value lower bound makes the associated Gram
eigenvalue strictly positive. -/
theorem singularValue_four_sq_pos_of_singularValue_four_lower_bound
    {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    (T : E →ₗ[ℝ] F) {σ : ℝ} (hσ : 0 < σ) (h : σ ≤ T.singularValues 4) :
    0 < T.singularValues 4 ^ 2 := by
  exact sq_pos_of_pos (hσ.trans_le h)

end

end MMNNTrain
