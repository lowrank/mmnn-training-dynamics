import MMNNTrain.FiniteRankFiveCodomainEigenfamily

/-!
# Five orthonormal codomain Gram eigenvectors

This normalizes the finite codomain Gram eigenfamily supplied by a fifth
singular-value margin.  It adds no covariance or MMNN-specific claim.
-/

namespace MMNNTrain

/-- A fifth-singular-value lower bound supplies five orthonormal codomain Gram
eigenvectors, whose eigenvalues retain the squared lower bound. -/
theorem exists_five_orthonormal_codomainGram_eigenvectors_of_singularValue_four_lower_bound
    {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    (H : E →ₗ[ℝ] F) {σ : ℝ} (hσ : 0 < σ) (hsingular : σ ≤ H.singularValues 4) :
    ∃ y : Fin 5 → F,
      Orthonormal ℝ y ∧
      (∀ i, (H ∘ₗ H.adjoint) (y i) = H.singularValues i ^ 2 • y i) ∧
      ∀ i : Fin 5, σ ^ 2 ≤ H.singularValues i ^ 2 := by
  obtain ⟨x, hxne, hxorth, hxeigen, hxlower⟩ :=
    exists_five_codomainGram_eigenvectors_of_singularValue_four_lower_bound H hσ hsingular
  let y : Fin 5 → F := fun i ↦ ‖H (x i)‖⁻¹ • H (x i)
  refine ⟨y, ?_, ?_, hxlower⟩
  · rw [orthonormal_iff_ite]
    intro i j
    by_cases hij : i = j
    · subst j
      dsimp [y]
      rw [inner_smul_left, inner_smul_right, inner_self_eq_norm_sq_to_K]
      simp only [starRingEnd_apply, star_trivial, RCLike.ofReal_real_eq_id]
      have hnorm : ‖H (x i)‖ ≠ 0 := norm_ne_zero_iff.mpr (hxne i)
      field_simp
      simp
    · simp [hij, y, inner_smul_left, inner_smul_right, hxorth i j hij]
  · intro i
    dsimp [y]
    change (H ∘ₗ H.adjoint) (‖H (x i)‖⁻¹ • H (x i)) =
      H.singularValues i ^ 2 • (‖H (x i)‖⁻¹ • H (x i))
    rw [(H ∘ₗ H.adjoint).map_smul, hxeigen i, smul_smul, smul_smul]
    congr 1
    ring

end MMNNTrain
