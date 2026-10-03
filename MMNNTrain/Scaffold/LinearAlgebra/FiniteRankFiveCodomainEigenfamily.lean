import MMNNTrain.Scaffold.LinearAlgebra.FiniteRankCodomainGramIntertwining
import Mathlib.Analysis.Matrix.Spectrum

/-!
# Five codomain Gram eigenvectors from a singular-value margin

This finite-dimensional result transports a fifth-singular-value lower bound
to five explicit nonzero orthogonal directions for the codomain Gram map.
It contains no covariance, probability, or MMNN-specific assertion.
-/

namespace MMNNTrain

/- A positive finite covariance matrix with a common eigenvalue floor already
provides the exact five-direction data needed by the Hilbert-Gaussian route. -/
theorem exists_five_matrix_covariance_eigenfamily_of_eigenvalue_lower
    (G : Matrix (Fin 5) (Fin 5) ℝ) (hG : G.PosSemidef) {sigma gamma : ℝ}
    (hsigmaSq : sigma ^ 2 ≤ gamma)
    (heig : ∀ i, gamma ≤ hG.isHermitian.eigenvalues i) :
    ∃ a : Fin 5 → EuclideanSpace ℝ (Fin 5),
      Orthonormal ℝ a ∧
        (∀ i, G.toEuclideanLin (a i) =
          hG.isHermitian.eigenvalues i • a i) ∧
        ∀ i, sigma ^ 2 ≤ hG.isHermitian.eigenvalues i := by
  let a : Fin 5 → EuclideanSpace ℝ (Fin 5) := hG.isHermitian.eigenvectorBasis
  refine ⟨a, hG.isHermitian.eigenvectorBasis.orthonormal, ?_, ?_⟩
  · intro i
    dsimp only [a]
    rw [Matrix.toLpLin_apply, ← WithLp.toLp_smul]
    congr 1
    exact hG.isHermitian.mulVec_eigenvectorBasis i
  · intro i
    exact hsigmaSq.trans (heig i)

/-- A positive lower bound on the fifth singular value supplies five nonzero
pairwise-orthogonal codomain Gram eigenvectors with the squared lower bound.
The indices are zero-based: the fifth singular value has index `4`. -/
theorem exists_five_codomainGram_eigenvectors_of_singularValue_four_lower_bound
    {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    (H : E →ₗ[ℝ] F) {σ : ℝ} (hσ : 0 < σ) (hsingular : σ ≤ H.singularValues 4) :
    ∃ x : Fin 5 → E,
      (∀ i, H (x i) ≠ 0) ∧
      (∀ i j, i ≠ j → inner ℝ (H (x i)) (H (x j)) = 0) ∧
      (∀ i, (H ∘ₗ H.adjoint) (H (x i)) = H.singularValues i ^ 2 • H (x i)) ∧
      ∀ i : Fin 5, σ ^ 2 ≤ H.singularValues i ^ 2 := by
  have hrange : 4 < Module.finrank ℝ H.range :=
    H.singularValues_pos_iff_lt_finrank_range.mp (hσ.trans_le hsingular)
  have hdim : 5 ≤ Module.finrank ℝ E :=
    Nat.succ_le_iff.2 (hrange.trans_le (LinearMap.finrank_range_le H))
  let x : Fin 5 → E := fun i ↦
    H.isSymmetric_adjoint_comp_self.eigenvectorBasis rfl (Fin.castLE hdim i)
  have heigen (i : Fin 5) :
      (H.adjoint ∘ₗ H) (x i) = H.singularValues i ^ 2 • x i := by
    dsimp [x]
    change (H.adjoint ∘ₗ H)
      (H.isSymmetric_adjoint_comp_self.eigenvectorBasis rfl (Fin.castLE hdim i)) =
        H.singularValues i ^ 2 •
          H.isSymmetric_adjoint_comp_self.eigenvectorBasis rfl (Fin.castLE hdim i)
    rw [H.isSymmetric_adjoint_comp_self.apply_eigenvectorBasis rfl]
    rw [← H.sq_singularValues_fin rfl]
    simp only [Fin.val_castLE]
    simp [RCLike.ofReal_real_eq_id]
  have hlower (i : Fin 5) : σ ≤ H.singularValues i := by
    calc
      σ ≤ H.singularValues 4 := hsingular
      _ ≤ H.singularValues i := H.singularValues_antitone (by omega)
  have hpositive (i : Fin 5) : 0 < H.singularValues i ^ 2 :=
    sq_pos_of_pos (hσ.trans_le (hlower i))
  refine ⟨x, ?_, ?_, ?_, ?_⟩
  · intro i
    apply map_ne_zero_of_adjoint_comp_self_eigenvector_of_pos H (hpositive i)
    · dsimp [x]
      exact H.isSymmetric_adjoint_comp_self.eigenvectorBasis rfl |>.orthonormal.ne_zero _
    · exact heigen i
  · intro i j hij
    rw [inner_map_map_eq_eigenvalue_mul_inner_of_adjoint_comp_self_eigenvector H (heigen j)]
    have hinner : inner ℝ (x i) (x j) = 0 := by
      dsimp [x]
      exact H.isSymmetric_adjoint_comp_self.eigenvectorBasis rfl |>.orthonormal.inner_eq_zero
        (Fin.castLE_inj.not.mpr hij)
    rw [hinner, mul_zero]
  · intro i
    exact map_adjoint_comp_self_eigenvector_to_self_comp_adjoint H (heigen i)
  · intro i
    exact (sq_le_sq₀ (le_of_lt hσ) (H.singularValues_nonneg (i : ℕ))).mpr (hlower i)

end MMNNTrain
