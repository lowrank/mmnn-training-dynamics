import MMNNTrain.Scaffold.LinearAlgebra.FiniteMatrixGramProjector

/-!
Entrywise determinant stability for real `5 × 5` matrices.

This is the deterministic continuity splice for a finite covariance limit.
It supplies 25 positive entrywise tolerances around every positive-determinant
reference matrix, without making a probabilistic assertion.
-/

namespace MMNNTrain

noncomputable section

/-- The finite entrywise strict-neighborhood relation for real `5 × 5`
matrices. -/
def finiteFiveMatrixEntrywiseClose (A B rho : Matrix (Fin 5) (Fin 5) ℝ) : Prop :=
  ∀ i j, |B i j - A i j| < rho i j

/-- A positive determinant remains at least half as large in a sufficiently
small, possibly coordinate-dependent, entrywise neighborhood. -/
theorem exists_finiteFiveMatrixEntrywiseClose_det_lower_half_of_det_pos
    (A : Matrix (Fin 5) (Fin 5) ℝ) (hA : 0 < A.det) :
    ∃ rho : Matrix (Fin 5) (Fin 5) ℝ, (∀ i j, 0 < rho i j) ∧
      ∀ B : Matrix (Fin 5) (Fin 5) ℝ,
        finiteFiveMatrixEntrywiseClose A B rho → A.det / 2 ≤ B.det := by
  have hopen : IsOpen {B : Matrix (Fin 5) (Fin 5) ℝ | A.det / 2 < B.det} := by
    exact isOpen_Ioi.preimage continuous_id.matrix_det
  have hA_mem : A ∈ {B : Matrix (Fin 5) (Fin 5) ℝ | A.det / 2 < B.det} := by
    dsimp
    linarith
  obtain ⟨u, hu, husub⟩ := (isOpen_pi_iff'.mp hopen) A hA_mem
  have hinner : ∀ i : Fin 5, ∃ v : Fin 5 → Set ℝ,
      (∀ j, IsOpen (v j) ∧ A i j ∈ v j) ∧ Set.univ.pi v ⊆ u i := by
    intro i
    exact (isOpen_pi_iff'.mp (hu i).1) (A i) (hu i).2
  choose v hv hvsub using hinner
  have hballs : ∀ i j, ∃ rho > 0, Metric.ball (A i j) rho ⊆ v i j := by
    intro i j
    exact Metric.mem_nhds_iff.mp ((hv i j).1.mem_nhds (hv i j).2)
  choose rho hrho hrho_sub using hballs
  refine ⟨rho, hrho, ?_⟩
  intro B hB
  apply le_of_lt
  apply husub
  intro i _
  apply hvsub i
  intro j _
  apply hrho_sub i j
  simpa [finiteFiveMatrixEntrywiseClose, Metric.mem_ball, Real.dist_eq] using hB i j

/-- Nonsingularity is likewise stable in a finite entrywise neighborhood.
This version does not require choosing a sign for the reference determinant. -/
theorem exists_finiteFiveMatrixEntrywiseClose_det_ne_zero
    (A : Matrix (Fin 5) (Fin 5) ℝ) (hA : A.det ≠ 0) :
    ∃ rho : Matrix (Fin 5) (Fin 5) ℝ, (∀ i j, 0 < rho i j) ∧
      ∀ B : Matrix (Fin 5) (Fin 5) ℝ,
        finiteFiveMatrixEntrywiseClose A B rho → B.det ≠ 0 := by
  have hopen : IsOpen {B : Matrix (Fin 5) (Fin 5) ℝ | B.det ≠ 0} :=
    isOpen_ne.preimage continuous_id.matrix_det
  have hA_mem : A ∈ {B : Matrix (Fin 5) (Fin 5) ℝ | B.det ≠ 0} := hA
  obtain ⟨u, hu, husub⟩ := (isOpen_pi_iff'.mp hopen) A hA_mem
  have hinner : ∀ i : Fin 5, ∃ v : Fin 5 → Set ℝ,
      (∀ j, IsOpen (v j) ∧ A i j ∈ v j) ∧ Set.univ.pi v ⊆ u i := by
    intro i
    exact (isOpen_pi_iff'.mp (hu i).1) (A i) (hu i).2
  choose v hv hvsub using hinner
  have hballs : ∀ i j, ∃ rho > 0, Metric.ball (A i j) rho ⊆ v i j := by
    intro i j
    exact Metric.mem_nhds_iff.mp ((hv i j).1.mem_nhds (hv i j).2)
  choose rho hrho hrho_sub using hballs
  refine ⟨rho, hrho, ?_⟩
  intro B hB
  apply husub
  intro i _
  apply hvsub i
  intro j _
  apply hrho_sub i j
  simpa [finiteFiveMatrixEntrywiseClose, Metric.mem_ball, Real.dist_eq] using hB i j

/-- A five-row matrix whose first five columns are `c • B` and whose
remaining columns vanish has exactly the expected row Gram.  This packages
the width-padding algebra independently of any initialization model. -/
theorem fiveByWidth_rowGram_eq_of_castAdd_and_natAdd
    (m : ℕ) (C : Matrix (Fin 5) (Fin (5 + m)) ℝ) (B : Matrix (Fin 5) (Fin 5) ℝ)
    (c : ℝ) (hfirst : ∀ i k, C i (Fin.castAdd m k) = c * B i k)
    (hextra : ∀ i k, C i (Fin.natAdd 5 k) = 0) :
    C * C.transpose = (c ^ 2) • (B * B.transpose) := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.transpose_apply]
  rw [Fin.sum_univ_add]
  simp_rw [hfirst, hextra]
  simp only [mul_zero, Finset.sum_const_zero, add_zero]
  change (∑ k : Fin 5, c * B i k * (c * B j k)) =
    c ^ 2 * ∑ k : Fin 5, B i k * B j k
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  ring

/-- Restricting a padded five-row matrix to its active five columns recovers
the scalar coefficient matrix itself. -/
theorem fiveByWidth_activeColumnSubmatrix_eq_of_castAdd
    (m : ℕ) (C : Matrix (Fin 5) (Fin (5 + m)) ℝ) (B : Matrix (Fin 5) (Fin 5) ℝ)
    (c : ℝ) (hfirst : ∀ i k, C i (Fin.castAdd m k) = c * B i k) :
    C.submatrix id (Fin.castAdd m) = c • B := by
  ext i k
  change C i (Fin.castAdd m k) = c * B i k
  exact hfirst i k

/-- A nonzero active scalar and a nonsingular five-by-five coefficient matrix
give a nonsingular active-column submatrix. -/
theorem det_fiveByWidth_activeColumnSubmatrix_ne_zero_of_castAdd
    (m : ℕ) (C : Matrix (Fin 5) (Fin (5 + m)) ℝ) (B : Matrix (Fin 5) (Fin 5) ℝ)
    (c : ℝ) (hfirst : ∀ i k, C i (Fin.castAdd m k) = c * B i k)
    (hc : c ≠ 0) (hB : B.det ≠ 0) :
    (C.submatrix id (Fin.castAdd m)).det ≠ 0 := by
  rw [fiveByWidth_activeColumnSubmatrix_eq_of_castAdd m C B c hfirst, Matrix.det_smul]
  exact mul_ne_zero (pow_ne_zero _ hc) hB

/-- Reindexing five exposed columns along an equivalence gives their Gram as
the expected scalar rescaling of a fixed five-by-five coefficient matrix. -/
theorem fiveByFive_rowGram_eq_of_equiv_entrywise
    {alpha : Type*} [Fintype alpha] (e : Fin 5 ≃ alpha) (C : Matrix (Fin 5) alpha ℝ)
    (B : Matrix (Fin 5) (Fin 5) ℝ) (c : ℝ) (hentry : ∀ i k, C i (e k) = c * B i k) :
    C * C.transpose = (c ^ 2) • (B * B.transpose) := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.transpose_apply]
  rw [← Equiv.sum_comp e]
  simp_rw [hentry]
  change (∑ k : Fin 5, c * B i k * (c * B j k)) =
    c ^ 2 * ∑ k : Fin 5, B i k * B j k
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  ring

end

end MMNNTrain
