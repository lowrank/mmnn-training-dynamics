import MMNNTrain.FiniteMatrixGramProjector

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

end

end MMNNTrain
