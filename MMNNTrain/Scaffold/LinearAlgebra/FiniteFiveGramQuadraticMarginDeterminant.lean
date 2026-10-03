import MMNNTrain.Scaffold.LinearAlgebra.FiniteFiveGramEntrywisePerturbation

/-!
The finite-dimensional reverse direction from a uniform quadratic margin to
a determinant lower bound for a positive-semidefinite real `5 × 5` Gram.
-/

namespace MMNNTrain

noncomputable section

/-- A nonnegative quadratic lower margin for a positive-semidefinite
five-by-five matrix lower-bounds its determinant by the fifth margin power. -/
theorem finiteFiveGram_det_lower_of_quadratic_margin
    (G : Matrix (Fin 5) (Fin 5) ℝ) (hG : G.PosSemidef) {gamma : ℝ}
    (hgamma : 0 ≤ gamma)
    (hlower : ∀ x : Fin 5 → ℝ,
      gamma * dotProduct x x ≤ dotProduct x (Matrix.mulVec G x)) :
    gamma ^ 5 ≤ G.det := by
  have heig : ∀ i : Fin 5, gamma ≤ hG.isHermitian.eigenvalues i := by
    intro i
    simpa only [mul_zero, sub_zero] using
      Matrix.eigenvalue_lower_finFive_of_entrywise_abs_sub_le G G hG (epsilon := 0) hlower
        (by norm_num) (fun _ _ ↦ by simp) i
  calc
    gamma ^ 5 = ∏ _i : Fin 5, gamma := by norm_num
    _ ≤ ∏ i : Fin 5, hG.isHermitian.eigenvalues i :=
      Finset.prod_le_prod (fun _ _ ↦ hgamma) (fun i _ ↦ heig i)
    _ = G.det := hG.isHermitian.det_eq_prod_eigenvalues.symm

end

end MMNNTrain
