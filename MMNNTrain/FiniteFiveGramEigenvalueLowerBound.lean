import Mathlib.Analysis.Matrix.PosDef

/-!
The scalar spectral half of the five-dimensional determinant/trace estimate.

For a positive semidefinite real `5 × 5` matrix, a determinant lower bound
and trace upper bound put the explicit lower bound `d / T^4` on every
eigenvalue.  This is independent of the MMNN source matrix and can be reused
by either covariance route.
-/

namespace MMNNTrain

noncomputable section

namespace Matrix

/-- A positive semidefinite real `5 × 5` matrix with determinant at least
`d` and trace at most `T` has every eigenvalue at least `d / T^4`. -/
theorem eigenvalue_lower_fin_five_of_posSemidef_det_lower_trace_upper
    (G : Matrix (Fin 5) (Fin 5) ℝ) (hG : G.PosSemidef) {d T : ℝ}
    (hdet : d ≤ G.det) (htrace : G.trace ≤ T) (hT : 0 < T)
    (i : Fin 5) :
    d / T ^ 4 ≤ hG.isHermitian.eigenvalues i := by
  let eig : Fin 5 → ℝ := fun j ↦
    RCLike.ofReal (K := ℝ) (hG.isHermitian.eigenvalues j)
  have heig_nonneg (j : Fin 5) : 0 ≤ eig j := by
    exact hG.eigenvalues_nonneg j
  have hsum : (∑ j, eig j) = G.trace := by
    simpa only [eig] using hG.isHermitian.trace_eq_sum_eigenvalues.symm
  have heig_le_T (j : Fin 5) : eig j ≤ T := by
    calc
      eig j ≤ ∑ k, eig k :=
        Finset.single_le_sum (fun k _ ↦ heig_nonneg k) (Finset.mem_univ j)
      _ = G.trace := hsum
      _ ≤ T := htrace
  have hprod_erase : (∏ j ∈ (Finset.univ.erase i), eig j) ≤ T ^ 4 := by
    calc
      ∏ j ∈ (Finset.univ.erase i), eig j ≤ ∏ _j ∈ (Finset.univ.erase i), T :=
        Finset.prod_le_prod (fun j _ ↦ heig_nonneg j) (fun j _ ↦ heig_le_T j)
      _ = T ^ 4 := by norm_num
  have hprod : d ≤ eig i * T ^ 4 := by
    calc
      d ≤ G.det := hdet
      _ = ∏ j, eig j := by
        simpa only [eig] using hG.isHermitian.det_eq_prod_eigenvalues
      _ = eig i * ∏ j ∈ (Finset.univ.erase i), eig j := by
        rw [Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
      _ ≤ eig i * T ^ 4 :=
        mul_le_mul_of_nonneg_left hprod_erase (heig_nonneg i)
  have heig_lower : d / T ^ 4 ≤ eig i :=
    (div_le_iff₀ (pow_pos hT 4)).mpr (by simpa [mul_comm] using hprod)
  simpa only [eig, RCLike.ofReal_real_eq_id, id_eq] using heig_lower

end Matrix

end

end MMNNTrain
