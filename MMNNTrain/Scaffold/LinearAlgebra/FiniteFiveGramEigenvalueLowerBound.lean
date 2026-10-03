import MMNNTrain.Scaffold.LinearAlgebra.FiniteFiveGramEntrywisePerturbation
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

/-- A positive-semidefinite shift gives the same explicit eigenvalue floor
without requiring a determinant or trace estimate. -/
theorem eigenvalue_lower_fin_five_of_posSemidef_shift
    (G : Matrix (Fin 5) (Fin 5) ℝ) (hG : G.PosSemidef) {gamma : ℝ}
    (hshift : (G - gamma • (1 : Matrix (Fin 5) (Fin 5) ℝ)).PosSemidef)
    (i : Fin 5) :
    gamma ≤ hG.isHermitian.eigenvalues i := by
  have hmargin : ∀ x : Fin 5 → ℝ,
      gamma * dotProduct x x ≤ dotProduct x (Matrix.mulVec G x) := by
    intro x
    have hnonneg := hshift.dotProduct_mulVec_nonneg x
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
      dotProduct_sub, dotProduct_smul] at hnonneg
    exact sub_nonneg.mp hnonneg
  simpa only [mul_zero, sub_zero] using
    (eigenvalue_lower_finFive_of_entrywise_abs_sub_le G G hG (epsilon := 0) hmargin
      (by norm_num)
      (fun _ _ ↦ by simp) i)

/-- A positive semidefinite real `5 × 5` matrix with determinant at least
`d` and trace at most `T` has the corresponding quadratic-form margin. -/
theorem quadratic_lower_fin_five_of_posSemidef_det_lower_trace_upper
    (G : Matrix (Fin 5) (Fin 5) ℝ) (hG : G.PosSemidef) {d T : ℝ}
    (hdet : d ≤ G.det) (htrace : G.trace ≤ T) (hT : 0 < T)
    (x : Fin 5 → ℝ) :
    (d / T ^ 4) * dotProduct x x ≤ dotProduct x (G.mulVec x) := by
  let gamma : ℝ := d / T ^ 4
  have heig (i : Fin 5) : gamma ≤ hG.isHermitian.eigenvalues i :=
    eigenvalue_lower_fin_five_of_posSemidef_det_lower_trace_upper G hG hdet htrace hT i
  let U := hG.isHermitian.eigenvectorUnitary
  let D : Matrix (Fin 5) (Fin 5) ℝ :=
    Matrix.diagonal (RCLike.ofReal (K := ℝ) ∘ hG.isHermitian.eigenvalues)
  have hdiag_eq : D - gamma • 1 =
      Matrix.diagonal (fun i => hG.isHermitian.eigenvalues i - gamma) := by
    ext i j
    by_cases hij : i = j <;> simp [D, hij]
  have hdiag : (D - gamma • 1).PosSemidef := by
    rw [hdiag_eq]
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
      (Matrix.isHermitian_diagonal _) ?_
    intro y
    calc
      0 ≤ ∑ i, (hG.isHermitian.eigenvalues i - gamma) * y i ^ 2 :=
        Finset.sum_nonneg fun i _ => mul_nonneg (sub_nonneg.mpr (heig i)) (sq_nonneg _)
      _ = star y ⬝ᵥ (Matrix.diagonal (fun i =>
          hG.isHermitian.eigenvalues i - gamma)).mulVec y := by
        simp [dotProduct, Matrix.mulVec, Matrix.diagonal]
        apply Finset.sum_congr rfl
        intro i _
        ring
  have hfactor : G - gamma • 1 = (U : Matrix (Fin 5) (Fin 5) ℝ) *
      (D - gamma • 1) * star U := by
    rw [hG.isHermitian.spectral_theorem]
    simp only [U, D, Unitary.conjStarAlgAut_apply]
    rw [mul_sub, mul_smul_comm, sub_mul, smul_mul_assoc]
    simp [mul_assoc]
  have hshift : (G - gamma • 1).PosSemidef := by
    rw [hfactor]
    exact (_root_.Matrix.IsUnit.posSemidef_star_right_conjugate_iff
      (Unitary.isUnit_coe (U := U))).mpr hdiag
  have hnonneg := hshift.dotProduct_mulVec_nonneg x
  rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
    dotProduct_sub, dotProduct_smul] at hnonneg
  simpa [gamma] using sub_nonneg.mp hnonneg

end Matrix

end

end MMNNTrain
