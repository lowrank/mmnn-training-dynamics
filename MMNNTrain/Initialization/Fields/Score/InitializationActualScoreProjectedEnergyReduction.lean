import MMNNTrain.Initialization.Fields.Score.InitializationActualScoreProjectedRowTransfer
import Mathlib.Tactic

/-!
# Exact-score spectral mass from projected outer-row energy

The compactified kernel may depend on all outer weights, but its pointwise
absolute bound still gives a deterministic Frobenius estimate.  This reduces
the adaptive score-tail problem to one uniform sample-energy bound for the
outer-weight rows.
-/

namespace MMNNTrain

noncomputable section

/-- The projected exact-score Hermitian matrix has squared eigenvalue mass
bounded by the empirical energy of the projected outer-weight rows. -/
theorem actualScoreProjectedHermitianMatrix_signedEigenvalue_sq_sum_le_of_projectedOuterRowEnergy
    {n r : ℕ} (hn : 0 < n) (z : InitializationCoordinate n r → ℝ)
    (fixed : FixedParameters n r) (x y : ℝ) (w : Fin r → ℝ)
    (hfrequency : ∀ j, |fixed.innerFrequency j| ≤ 1) :
    ∑ k, (actualScoreProjectedHermitianMatrix_isHermitian
        (nonAmplitudeEnvironmentTuple n r z) fixed x y w).eigenvalues k ^ 2 ≤
      (n : ℝ)⁻¹ * ∑ l, (actualScoreProjectedOuterRow n r w z l) ^ 2 := by
  let P : Fin n → ℝ := actualScoreProjectedOuterRow n r w z
  let C : Matrix (Fin n) (Fin n) ℝ :=
    actualScoreProjectedQuadraticCoefficientMatrix
      (nonAmplitudeEnvironmentTuple n r z) fixed x y w
  let Q : Matrix (Fin n) (Fin n) ℝ :=
    actualScoreProjectedHermitianMatrix
      (nonAmplitudeEnvironmentTuple n r z) fixed x y w
  let q : ℝ := (n : ℝ)⁻¹
  have hnReal : 0 < (n : ℝ) := by exact_mod_cast hn
  have hscale : (Real.sqrt (n : ℝ))⁻¹ ^ 2 = q := by
    dsimp [q]
    rw [inv_pow, Real.sq_sqrt hnReal.le]
  have hQentry (k l : Fin n) :
      Q k l = q * ((C k l + C l k) / 2) := by
    dsimp [Q, C, q]
    unfold actualScoreProjectedHermitianMatrix actualScoreProjectedSymmetricMatrix
      sourceInitialHiddenQuadraticSymmetricPart
    rw [hscale]
    simp only [Matrix.smul_apply, smul_eq_mul, Matrix.add_apply, Matrix.transpose_apply]
    ring
  have hCentry (k l : Fin n) :
      C k l = actualScoreCompactifiedKernelCoefficient
          (nonAmplitudeEnvironmentTuple n r z) fixed x y k l * P l := by
    exact actualScoreProjectedQuadraticCoefficientMatrix_eq_kernel_mul_outerRow
      z fixed x y w k l
  have hK (k l : Fin n) :
      |actualScoreCompactifiedKernelCoefficient
          (nonAmplitudeEnvironmentTuple n r z) fixed x y k l| ≤ 1 :=
    abs_actualScoreCompactifiedKernelCoefficient_le_one hn
      (nonAmplitudeEnvironmentTuple n r z) fixed x y hfrequency k l
  have hCentry_sq (k l : Fin n) : C k l ^ 2 ≤ P l ^ 2 := by
    rw [hCentry]
    have habs :
        |actualScoreCompactifiedKernelCoefficient
            (nonAmplitudeEnvironmentTuple n r z) fixed x y k l * P l| ≤ |P l| := by
      rw [abs_mul]
      calc
        |actualScoreCompactifiedKernelCoefficient
            (nonAmplitudeEnvironmentTuple n r z) fixed x y k l| * |P l| ≤
            1 * |P l| := mul_le_mul_of_nonneg_right (hK k l) (abs_nonneg _)
        _ = |P l| := one_mul _
    calc
      _ = |actualScoreCompactifiedKernelCoefficient
          (nonAmplitudeEnvironmentTuple n r z) fixed x y k l * P l| ^ 2 := by
        rw [sq_abs]
      _ ≤ |P l| ^ 2 := (sq_le_sq₀ (abs_nonneg _) (abs_nonneg _)).mpr habs
      _ = P l ^ 2 := by rw [sq_abs]
  have hentry_sq (k l : Fin n) :
      Q k l ^ 2 ≤ q ^ 2 * ((P l ^ 2 + P k ^ 2) / 2) := by
    have hleft := hCentry_sq k l
    have hright := hCentry_sq l k
    rw [hCentry] at hleft hright
    have hhalf :
        ((actualScoreCompactifiedKernelCoefficient
              (nonAmplitudeEnvironmentTuple n r z) fixed x y k l * P l +
          actualScoreCompactifiedKernelCoefficient
              (nonAmplitudeEnvironmentTuple n r z) fixed x y l k * P k) / 2) ^ 2 ≤
          (P l ^ 2 + P k ^ 2) / 2 := by
      nlinarith [sq_nonneg
        (actualScoreCompactifiedKernelCoefficient
            (nonAmplitudeEnvironmentTuple n r z) fixed x y k l * P l -
          actualScoreCompactifiedKernelCoefficient
            (nonAmplitudeEnvironmentTuple n r z) fixed x y l k * P k)]
    rw [hQentry]
    calc
      (q * ((C k l + C l k) / 2)) ^ 2 =
          q ^ 2 * ((C k l + C l k) / 2) ^ 2 := by ring
      _ ≤ q ^ 2 * ((P l ^ 2 + P k ^ 2) / 2) := by
        rw [hCentry, hCentry]
        exact mul_le_mul_of_nonneg_left hhalf (sq_nonneg q)
  have hentry_sum :
      ∑ k : Fin n, ∑ l : Fin n, Q k l ^ 2 ≤
        ∑ k : Fin n, ∑ l : Fin n, q ^ 2 * ((P l ^ 2 + P k ^ 2) / 2) := by
    apply Finset.sum_le_sum
    intro k _
    apply Finset.sum_le_sum
    intro l _
    exact hentry_sq k l
  let S : ℝ := ∑ l : Fin n, P l ^ 2
  have hraw_sum :
      ∑ k : Fin n, ∑ l : Fin n, (P l ^ 2 + P k ^ 2) =
        2 * (n : ℝ) * S := by
    calc
      ∑ k : Fin n, ∑ l : Fin n, (P l ^ 2 + P k ^ 2) =
          ∑ k : Fin n, (S + (n : ℝ) * P k ^ 2) := by
            apply Finset.sum_congr rfl
            intro k _
            rw [Finset.sum_add_distrib]
            simp [S, Finset.sum_const, nsmul_eq_mul]
      _ = (n : ℝ) * S + (n : ℝ) * S := by
            rw [Finset.sum_add_distrib]
            have hconst : (∑ _k : Fin n, S) = (n : ℝ) * S := by
              simp [Finset.sum_const, nsmul_eq_mul]
            have hweighted :
                (∑ k : Fin n, (n : ℝ) * P k ^ 2) =
                  (n : ℝ) * ∑ k : Fin n, P k ^ 2 := by
              rw [← Finset.mul_sum]
            rw [hconst, hweighted]
      _ = 2 * (n : ℝ) * S := by ring
  have henergy_sum :
      ∑ k : Fin n, ∑ l : Fin n, q ^ 2 * ((P l ^ 2 + P k ^ 2) / 2) = q * S := by
    have hfactor (k l : Fin n) :
        q ^ 2 * ((P l ^ 2 + P k ^ 2) / 2) =
          (q ^ 2 / 2) * (P l ^ 2 + P k ^ 2) := by ring
    simp_rw [hfactor]
    calc
      ∑ k : Fin n, ∑ l : Fin n,
          (q ^ 2 / 2) * (P l ^ 2 + P k ^ 2) =
        ∑ k : Fin n, (q ^ 2 / 2) * ∑ l : Fin n, (P l ^ 2 + P k ^ 2) := by
          apply Finset.sum_congr rfl
          intro k _
          rw [← Finset.mul_sum]
      _ = (q ^ 2 / 2) * ∑ k : Fin n, ∑ l : Fin n, (P l ^ 2 + P k ^ 2) := by
          rw [← Finset.mul_sum]
      _ = q * S := by
        rw [hraw_sum]
        dsimp [q]
        field_simp [hnReal.ne']
  have hbudget : ∑ k : Fin n, ∑ l : Fin n, Q k l ^ 2 ≤ q * S :=
    hentry_sum.trans_eq henergy_sum
  rw [actualScoreSignedEigenvalue_sq_sum_eq_entry_sq_sum Q
    (actualScoreProjectedHermitianMatrix_isHermitian
      (nonAmplitudeEnvironmentTuple n r z) fixed x y w)] at *
  simpa only [Q, P, S, q] using hbudget

/-- The same aggregate projected-row energy bound applies to the exact-score
matrix in the Gaussian-polynomial decomposition. -/
theorem exactScoreProjectedHermitianMatrix_signedEigenvalue_sq_sum_le_of_projectedOuterRowEnergy
    {n r : ℕ} (hn : 0 < n) (z : InitializationCoordinate n r → ℝ)
    (fixed : FixedParameters n r) (x y : ℝ) (w : Fin r → ℝ)
    (hfrequency : ∀ j, |fixed.innerFrequency j| ≤ 1) :
    ∑ k, (exactScoreProjectedHermitianMatrix_isHermitian
        (nonAmplitudeEnvironmentTuple n r z)
        (innerKernelCompactifiedChord fixed x y) w).eigenvalues k ^ 2 ≤
      (n : ℝ)⁻¹ * ∑ l, (actualScoreProjectedOuterRow n r w z l) ^ 2 := by
  have hactual :=
    actualScoreProjectedHermitianMatrix_signedEigenvalue_sq_sum_le_of_projectedOuterRowEnergy
      hn z fixed x y w hfrequency
  have hmatrix := actualScoreProjectedHermitianMatrix_eq_exactScoreProjectedHermitianMatrix
    z fixed x y w
  simpa only [hmatrix] using hactual

/-- Full entry supplies the compact frequency support needed by the previous
uniform-energy reduction. -/
theorem
    exactScoreProjectedHermitianMatrix_signedEigenvalue_sq_sum_le_of_fullEntry_and_projectedOuterRowEnergy
    {n r : ℕ} (hn : 0 < n) (B A W H : ℝ)
    (z : InitializationCoordinate n r → ℝ)
    (hentry : z ∈ fullEntryEvent n r B A W H)
    (w : Fin r → ℝ) (x y : ℝ) :
    ∑ k, (exactScoreProjectedHermitianMatrix_isHermitian
        (nonAmplitudeEnvironmentTuple n r z)
        (innerKernelCompactifiedChord (decodeInitialization z).1 x y) w).eigenvalues k ^ 2 ≤
      (n : ℝ)⁻¹ * ∑ l, (actualScoreProjectedOuterRow n r w z l) ^ 2 := by
  have hfrequency : ∀ j, |(decodeInitialization z).1.innerFrequency j| ≤ 1 := by
    apply decodeInitialization_innerFrequency_abs_le_one_of_mem_allInnerFrequencyUnitEvent z
    exact basicEntryUniformSupportEvent_mem_allInnerFrequencyUnitEvent B A W z
      (fullEntryEvent_mem_basicEntryUniformSupportEvent B A W H z hentry)
  exact exactScoreProjectedHermitianMatrix_signedEigenvalue_sq_sum_le_of_projectedOuterRowEnergy
    hn z (decodeInitialization z).1 x y w hfrequency

end

#print axioms actualScoreProjectedHermitianMatrix_signedEigenvalue_sq_sum_le_of_projectedOuterRowEnergy
#print axioms exactScoreProjectedHermitianMatrix_signedEigenvalue_sq_sum_le_of_projectedOuterRowEnergy
#print axioms exactScoreProjectedHermitianMatrix_signedEigenvalue_sq_sum_le_of_fullEntry_and_projectedOuterRowEnergy

end MMNNTrain
