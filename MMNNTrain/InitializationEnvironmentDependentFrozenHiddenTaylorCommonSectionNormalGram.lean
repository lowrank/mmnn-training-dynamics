import MMNNTrain.InitializationEnvironmentDependentFrozenHiddenTaylorCommonSectionRankOne

/-!
The viable covariance factorization for a replicated source section.

When all five sections coincide, the coefficient Gram is rank one, but its
Hadamard product with the normal-coordinate Gram is a scalar multiple of that
normal Gram.  Thus the source-specific determinant problem is a scalar
coefficient-energy floor times a normal-coordinate volume floor.
-/

namespace MMNNTrain

open scoped Matrix

noncomputable section

/-- The scalar squared coefficient energy for a replicated five-section
family. -/
def initializationEnvironmentDependentFrozenCommonSectionCoefficientEnergy
    (n r M : ℕ) (target : ℝ → ℝ)
    (v : OuterWeightMatrixEnvironment n r → Fin 5 → ℝ → ℝ)
    (ep : OuterWeightMatrixEnvironment n r × (Fin n → Fin r → ℝ)) : ℝ :=
  ∑ k, outerWeightMatrixEnvironmentDependentFrozenHiddenTaylorCoefficient n r M 5 ep.1 ep.2
    target v 0 k ^ 2

/-- The common coefficient energy is nonnegative. -/
theorem initializationEnvironmentDependentFrozenCommonSectionCoefficientEnergy_nonneg
    (n r M : ℕ) (target : ℝ → ℝ)
    (v : OuterWeightMatrixEnvironment n r → Fin 5 → ℝ → ℝ)
    (ep : OuterWeightMatrixEnvironment n r × (Fin n → Fin r → ℝ)) :
    0 ≤ initializationEnvironmentDependentFrozenCommonSectionCoefficientEnergy
      n r M target v ep := by
  unfold initializationEnvironmentDependentFrozenCommonSectionCoefficientEnergy
  exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- Every entry of the coefficient Gram is the same scalar energy when the
five source sections agree. -/
theorem initializationEnvironmentDependentFrozenCandidateCoefficientGram_apply_eq_commonEnergy
    (n r M : ℕ) (target : ℝ → ℝ)
    (v : OuterWeightMatrixEnvironment n r → Fin 5 → ℝ → ℝ)
    (hsections : ∀ e i j, v e i = v e j)
    (ep : OuterWeightMatrixEnvironment n r × (Fin n → Fin r → ℝ)) (i j : Fin 5) :
    (initializationEnvironmentDependentFrozenCandidateCoefficientGram n r M target v ep) i j =
      initializationEnvironmentDependentFrozenCommonSectionCoefficientEnergy n r M target v ep := by
  simp only [initializationEnvironmentDependentFrozenCandidateCoefficientGram,
    initializationEnvironmentDependentFrozenCommonSectionCoefficientEnergy,
    outerWeightMatrixEnvironmentDependentFrozenHiddenTaylorCoefficient]
  apply Finset.sum_congr rfl
  intro k _
  rw [hsections ep.1 i 0, hsections ep.1 j 0]
  ring

/-- For a replicated family, the literal covariance is the outer variance
times the scalar coefficient energy times the normal-coordinate Gram. -/
theorem envFrozenCandidateCovariance_eq_commonEnergy_normalGram
    (n r M : ℕ) (target : ℝ → ℝ)
    (v : OuterWeightMatrixEnvironment n r → Fin 5 → ℝ → ℝ)
    (u : Fin 5 → Fin r → ℝ) (hsections : ∀ e i j, v e i = v e j)
    (ep : OuterWeightMatrixEnvironment n r × (Fin n → Fin r → ℝ)) :
    initializationEnvironmentDependentFrozenCandidateCovarianceMatrix n r M target v u ep =
      ((outerWeightVariance r : ℝ) *
        initializationEnvironmentDependentFrozenCommonSectionCoefficientEnergy
          n r M target v ep) •
        Matrix.gram ℝ
          (initializationEnvironmentDependentFrozenCandidateNormalCovectors n r M u ep) := by
  rw [initializationEnvironmentDependentFrozenCandidateCovarianceMatrix_eq_smul_hadamard]
  ext i j
  simp only [Matrix.hadamard_apply, Pi.smul_apply, smul_eq_mul]
  rw [initializationEnvironmentDependentFrozenCandidateCoefficientGram_apply_eq_commonEnergy
    n r M target v hsections ep i j]
  ring

/-- The covariance determinant factorizes into the fifth power of the scalar
coefficient energy factor and the normal-coordinate Gram determinant. -/
theorem envFrozenCandidateCovariance_det_eq_commonEnergy_normalGram
    (n r M : ℕ) (target : ℝ → ℝ)
    (v : OuterWeightMatrixEnvironment n r → Fin 5 → ℝ → ℝ)
    (u : Fin 5 → Fin r → ℝ) (hsections : ∀ e i j, v e i = v e j)
    (ep : OuterWeightMatrixEnvironment n r × (Fin n → Fin r → ℝ)) :
    (initializationEnvironmentDependentFrozenCandidateCovarianceMatrix n r M target v u ep).det =
      ((outerWeightVariance r : ℝ) *
        initializationEnvironmentDependentFrozenCommonSectionCoefficientEnergy
          n r M target v ep) ^ 5 *
        (Matrix.gram ℝ
          (initializationEnvironmentDependentFrozenCandidateNormalCovectors n r M u ep)).det := by
  rw [envFrozenCandidateCovariance_eq_commonEnergy_normalGram n r M target v u hsections ep]
  simpa only [Fintype.card_fin] using
    (Matrix.det_smul
      (Matrix.gram ℝ
        (initializationEnvironmentDependentFrozenCandidateNormalCovectors n r M u ep))
      ((outerWeightVariance r : ℝ) *
        initializationEnvironmentDependentFrozenCommonSectionCoefficientEnergy n r M target v ep))

/-- A normal-coordinate Gram determinant floor transfers directly to the
literal covariance once the five sections are replicated. -/
theorem envFrozenCandidateCovariance_det_lower_of_commonEnergy
    (n r M : ℕ) (target : ℝ → ℝ)
    (v : OuterWeightMatrixEnvironment n r → Fin 5 → ℝ → ℝ)
    (u : Fin 5 → Fin r → ℝ) (hsections : ∀ e i j, v e i = v e j)
    (ep : OuterWeightMatrixEnvironment n r × (Fin n → Fin r → ℝ)) {gamma : ℝ}
    (hnormal : gamma ≤
      (Matrix.gram ℝ
        (initializationEnvironmentDependentFrozenCandidateNormalCovectors n r M u ep)).det) :
    ((outerWeightVariance r : ℝ) *
      initializationEnvironmentDependentFrozenCommonSectionCoefficientEnergy
        n r M target v ep) ^ 5 * gamma ≤
      (initializationEnvironmentDependentFrozenCandidateCovarianceMatrix
        n r M target v u ep).det := by
  rw [envFrozenCandidateCovariance_det_eq_commonEnergy_normalGram n r M target v u hsections ep]
  apply mul_le_mul_of_nonneg_left hnormal
  apply pow_nonneg
  exact mul_nonneg (by positivity)
    (initializationEnvironmentDependentFrozenCommonSectionCoefficientEnergy_nonneg
      n r M target v ep)

end

end MMNNTrain
