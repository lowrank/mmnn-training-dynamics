import MMNNTrain.FiniteFiveDiagonalMinorGram
import MMNNTrain.InitializationPointKernelFiberRowContinuity

/-!
# Sparse outer rows reduce the point-score witness to five scalar integrals

Selected columns of the literal linearization are diagonal when the matching
outer-weight rows have no cross-coordinate weights. Thus five nonzero scalar
coefficients suffice for a nonsingular point-score Gram and a positive exact
truncated fiber mean.
-/

namespace MMNNTrain

open MeasureTheory ProbabilityTheory

noncomputable section

/-- A zero selected outer-weight coordinate kills the corresponding literal
fixed-fiber point-score linear coefficient. -/
theorem outerFeatureMatrixFiberPointScoreLinearCoefficient_eq_zero_of_weight_zero
    {n r : ℕ}
    (e : (Finset.univ \ initializationOuterFeatureCoordinates n r :
      Finset (InitializationCoordinate n r)) → ℝ)
    (target : ℝ → ℝ) (fixed : FixedParameters n r) (x : ℝ)
    (i : Fin r) (k : Fin n) (p : ℝ × (Fin r → ℝ))
    (hzero : p.2 i = 0) :
    outerFeatureMatrixFiberInitialHiddenKickPointScoreLinearCoefficient
      e target fixed x i k p = 0 := by
  unfold outerFeatureMatrixFiberInitialHiddenKickPointScoreLinearCoefficient
    initialHiddenKickScoreLinearCoefficient
  have hweight : initialOuterWeightFromEnvironment
      (nonAmplitudeEnvironmentTuple n r
        (outerFeatureMatrixReassembly n r e (outerFeatureMatrixConstantRows p))) k i = 0 := by
    change p.2 i = 0
    exact hzero
  simp [initialHiddenResponseFeature, hweight]

/-- Sparse selected outer rows with five nonzero diagonal coefficients give
a positive determinant of the full untruncated point-score row Gram. -/
theorem det_pos_outerFeatureMatrixFiberPointScoreRowGram_of_sparseMinor
    {n r : ℕ}
    (e : (Finset.univ \ initializationOuterFeatureCoordinates n r :
      Finset (InitializationCoordinate n r)) → ℝ)
    (target : ℝ → ℝ) (fixed : FixedParameters n r)
    (x : Fin 5 → ℝ) (a : Fin 5 → Fin r)
    (rows : Fin n → ℝ × (Fin r → ℝ)) (s : Fin 5 → Fin n)
    (hsparse : ∀ i j, i ≠ j → (rows (s j)).2 (a i) = 0)
    (hnonzero : ∀ i,
      outerFeatureMatrixFiberInitialHiddenKickPointScoreLinearCoefficient
        e target fixed (x i) (a i) (s i) (rows (s i)) ≠ 0)
    (hn : n ≠ 0) :
    0 < (outerFeatureMatrixFiberInitialHiddenKickPointScoreLinearizationRowGram
      e target fixed x a rows).det := by
  let M := outerFeatureMatrixFiberInitialHiddenKickPointScoreLinearizationMatrix
    e target fixed x a rows
  let d : Fin 5 → ℝ := fun i ↦ M i (s i)
  have hdiag (i j : Fin 5) : M i (s j) = if i = j then d i else 0 := by
    by_cases hij : i = j
    · subst j
      simp [d]
    · simp only [hij, ↓reduceIte]
      change (Real.sqrt (n : ℝ))⁻¹ *
        outerFeatureMatrixFiberInitialHiddenKickPointScoreLinearCoefficient
          e target fixed (x i) (a i) (s j) (rows (s j)) = 0
      rw [outerFeatureMatrixFiberPointScoreLinearCoefficient_eq_zero_of_weight_zero
        e target fixed (x i) (a i) (s j) (rows (s j)) (hsparse i j hij)]
      ring
  have hd (i : Fin 5) : d i ≠ 0 := by
    dsimp only [d, M, outerFeatureMatrixFiberInitialHiddenKickPointScoreLinearizationMatrix]
    exact mul_ne_zero (inv_ne_zero (Real.sqrt_ne_zero'.mpr (by exact_mod_cast Nat.pos_of_ne_zero hn)))
      (hnonzero i)
  simpa only [outerFeatureMatrixFiberInitialHiddenKickPointScoreLinearizationRowGram]
    using det_pos_self_mul_transpose_of_diagonal_minor M s d hdiag hd

/-- The same sparse five-column certificate gives a positive determinant
for the exact truncated fiber mean when the witnessing array is interior. -/
theorem det_pos_outerFeatureMatrixFiberPointScoreTruncatedMeanMatrix_of_sparseMinor
    {n r : ℕ} (hn : n ≠ 0) (hr : r ≠ 0)
    (e : (Finset.univ \ initializationOuterFeatureCoordinates n r :
      Finset (InitializationCoordinate n r)) → ℝ)
    (target : ℝ → ℝ) (htarget : Continuous target)
    (fixed : FixedParameters n r) (x : Fin 5 → ℝ) (a : Fin 5 → Fin r)
    (R W : ℝ)
    (hresidual : ∀ y, |outerFeatureMatrixFiberInitialResidualOffset e target y| ≤ R)
    (hW : 0 ≤ W) (rows₀ : Fin n → ℝ × (Fin r → ℝ))
    (hphase : ∀ k, (rows₀ k).1 ∈ Set.Ioo (-Real.pi) Real.pi)
    (hstrict : ∀ k i, |(rows₀ k).2 i| < W)
    (s : Fin 5 → Fin n)
    (hsparse : ∀ i j, i ≠ j → (rows₀ (s j)).2 (a i) = 0)
    (hnonzero : ∀ i,
      outerFeatureMatrixFiberInitialHiddenKickPointScoreLinearCoefficient
        e target fixed (x i) (a i) (s i) (rows₀ (s i)) ≠ 0) :
    0 < (outerFeatureMatrixFiberPointScoreTruncatedMeanMatrix
      e target fixed x a W).det :=
  det_pos_outerFeatureMatrixFiberPointScoreTruncatedMeanMatrix_of_interiorRow
    hn hr e target htarget fixed x a R W hresidual hW rows₀ hphase hstrict
      (det_pos_outerFeatureMatrixFiberPointScoreRowGram_of_sparseMinor
        e target fixed x a rows₀ s hsparse hnonzero hn)

#print axioms outerFeatureMatrixFiberPointScoreLinearCoefficient_eq_zero_of_weight_zero
#print axioms det_pos_outerFeatureMatrixFiberPointScoreRowGram_of_sparseMinor
#print axioms det_pos_outerFeatureMatrixFiberPointScoreTruncatedMeanMatrix_of_sparseMinor

end

end MMNNTrain
