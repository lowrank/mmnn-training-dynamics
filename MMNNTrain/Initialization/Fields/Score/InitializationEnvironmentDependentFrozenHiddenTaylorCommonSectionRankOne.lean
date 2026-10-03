import MMNNTrain.Initialization.Fields.Score.InitializationEnvironmentDependentCompactifiedChordSection
import MMNNTrain.Initialization.Fields.Score.InitializationEnvironmentDependentFrozenHiddenTaylorSchurMargin

/-!
The coefficient-Gram obstruction for a replicated five-section family.

The compactified chord family supplies the same source section to each of the
five selected output coordinates.  Its coefficient Gram therefore has equal
rows and cannot supply the positive five-by-five determinant used by the
generic Schur certificate.
-/

namespace MMNNTrain

open scoped Matrix

noncomputable section

/-- If all five selected source sections agree at every exposed environment,
then the corresponding coefficient-Gram rows agree. -/
theorem initializationEnvironmentDependentFrozenCandidateCoefficientGram_row_eq_of_sections_eq
    (n r M : ℕ) (target : ℝ → ℝ)
    (v : OuterWeightMatrixEnvironment n r → Fin 5 → ℝ → ℝ)
    (hsections : ∀ e i j, v e i = v e j)
    (ep : OuterWeightMatrixEnvironment n r × (Fin n → Fin r → ℝ)) (i j : Fin 5) :
    (initializationEnvironmentDependentFrozenCandidateCoefficientGram n r M target v ep) i =
      (initializationEnvironmentDependentFrozenCandidateCoefficientGram n r M target v ep) j := by
  funext l
  simp only [initializationEnvironmentDependentFrozenCandidateCoefficientGram,
    outerWeightMatrixEnvironmentDependentFrozenHiddenTaylorCoefficient]
  apply Finset.sum_congr rfl
  intro k _
  rw [hsections ep.1 i j]

/-- A replicated five-section family has a singular coefficient Gram. -/
theorem initializationEnvironmentDependentFrozenCandidateCoefficientGram_det_eq_zero_of_sections_eq
    (n r M : ℕ) (target : ℝ → ℝ)
    (v : OuterWeightMatrixEnvironment n r → Fin 5 → ℝ → ℝ)
    (hsections : ∀ e i j, v e i = v e j)
    (ep : OuterWeightMatrixEnvironment n r × (Fin n → Fin r → ℝ)) :
    (initializationEnvironmentDependentFrozenCandidateCoefficientGram n r M target v ep).det =
      0 := by
  apply Matrix.det_zero_of_row_eq (show (0 : Fin 5) ≠ 1 by decide)
  exact initializationEnvironmentDependentFrozenCandidateCoefficientGram_row_eq_of_sections_eq
    n r M target v hsections ep 0 1

/-- In particular, the literal five-copy compactified chord family has a
zero coefficient-Gram determinant at every environment and phase. -/
theorem initializationEnvironmentDependentCompactifiedChordCoefficientGram_det_eq_zero
    (n r M : ℕ) (target : ℝ → ℝ) (x y : ℝ)
    (ep : OuterWeightMatrixEnvironment n r × (Fin n → Fin r → ℝ)) :
    (initializationEnvironmentDependentFrozenCandidateCoefficientGram n r M target
      (outerWeightMatrixEnvironmentCompactifiedChordSectionFamily n r 5 x y) ep).det = 0 := by
  apply initializationEnvironmentDependentFrozenCandidateCoefficientGram_det_eq_zero_of_sections_eq
    n r M target (outerWeightMatrixEnvironmentCompactifiedChordSectionFamily n r 5 x y)
  intro e i j
  rfl

end

end MMNNTrain
