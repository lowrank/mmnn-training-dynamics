import MMNNTrain.Initialization.Fields.Score.InitializationEnvironmentDependentFrozenHiddenTaylorConditionalLaw

/-!
The scalar coefficient energy of a replicated environment-selected frozen
section.  This foundational definition is independent of the later
rank-one covariance and eigenfamily interfaces.
-/

namespace MMNNTrain

noncomputable section

/-- The scalar squared coefficient energy for a replicated five-section family. -/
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
    0 ≤
      initializationEnvironmentDependentFrozenCommonSectionCoefficientEnergy n r M target v ep := by
  unfold initializationEnvironmentDependentFrozenCommonSectionCoefficientEnergy
  exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- The common coefficient energy is measurable in the exposed outer-weight environment and
hidden-Taylor phase. -/
theorem measurable_initializationEnvironmentDependentFrozenCommonSectionCoefficientEnergy
    (n r M : ℕ) {target : ℝ → ℝ}
    (v : OuterWeightMatrixEnvironment n r → Fin 5 → ℝ → ℝ)
    (htarget : Continuous target)
    (hvmeas : ∀ j,
      Measurable (fun ex : OuterWeightMatrixEnvironment n r × ℝ ↦ v ex.1 j ex.2)) :
    Measurable (fun ep : OuterWeightMatrixEnvironment n r × (Fin n → Fin r → ℝ) ↦
      initializationEnvironmentDependentFrozenCommonSectionCoefficientEnergy
        n r M target v ep) := by
  unfold initializationEnvironmentDependentFrozenCommonSectionCoefficientEnergy
  apply Finset.measurable_sum
  intro k _
  have hcoefficient := measurable_outerWeightMatrixEnvironmentDependentFrozenHiddenTaylorCoefficient
    n r M 5 v htarget hvmeas 0 k
  convert hcoefficient.mul hcoefficient using 1
  funext ep
  simp only [Pi.mul_apply, pow_two]

end

end MMNNTrain
