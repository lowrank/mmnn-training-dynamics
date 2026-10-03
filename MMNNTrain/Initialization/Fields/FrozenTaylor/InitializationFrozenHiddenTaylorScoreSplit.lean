import MMNNTrain.Initialization.Fields.FrozenTaylor.InitializationFrozenHiddenTaylorNormalScore

/-!
Exact scalar splitting of a frozen hidden-Taylor candidate score into its
chosen tangential and normal outer-matrix responses.  The phase and residual
remain frozen at the full matrix; this is not an actual-score comparison.
-/

namespace MMNNTrain

open MeasureTheory

noncomputable section

/-- The full scalar frozen hidden-Taylor candidate score: the frozen response
integral evaluated against the same outer matrix that carries its phase. -/
def outerWeightMatrixEnvironmentFrozenHiddenTaylorScore (n r M : ℕ)
    (e : OuterWeightMatrixEnvironment n r) (A : Fin n → Fin r → ℝ)
    (target v : ℝ → ℝ) (u : Fin r → ℝ) : ℝ :=
  outerWeightMatrixEnvironmentFrozenHiddenTaylorNormalScore n r M e A A target v u

/-- The chosen tangential component of a scalar frozen score, with phase and
residual still frozen at `A`. -/
def outerWeightMatrixEnvironmentFrozenHiddenTaylorTangentialScore (n r M : ℕ)
    (e : OuterWeightMatrixEnvironment n r) (A P : Fin n → Fin r → ℝ)
    (target v : ℝ → ℝ) (u : Fin r → ℝ) : ℝ :=
  outerWeightMatrixEnvironmentFrozenHiddenTaylorNormalScore n r M e A P target v u

/-- A pointwise decomposition of the outer matrix gives the exact scalar
split of the frozen candidate score.  The displayed integrability hypothesis
is sufficient to exchange the finite row sum and source integral in each
component. -/
theorem outerWeightMatrixEnvironmentFrozenHiddenTaylorScore_eq_tangential_add_normal
    (n r M : ℕ) (e : OuterWeightMatrixEnvironment n r) (A P N : Fin n → Fin r → ℝ)
    (target v : ℝ → ℝ) (u : Fin r → ℝ)
    (hsplit : ∀ k i, A k i = P k i + N k i)
    (hintegrable : ∀ k : Fin n,
      Integrable
        (fun x ↦ outerWeightMatrixEnvironmentFrozenHiddenTaylorResidual n r M e A target x *
          v x * outerWeightMatrixEnvironmentFrozenHiddenTaylorCosineFeature n r M e A k x)
        normalizedIntervalMeasure) :
    outerWeightMatrixEnvironmentFrozenHiddenTaylorScore n r M e A target v u =
      outerWeightMatrixEnvironmentFrozenHiddenTaylorTangentialScore n r M e A P target v u +
        outerWeightMatrixEnvironmentFrozenHiddenTaylorNormalScore n r M e A N target v u := by
  unfold outerWeightMatrixEnvironmentFrozenHiddenTaylorScore
    outerWeightMatrixEnvironmentFrozenHiddenTaylorTangentialScore
  rw [outerWeightMatrixEnvironmentFrozenHiddenTaylorNormalScore_eq_response
    n r M e A A target v u hintegrable,
    outerWeightMatrixEnvironmentFrozenHiddenTaylorNormalScore_eq_response
      n r M e A P target v u hintegrable,
    outerWeightMatrixEnvironmentFrozenHiddenTaylorNormalScore_eq_response
      n r M e A N target v u hintegrable]
  unfold outerWeightMatrixEnvironmentFrozenHiddenTaylorNormalResponse
  calc
    ∑ k, outerWeightMatrixEnvironmentFrozenHiddenTaylorCoefficient n r M e A target v k *
        ∑ i, u i * A k i =
      ∑ k, outerWeightMatrixEnvironmentFrozenHiddenTaylorCoefficient n r M e A target v k *
        (∑ i, u i * P k i + ∑ i, u i * N k i) := by
      apply Finset.sum_congr rfl
      intro k _
      congr 1
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i _
      rw [hsplit k i]
      ring
    _ = ∑ k, ((outerWeightMatrixEnvironmentFrozenHiddenTaylorCoefficient n r M e A target v k *
        ∑ i, u i * P k i) +
        (outerWeightMatrixEnvironmentFrozenHiddenTaylorCoefficient n r M e A target v k *
          ∑ i, u i * N k i)) := by
      apply Finset.sum_congr rfl
      intro k _
      ring
    _ = _ := Finset.sum_add_distrib

end

end MMNNTrain
