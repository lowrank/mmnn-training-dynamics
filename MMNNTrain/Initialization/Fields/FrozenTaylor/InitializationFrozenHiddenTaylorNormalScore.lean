import MMNNTrain.Initialization.Fields.FrozenTaylor.InitializationFrozenHiddenTaylorResidual

/-!
The scalar normal component of the frozen hidden-Taylor candidate score.
This is an algebraic identification of an explicitly integrable finite sum;
it makes no lower-bound or comparison claim for the exact nonlinear score.
-/

namespace MMNNTrain

open MeasureTheory

noncomputable section

/-- The normal outer-matrix component of the frozen candidate score against a
test function and a hidden-row covector. -/
def outerWeightMatrixEnvironmentFrozenHiddenTaylorNormalScore (n r M : ℕ)
    (e : OuterWeightMatrixEnvironment n r) (A N : Fin n → Fin r → ℝ)
    (target v : ℝ → ℝ) (u : Fin r → ℝ) : ℝ :=
  ∫ x,
    outerWeightMatrixEnvironmentFrozenHiddenTaylorResidual n r M e A target x * v x *
      ∑ k, outerWeightMatrixEnvironmentOutputAmplitude n r e k *
        outerWeightMatrixEnvironmentFrozenHiddenTaylorCosineFeature n r M e A k x *
          ∑ i, u i * N k i ∂normalizedIntervalMeasure

/-- If each frozen row integrand is integrable, the scalar normal candidate
score is exactly the named frozen normal response, hence the singleton normal-response action. -/
theorem outerWeightMatrixEnvironmentFrozenHiddenTaylorNormalScore_eq_response
    (n r M : ℕ) (e : OuterWeightMatrixEnvironment n r) (A N : Fin n → Fin r → ℝ)
    (target v : ℝ → ℝ) (u : Fin r → ℝ)
    (hintegrable : ∀ k : Fin n,
      Integrable
        (fun x ↦ outerWeightMatrixEnvironmentFrozenHiddenTaylorResidual n r M e A target x *
          v x * outerWeightMatrixEnvironmentFrozenHiddenTaylorCosineFeature n r M e A k x)
        normalizedIntervalMeasure) :
    outerWeightMatrixEnvironmentFrozenHiddenTaylorNormalScore n r M e A N target v u =
      outerWeightMatrixEnvironmentFrozenHiddenTaylorNormalResponse n r M e A N target v u := by
  unfold outerWeightMatrixEnvironmentFrozenHiddenTaylorNormalScore
    outerWeightMatrixEnvironmentFrozenHiddenTaylorNormalResponse
    outerWeightMatrixEnvironmentFrozenHiddenTaylorCoefficient
  rw [show (fun x ↦
      outerWeightMatrixEnvironmentFrozenHiddenTaylorResidual n r M e A target x * v x *
        ∑ k, outerWeightMatrixEnvironmentOutputAmplitude n r e k *
          outerWeightMatrixEnvironmentFrozenHiddenTaylorCosineFeature n r M e A k x *
            ∑ i, u i * N k i) =
      fun x ↦ ∑ k, (outerWeightMatrixEnvironmentOutputAmplitude n r e k *
        ∑ i, u i * N k i) *
        (outerWeightMatrixEnvironmentFrozenHiddenTaylorResidual n r M e A target x * v x *
          outerWeightMatrixEnvironmentFrozenHiddenTaylorCosineFeature n r M e A k x) by
        funext x
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro k _
        ring]
  rw [integral_finsetSum]
  · apply Finset.sum_congr rfl
    intro k _
    rw [integral_const_mul]
    ring
  · intro k _
    exact (hintegrable k).const_mul _

/-- The preceding score identity in the singleton normal-response carrier. -/
theorem outerWeightMatrixEnvironmentFrozenHiddenTaylorNormalScore_eq_action_apply
    (n r M : ℕ) (e : OuterWeightMatrixEnvironment n r) (A N : Fin n → Fin r → ℝ)
    (target v : ℝ → ℝ) (u : Fin r → ℝ)
    (hintegrable : ∀ k : Fin n,
      Integrable
        (fun x ↦ outerWeightMatrixEnvironmentFrozenHiddenTaylorResidual n r M e A target x *
          v x * outerWeightMatrixEnvironmentFrozenHiddenTaylorCosineFeature n r M e A k x)
        normalizedIntervalMeasure) :
    outerWeightMatrixEnvironmentFrozenHiddenTaylorNormalScore n r M e A N target v u =
      outerWeightMatrixNormalResponseAction n r 1
        (fun _ => outerWeightMatrixEnvironmentFrozenHiddenTaylorCoefficient n r M e A target v)
        (fun _ => u) N 0 := by
  rw [outerWeightMatrixEnvironmentFrozenHiddenTaylorNormalScore_eq_response
    n r M e A N target v u hintegrable]
  exact outerWeightMatrixEnvironmentFrozenHiddenTaylorNormalResponse_eq_action_apply
    n r M e A N target v u

end

end MMNNTrain
