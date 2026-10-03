import MMNNTrain.Initialization.Fields.FrozenTaylor.InitializationFrozenHiddenTaylorNormalScore
import MMNNTrain.Initialization.Fields.FrozenTaylor.InitializationFrozenHiddenTaylorResidualIntegrable

/-!
Continuous target and test functions make every frozen normal-score row
integrable, so the algebraic frozen score identities apply without a separate
integrability hypothesis.  This does not compare the frozen score with the
actual nonlinear score.
-/

namespace MMNNTrain

open MeasureTheory

noncomputable section

/-- With continuous target and test section, the frozen normal candidate score
is the named frozen normal response. -/
theorem outerWeightMatrixEnvironmentFrozenHiddenTaylorNormalScore_eq_response_of_continuous
    (n r M : ℕ) (e : OuterWeightMatrixEnvironment n r) (A N : Fin n → Fin r → ℝ)
    {target v : ℝ → ℝ} (htarget : Continuous target) (hv : Continuous v) (u : Fin r → ℝ) :
    outerWeightMatrixEnvironmentFrozenHiddenTaylorNormalScore n r M e A N target v u =
      outerWeightMatrixEnvironmentFrozenHiddenTaylorNormalResponse n r M e A N target v u := by
  apply outerWeightMatrixEnvironmentFrozenHiddenTaylorNormalScore_eq_response
  intro k
  exact integrable_outerWeightMatrixEnvironmentFrozenHiddenTaylorCoefficientIntegrand
    n r M e A htarget hv k

/-- With continuous target and test section, the frozen normal candidate score
is the singleton frozen normal-response action. -/
theorem outerWeightMatrixEnvironmentFrozenHiddenTaylorNormalScore_eq_action_apply_of_continuous
    (n r M : ℕ) (e : OuterWeightMatrixEnvironment n r) (A N : Fin n → Fin r → ℝ)
    {target v : ℝ → ℝ} (htarget : Continuous target) (hv : Continuous v) (u : Fin r → ℝ) :
    outerWeightMatrixEnvironmentFrozenHiddenTaylorNormalScore n r M e A N target v u =
      outerWeightMatrixNormalResponseAction n r 1
        (fun _ ↦ outerWeightMatrixEnvironmentFrozenHiddenTaylorCoefficient n r M e A target v)
        (fun _ ↦ u) N 0 := by
  apply outerWeightMatrixEnvironmentFrozenHiddenTaylorNormalScore_eq_action_apply
  intro k
  exact integrable_outerWeightMatrixEnvironmentFrozenHiddenTaylorCoefficientIntegrand
    n r M e A htarget hv k

end

end MMNNTrain
