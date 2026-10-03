import MMNNTrain.Model.Operators.OuterCovarianceLowerPerturbation
import MMNNTrain.Model.Operators.OuterCovariancePL

/-!
The deterministic composition of the outer-feature covariance perturbation
transfer with the population-gradient PL bridge.  It applies a reference
covariance ridge and uniform `L²` feature closeness at the actual residual;
it makes no random, empirical, Hessian, or dynamics assertion.
-/

namespace MMNNTrain

open MeasureTheory

noncomputable section

/-- A reference output-covariance ridge and uniform outer-feature `L²`
closeness give the concrete population-gradient PL inequality at the actual
residual.  The ridge loss is exactly `2 * ε`, and the factor `2` comes from
the convention `populationLoss = ‖residual‖² / 2`. -/
theorem populationGradient_pl_of_normalizedOutputFeatureCovariance_lower_and_outerFeatureL2_close
    {n r : ℕ} (fixed : FixedParameters n r)
    (parameters₀ parameters₁ : TrainableParameters n r) {target : ℝ → ℝ}
    (htarget : Continuous target) (κ ε : ℝ) (hε : 0 ≤ ε) (hn : n ≠ 0)
    (hlower : ∀ f : Lp ℝ 2 normalizedIntervalMeasure,
      κ * ‖f‖ ^ 2 ≤
        inner ℝ (normalizedOutputFeatureCovariance fixed parameters₀ f) f)
    (hclose : ∀ k, ‖outerFeatureL2 fixed parameters₀ k -
      outerFeatureL2 fixed parameters₁ k‖ ≤ ε) :
    (n : ℝ) * (2 * (κ - 2 * ε)) * populationLoss fixed parameters₁ target ≤
      trainableNormSq (populationGradient fixed parameters₁ target) := by
  apply populationGradient_pl_of_normalizedOutputFeatureCovariance_energy_lower
    fixed parameters₁ htarget (2 * (κ - 2 * ε)) hn
  have hquadratic :=
    normalizedOutputFeatureCovariance_quadratic_lower_of_outerFeatureL2_close
      hn fixed parameters₀ parameters₁ κ ε hε hlower hclose
      (residualL2 fixed parameters₁ htarget)
  rw [← real_inner_self_eq_norm_sq,
    residualL2_inner_self_eq_two_populationLoss fixed parameters₁ htarget] at hquadratic
  calc
    2 * (κ - 2 * ε) * populationLoss fixed parameters₁ target =
        (κ - 2 * ε) * (2 * populationLoss fixed parameters₁ target) := by ring
    _ ≤ _ := hquadratic

end

end MMNNTrain
