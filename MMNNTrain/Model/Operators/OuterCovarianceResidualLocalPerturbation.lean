import MMNNTrain.Model.Operators.OuterCovariancePerturbationPL

/-!
Pointwise transport of an output-covariance lower bound at the actual
residual.  Finite-rank output covariance is not coercive on all of ambient
`L²`, so these PL handoffs deliberately require a lower bound only at the
current residual.
-/

namespace MMNNTrain

open MeasureTheory

noncomputable section

/-- A covariance lower bound at the current residual transfers through an
operator-norm covariance perturbation to the concrete population-gradient PL
inequality.  This does not assert a lower form away from that residual. -/
theorem populationGradient_pl_of_localOutputCovariance_lower_and_opNorm_sub_le
    {n r : ℕ} (fixed : FixedParameters n r)
    (center parameters : TrainableParameters n r) {target : ℝ → ℝ}
    (htarget : Continuous target) (κ ε : ℝ) (hn : n ≠ 0)
    (hlower : κ * ‖residualL2 fixed parameters htarget‖ ^ 2 ≤
      inner ℝ (normalizedOutputFeatureCovariance fixed center
        (residualL2 fixed parameters htarget)) (residualL2 fixed parameters htarget))
    (hperturb : ‖normalizedOutputFeatureCovariance fixed center -
      normalizedOutputFeatureCovariance fixed parameters‖ ≤ ε) :
    (n : ℝ) * (2 * (κ - ε)) * populationLoss fixed parameters target ≤
      trainableNormSq (populationGradient fixed parameters target) := by
  apply populationGradient_pl_of_normalizedOutputFeatureCovariance_energy_lower
    fixed parameters htarget (2 * (κ - ε)) hn
  have hlocal :
      (κ - ε) * ‖residualL2 fixed parameters htarget‖ ^ 2 ≤
        inner ℝ (normalizedOutputFeatureCovariance fixed parameters
          (residualL2 fixed parameters htarget)) (residualL2 fixed parameters htarget) :=
    quadratic_lower_at_vector_sub_opNorm
      (normalizedOutputFeatureCovariance fixed center)
      (normalizedOutputFeatureCovariance fixed parameters) κ ε
      (residualL2 fixed parameters htarget) hlower hperturb
  rw [← real_inner_self_eq_norm_sq,
    residualL2_inner_self_eq_two_populationLoss fixed parameters htarget] at hlocal
  calc
    2 * (κ - ε) * populationLoss fixed parameters target =
        (κ - ε) * (2 * populationLoss fixed parameters target) := by ring
    _ ≤ _ := hlocal

/-- Uniform outer-feature `L²` closeness gives the preceding local PL
handoff with the exact covariance loss `2 * ε`. -/
theorem populationGradient_pl_of_localOutputCovariance_lower_and_outerFeatureL2_close
    {n r : ℕ} (fixed : FixedParameters n r)
    (center parameters : TrainableParameters n r) {target : ℝ → ℝ}
    (htarget : Continuous target) (κ ε : ℝ) (hε : 0 ≤ ε) (hn : n ≠ 0)
    (hlower : κ * ‖residualL2 fixed parameters htarget‖ ^ 2 ≤
      inner ℝ (normalizedOutputFeatureCovariance fixed center
        (residualL2 fixed parameters htarget)) (residualL2 fixed parameters htarget))
    (hclose : ∀ k, ‖outerFeatureL2 fixed center k -
      outerFeatureL2 fixed parameters k‖ ≤ ε) :
    (n : ℝ) * (2 * (κ - 2 * ε)) * populationLoss fixed parameters target ≤
      trainableNormSq (populationGradient fixed parameters target) := by
  apply populationGradient_pl_of_localOutputCovariance_lower_and_opNorm_sub_le
    fixed center parameters htarget κ (2 * ε) hn hlower
  exact opNorm_normalizedOutputFeatureCovariance_sub_le hn fixed center parameters ε hε hclose

end

end MMNNTrain
