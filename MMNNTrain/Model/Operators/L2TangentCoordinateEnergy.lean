import MMNNTrain.Model.Operators.L2TangentFeatures
import MMNNTrain.Model.Operators.L2TangentSpace
import MMNNTrain.Model.Calculus.PopulationTangentEnergy
import Mathlib.Tactic

/-!
Exact `L²` coordinate correlations for the finite MMNN tangent feature.
These lemmas connect the concrete Hilbert-space representation to the
already-proved four-block population gradient formulas, without asserting a
covariance lower bound.
-/

namespace MMNNTrain

open MeasureTheory

noncomputable section

/-- Pairing a concrete tangent-coordinate `L²` feature with the concrete
residual recovers its normalized integral correlation. -/
theorem inner_tangentCoordinateFeatureL2_residualL2_eq_integral
    {n r : ℕ} (fixed : FixedParameters n r)
    (parameters : TrainableParameters n r) {target : ℝ → ℝ}
    (htarget : Continuous target) (c : TangentCoordinate n r) :
    inner ℝ (tangentCoordinateFeatureL2 fixed parameters c)
      (residualL2 fixed parameters htarget) =
      ∫ x, residual fixed parameters target x *
        tangentCoordinateFeature fixed parameters c x
        ∂normalizedIntervalMeasure := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [tangentCoordinateFeatureL2_coeFn_ae fixed parameters c,
    residualL2_coeFn_ae fixed parameters htarget] with x hx hy
  rw [hx, hy, Real.inner_apply]
  ring

/-- Expanding a sum over the finite tangent-coordinate type recovers the
four named MMNN parameter blocks. -/
theorem sum_tangentCoordinate_expand {n r : ℕ} (f : TangentCoordinate n r → ℝ) :
    (∑ c, f c) =
      f .outputBias +
        ∑ k, f (.outputAmplitude k) +
        ∑ i, f (.hiddenBias i) +
        ∑ i, ∑ j, f (.hiddenWeight i j) := by
  let e := tangentCoordinateEquiv n r
  calc
    (∑ c, f c) = ∑ q, f (e.symm q) :=
      Fintype.sum_equiv e f (fun q => f (e.symm q)) fun c => by simp
    _ = f .outputBias +
        ∑ k, f (.outputAmplitude k) +
        ∑ i, f (.hiddenBias i) +
        ∑ i, ∑ j, f (.hiddenWeight i j) := by
      simp [e, tangentCoordinateEquiv, Fintype.sum_sum_type,
        Fintype.sum_prod_type]
      ac_rfl

/-- The sum of the squared `L²` coordinate correlations with the residual is
exactly the squared norm of the concrete four-block population gradient. -/
theorem sum_sq_inner_tangentCoordinateFeatureL2_residualL2_eq_trainableNormSq
    {n r : ℕ} (fixed : FixedParameters n r)
    (parameters : TrainableParameters n r) {target : ℝ → ℝ}
    (htarget : Continuous target) :
    (∑ c, (inner ℝ (tangentCoordinateFeatureL2 fixed parameters c)
      (residualL2 fixed parameters htarget)) ^ 2) =
      trainableNormSq (populationGradient fixed parameters target) := by
  rw [sum_tangentCoordinate_expand]
  rw [trainableNormSq_populationGradient_eq_coordinate_integral_squares]
  simp_rw [inner_tangentCoordinateFeatureL2_residualL2_eq_integral
    fixed parameters htarget]
  rfl

end

end MMNNTrain
