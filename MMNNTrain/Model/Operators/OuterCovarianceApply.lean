import MMNNTrain.Model.Operators.OuterEmpiricalCovariance
import MMNNTrain.Model.Operators.OuterFeatureL2

/-!
The explicit finite-sum action of the fixed MMNN output-feature covariance.
This is an exact representation result only, without a ridge or spectral
lower-bound assertion.
-/

namespace MMNNTrain

open MeasureTheory

noncomputable section

/-- The normalized output-feature covariance applies by taking all
output-feature `L²` correlations and synthesizing their finite rank-one sum. -/
theorem normalizedOutputFeatureCovariance_apply {n r : ℕ}
    (fixed : FixedParameters n r) (parameters : TrainableParameters n r)
    (f : Lp ℝ 2 normalizedIntervalMeasure) :
    normalizedOutputFeatureCovariance fixed parameters f =
      (n : ℝ)⁻¹ • ∑ k,
        (inner ℝ
          (tangentCoordinateFeatureL2 fixed parameters (.outputAmplitude k)) f) •
          tangentCoordinateFeatureL2 fixed parameters (.outputAmplitude k) := by
  simp [normalizedOutputFeatureCovariance, finiteRankL2EnergyOperator, one_div]

/-- The same covariance action written with the direct `outerFeatureL2`
representatives. -/
theorem normalizedOutputFeatureCovariance_apply_eq_outerFeatureL2 {n r : ℕ}
    (fixed : FixedParameters n r) (parameters : TrainableParameters n r)
    (f : Lp ℝ 2 normalizedIntervalMeasure) :
    normalizedOutputFeatureCovariance fixed parameters f =
      (n : ℝ)⁻¹ • ∑ k,
        (inner ℝ (outerFeatureL2 fixed parameters k) f) •
          outerFeatureL2 fixed parameters k := by
  rw [normalizedOutputFeatureCovariance_apply]
  simp_rw [← outerFeatureL2_eq_tangentCoordinateFeatureL2_outputAmplitude fixed parameters]

end

end MMNNTrain
