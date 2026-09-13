import MMNNTrain.L2TangentFeatures
import Mathlib.Analysis.InnerProductSpace.GramMatrix

/-!
The finite Gram matrix of the concrete MMNN tangent-coordinate functions in
the normalized source `L²` space.  This is a deterministic covariance object:
positive semidefiniteness is automatic, while any quantitative lower spectral
bound remains a separate analytic question.
-/

namespace MMNNTrain

open MeasureTheory

noncomputable section

/-- The `L²` Gram matrix of the finite family of scalar MMNN tangent
coordinates. -/
def l2TangentGram {n r : ℕ} (fixed : FixedParameters n r)
    (parameters : TrainableParameters n r) :
    Matrix (TangentCoordinate n r) (TangentCoordinate n r) ℝ :=
  Matrix.gram ℝ (tangentCoordinateFeatureL2 fixed parameters)

/-- The concrete tangent-coordinate `L²` Gram matrix is positive
semidefinite. -/
theorem l2TangentGram_posSemidef {n r : ℕ} (fixed : FixedParameters n r)
    (parameters : TrainableParameters n r) :
    Matrix.PosSemidef (l2TangentGram fixed parameters) :=
  Matrix.posSemidef_gram ℝ (tangentCoordinateFeatureL2 fixed parameters)

/-- Each entry of the tangent-coordinate Gram matrix is the normalized
integral of the corresponding pointwise coordinate-feature product. -/
theorem l2TangentGram_apply {n r : ℕ} (fixed : FixedParameters n r)
    (parameters : TrainableParameters n r) (c d : TangentCoordinate n r) :
    l2TangentGram fixed parameters c d =
      ∫ x, tangentCoordinateFeature fixed parameters c x *
        tangentCoordinateFeature fixed parameters d x
        ∂normalizedIntervalMeasure := by
  rw [l2TangentGram, Matrix.gram_apply, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [tangentCoordinateFeatureL2_coeFn_ae fixed parameters c,
    tangentCoordinateFeatureL2_coeFn_ae fixed parameters d] with x hc hd
  rw [hc, hd, Real.inner_apply]

end

end MMNNTrain
