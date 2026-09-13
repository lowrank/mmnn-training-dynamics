import MMNNTrain.OuterFeatureL2
import Mathlib.Analysis.InnerProductSpace.GramMatrix

/-!
The finite normalized `L²` Gram matrix of the MMNN outer features.  Its
positive semidefiniteness is formal Hilbert-space structure only; no
quantitative covariance or ridge lower bound is asserted here.
-/

namespace MMNNTrain

open MeasureTheory

noncomputable section

/-- The normalized `L²` Gram matrix of the scalar outer features. -/
def outerFeatureGram {n r : ℕ} (fixed : FixedParameters n r)
    (parameters : TrainableParameters n r) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.gram ℝ (outerFeatureL2 fixed parameters)

/-- The outer-feature `L²` Gram matrix is positive semidefinite. -/
theorem outerFeatureGram_posSemidef {n r : ℕ} (fixed : FixedParameters n r)
    (parameters : TrainableParameters n r) :
    Matrix.PosSemidef (outerFeatureGram fixed parameters) :=
  Matrix.posSemidef_gram ℝ (outerFeatureL2 fixed parameters)

/-- Each outer-feature Gram entry is the corresponding normalized pointwise
product integral. -/
theorem outerFeatureGram_apply {n r : ℕ} (fixed : FixedParameters n r)
    (parameters : TrainableParameters n r) (k l : Fin n) :
    outerFeatureGram fixed parameters k l =
      ∫ x, outerFeature fixed parameters k x * outerFeature fixed parameters l x
        ∂normalizedIntervalMeasure := by
  rw [outerFeatureGram, Matrix.gram_apply, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [outerFeatureL2_coeFn_ae fixed parameters k,
    outerFeatureL2_coeFn_ae fixed parameters l] with x hk hl
  rw [hk, hl, Real.inner_apply]

end

end MMNNTrain
