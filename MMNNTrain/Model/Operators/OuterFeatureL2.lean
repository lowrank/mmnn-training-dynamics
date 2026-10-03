import MMNNTrain.Model.Calculus.ResidualRegularity
import MMNNTrain.Model.Operators.L2TangentFeatures
import Mathlib.MeasureTheory.Function.L2Space

/-!
The scalar MMNN outer features as concrete elements of the normalized source
`L²` space.  This file is deliberately a representation layer only: it makes
no covariance, rank, or ridge assertion.
-/

namespace MMNNTrain

open MeasureTheory

noncomputable section

/-- Each scalar outer feature belongs to the normalized source `L²` space. -/
theorem outerFeature_memLpTwo {n r : ℕ} (fixed : FixedParameters n r)
    (parameters : TrainableParameters n r) (k : Fin n) :
    MemLp (outerFeature fixed parameters k) 2 normalizedIntervalMeasure := by
  rw [memLp_two_iff_integrable_sq
    (continuous_outerFeature fixed parameters k).aestronglyMeasurable]
  rw [normalizedIntervalMeasure]
  exact ((continuous_outerFeature fixed parameters k).pow 2).integrableOn_Icc
    |>.smul_measure (by norm_num)

/-- The concrete normalized `L²` representative of an MMNN outer feature. -/
def outerFeatureL2 {n r : ℕ} (fixed : FixedParameters n r)
    (parameters : TrainableParameters n r) (k : Fin n) :
    Lp ℝ 2 normalizedIntervalMeasure :=
  (outerFeature_memLpTwo fixed parameters k).toLp
    (outerFeature fixed parameters k)

/-- The `L²` representative agrees almost everywhere with the pointwise
outer feature. -/
theorem outerFeatureL2_coeFn_ae {n r : ℕ} (fixed : FixedParameters n r)
    (parameters : TrainableParameters n r) (k : Fin n) :
    outerFeatureL2 fixed parameters k =ᵐ[normalizedIntervalMeasure]
      outerFeature fixed parameters k :=
  (outerFeature_memLpTwo fixed parameters k).coeFn_toLp

/-- The direct outer-feature representative is the output-amplitude tangent
coordinate representative. -/
theorem outerFeatureL2_eq_tangentCoordinateFeatureL2_outputAmplitude
    {n r : ℕ} (fixed : FixedParameters n r)
    (parameters : TrainableParameters n r) (k : Fin n) :
    outerFeatureL2 fixed parameters k =
      tangentCoordinateFeatureL2 fixed parameters (.outputAmplitude k) := by
  rw [Lp.ext_iff]
  filter_upwards [outerFeatureL2_coeFn_ae fixed parameters k,
    tangentCoordinateFeatureL2_coeFn_ae fixed parameters (.outputAmplitude k)] with x houter htangent
  rw [houter, htangent]
  rfl

end

end MMNNTrain
