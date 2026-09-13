import MMNNTrain.L2TangentGram

/-!
The quadratic form of the finite `L²` tangent Gram matrix.  This is only the
tautological Hilbert-space identity and its nonnegativity consequence; it
does not claim a positive lower eigenvalue.
-/

namespace MMNNTrain

open MeasureTheory

noncomputable section

/-- Synthesis of a finite tangent-coordinate coefficient vector as an
element of the normalized source `L²` space. -/
def l2TangentCoordinateSynthesis {n r : ℕ} (fixed : FixedParameters n r)
    (parameters : TrainableParameters n r) (a : TangentCoordinate n r → ℝ) :
    Lp ℝ 2 normalizedIntervalMeasure :=
  ∑ c, a c • tangentCoordinateFeatureL2 fixed parameters c

/-- The tangent Gram quadratic form is the squared `L²` norm of the finite
coordinate synthesis. -/
theorem l2TangentGram_quadratic_eq_inner_synthesis {n r : ℕ}
    (fixed : FixedParameters n r) (parameters : TrainableParameters n r)
    (a : TangentCoordinate n r → ℝ) :
    dotProduct a (Matrix.mulVec (l2TangentGram fixed parameters) a) =
      inner ℝ (l2TangentCoordinateSynthesis fixed parameters a)
        (l2TangentCoordinateSynthesis fixed parameters a) := by
  rw [l2TangentGram, l2TangentCoordinateSynthesis]
  simpa only [star_trivial] using
    (Matrix.star_dotProduct_gram_mulVec (𝕜 := ℝ)
      (tangentCoordinateFeatureL2 fixed parameters) a a)

/-- Consequently, every finite tangent-coordinate Gram quadratic form is
nonnegative. -/
theorem l2TangentGram_quadratic_nonneg {n r : ℕ}
    (fixed : FixedParameters n r) (parameters : TrainableParameters n r)
    (a : TangentCoordinate n r → ℝ) :
    0 ≤ dotProduct a (Matrix.mulVec (l2TangentGram fixed parameters) a) := by
  rw [l2TangentGram_quadratic_eq_inner_synthesis]
  exact real_inner_self_nonneg

end

end MMNNTrain
