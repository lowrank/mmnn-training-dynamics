import MMNNTrain.OuterFeatureGram

/-!
The finite normal equations associated to the empirical output-feature
covariance.  This is the coefficient-side ridge object: it is strictly
positive for every positive ridge parameter, even when the sampled feature
Gram matrix is rank deficient.  It does not assert the manuscript's
target-space ridge estimate, which needs the population parametrix and a
uniform empirical comparison.
-/

namespace MMNNTrain

noncomputable section

/-- The width-normalized Gram ridge matrix of the empirical output features. -/
def normalizedOuterFeatureGramRidge {n r : ℕ} (fixed : FixedParameters n r)
    (parameters : TrainableParameters n r) (mu : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  (n : ℝ)⁻¹ • outerFeatureGram fixed parameters + mu • 1

/-- A positive ridge makes the width-normalized empirical output-feature
Gram matrix positive definite. -/
theorem normalizedOuterFeatureGramRidge_posDef {n r : ℕ}
    (fixed : FixedParameters n r) (parameters : TrainableParameters n r)
    {mu : ℝ} (hmu : 0 < mu) :
    Matrix.PosDef (normalizedOuterFeatureGramRidge fixed parameters mu) := by
  unfold normalizedOuterFeatureGramRidge
  exact Matrix.PosDef.posSemidef_add
    ((outerFeatureGram_posSemidef fixed parameters).smul
      (show 0 ≤ (n : ℝ)⁻¹ from inv_nonneg.mpr (Nat.cast_nonneg n)))
    (Matrix.PosDef.one.smul hmu)

/-- The empirical Gram ridge matrix is invertible.  This is the exact
finite-dimensional normal-equation inverse used by a coefficient-side ridge
argument. -/
theorem normalizedOuterFeatureGramRidge_isUnit {n r : ℕ}
    (fixed : FixedParameters n r) (parameters : TrainableParameters n r)
    {mu : ℝ} (hmu : 0 < mu) :
    IsUnit (normalizedOuterFeatureGramRidge fixed parameters mu) :=
  (normalizedOuterFeatureGramRidge_posDef fixed parameters hmu).isUnit

/-- The ridge matrix has a strictly positive quadratic form away from zero. -/
theorem dotProduct_mulVec_normalizedOuterFeatureGramRidge_pos {n r : ℕ}
    (fixed : FixedParameters n r) (parameters : TrainableParameters n r)
    {mu : ℝ} (hmu : 0 < mu) {a : Fin n → ℝ} (ha : a ≠ 0) :
    0 < dotProduct a
      (Matrix.mulVec (normalizedOuterFeatureGramRidge fixed parameters mu) a) :=
  (normalizedOuterFeatureGramRidge_posDef fixed parameters hmu).dotProduct_mulVec_pos ha

/-- Solving the finite ridge normal equations by the nonsingular inverse is
exact. -/
theorem normalizedOuterFeatureGramRidge_mulVec_nonsing_inv {n r : ℕ}
    (fixed : FixedParameters n r) (parameters : TrainableParameters n r)
    {mu : ℝ} (hmu : 0 < mu) (b : Fin n → ℝ) :
    Matrix.mulVec (normalizedOuterFeatureGramRidge fixed parameters mu)
      (Matrix.mulVec (normalizedOuterFeatureGramRidge fixed parameters mu)⁻¹ b) = b := by
  calc
    Matrix.mulVec (normalizedOuterFeatureGramRidge fixed parameters mu)
        (Matrix.mulVec (normalizedOuterFeatureGramRidge fixed parameters mu)⁻¹ b) =
        Matrix.mulVec
          (normalizedOuterFeatureGramRidge fixed parameters mu *
            (normalizedOuterFeatureGramRidge fixed parameters mu)⁻¹) b :=
      (Matrix.mulVec_mulVec b
        (normalizedOuterFeatureGramRidge fixed parameters mu)
        (normalizedOuterFeatureGramRidge fixed parameters mu)⁻¹)
    _ = b := by
      rw [(normalizedOuterFeatureGramRidge fixed parameters mu).mul_nonsing_inv
        (((normalizedOuterFeatureGramRidge fixed parameters mu).isUnit_iff_isUnit_det).mp
          (normalizedOuterFeatureGramRidge_isUnit fixed parameters hmu))]
      exact Matrix.one_mulVec _

end

end MMNNTrain
