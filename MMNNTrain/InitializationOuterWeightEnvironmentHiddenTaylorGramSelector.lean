import MMNNTrain.FiniteMatrixGramSelector
import MMNNTrain.InitializationOuterWeightEnvironmentHiddenTaylorSubspace

/-!
The measurable finite Gram selector applied to the actual initial hidden
Taylor matrix and its column-range phase space.
-/

namespace MMNNTrain

noncomputable section

/-- A measurable coordinate matrix for the actual initial hidden Taylor phase projection. -/
def outerWeightMatrixEnvironmentHiddenTaylorProjectionMatrix (n r M : ℕ)
    (e : OuterWeightMatrixEnvironment n r) : Matrix (Fin r) (Fin r) ℝ :=
  finiteMatrixGramProjector r (M + 1)
    (outerWeightMatrixEnvironmentHiddenTaylorMatrix n r M e)

/-- The actual hidden Taylor phase projection matrix is measurable in the environment. -/
theorem measurable_outerWeightMatrixEnvironmentHiddenTaylorProjectionMatrix (n r M : ℕ) :
    Measurable (outerWeightMatrixEnvironmentHiddenTaylorProjectionMatrix n r M) := by
  exact Measurable.finiteMatrixGramProjector _
    (measurable_outerWeightMatrixEnvironmentHiddenTaylorMatrix n r M)

/-- The actual selector matrix is exactly the star projection onto the hidden Taylor phase space. -/
theorem outerWeightMatrixEnvironmentHiddenTaylorProjectionMatrix_toEuclideanLin_eq
    (n r M : ℕ) (e : OuterWeightMatrixEnvironment n r) :
    (outerWeightMatrixEnvironmentHiddenTaylorProjectionMatrix n r M e).toEuclideanLin =
      (outerWeightMatrixEnvironmentHiddenTaylorSubspace n r M e).starProjection := by
  simpa [outerWeightMatrixEnvironmentHiddenTaylorProjectionMatrix,
    outerWeightMatrixEnvironmentHiddenTaylorSubspace] using
    finiteMatrixGramProjector_toEuclideanLin_eq_starProjection r (M + 1)
      (outerWeightMatrixEnvironmentHiddenTaylorMatrix n r M e)

end

end MMNNTrain
