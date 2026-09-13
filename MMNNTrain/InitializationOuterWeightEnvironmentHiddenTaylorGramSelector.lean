import MMNNTrain.FiniteMatrixGramSelector
import MMNNTrain.InitializationOuterWeightEnvironmentHiddenTaylorSubspace
import MMNNTrain.InitializationParametricOuterWeightMatrixPairConditionalGaussian

/-!
The measurable finite Gram selector applied to the actual initial hidden
Taylor matrix and its column-range phase space.
-/

namespace MMNNTrain

open MeasureTheory ProbabilityTheory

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

/-- The complementary coordinate matrix for the hidden Taylor phase projection. -/
def outerWeightMatrixEnvironmentHiddenTaylorNormalProjectionMatrix (n r M : ℕ)
    (e : OuterWeightMatrixEnvironment n r) : Matrix (Fin r) (Fin r) ℝ :=
  1 - outerWeightMatrixEnvironmentHiddenTaylorProjectionMatrix n r M e

/-- The complementary hidden Taylor phase projection matrix is measurable. -/
theorem measurable_outerWeightMatrixEnvironmentHiddenTaylorNormalProjectionMatrix (n r M : ℕ) :
    Measurable (outerWeightMatrixEnvironmentHiddenTaylorNormalProjectionMatrix n r M) := by
  refine measurable_pi_lambda _ fun i ↦ measurable_pi_lambda _ fun j ↦ ?_
  exact measurable_const.sub
    (measurable_outerWeightMatrixEnvironmentHiddenTaylorProjectionMatrix n r M).eval_matrix

/-- The complementary selector matrix is identity minus the hidden Taylor phase projection. -/
theorem outerWeightMatrixEnvironmentHiddenTaylorNormalProjectionMatrix_toEuclideanLin_eq
    (n r M : ℕ) (e : OuterWeightMatrixEnvironment n r) :
    (outerWeightMatrixEnvironmentHiddenTaylorNormalProjectionMatrix n r M e).toEuclideanLin =
      LinearMap.id -
        (outerWeightMatrixEnvironmentHiddenTaylorSubspace n r M e).starProjection.toLinearMap := by
  rw [outerWeightMatrixEnvironmentHiddenTaylorNormalProjectionMatrix, map_sub,
    Matrix.toLpLin_one, outerWeightMatrixEnvironmentHiddenTaylorProjectionMatrix_toEuclideanLin_eq]

/-- The actual environment-indexed tangential/normal outer-matrix action. -/
def initializationOuterWeightMatrixEnvironmentHiddenTaylorProjectionPairFunctional (n r M : ℕ)
    (z : InitializationCoordinate n r → ℝ) :
    (Fin n → Fin r → ℝ) × (Fin n → Fin r → ℝ) :=
  outerWeightMatrixParametricMatrixPairFunctional n r
    (outerWeightMatrixEnvironmentHiddenTaylorProjectionMatrix n r M)
    (outerWeightMatrixEnvironmentHiddenTaylorNormalProjectionMatrix n r M)
    (outerWeightMatrixEnvironmentTuple n r z, initializationOuterWeightMatrix n r z)

/-- Conditional kernel for the selected hidden-Taylor tangential/normal matrix pair. -/
def initializationOuterWeightMatrixEnvironmentHiddenTaylorProjectionConditionalKernel (n r M : ℕ) :
    Kernel (OuterWeightMatrixEnvironment n r)
      ((Fin n → Fin r → ℝ) × (Fin n → Fin r → ℝ)) :=
  initializationOuterWeightMatrixParametricMatrixPairConditionalKernel n r
    (outerWeightMatrixEnvironmentHiddenTaylorProjectionMatrix n r M)
    (outerWeightMatrixEnvironmentHiddenTaylorNormalProjectionMatrix n r M)

/-- The actual hidden-Taylor projected outer matrix pair has the stated conditional law. -/
theorem initialization_outerWeightMatrixEnvironmentHiddenTaylorProjectionPair_hasCondDistrib
    (n r M : ℕ) :
    HasCondDistrib
      (initializationOuterWeightMatrixEnvironmentHiddenTaylorProjectionPairFunctional n r M)
      (outerWeightMatrixEnvironmentTuple n r)
      (initializationOuterWeightMatrixEnvironmentHiddenTaylorProjectionConditionalKernel n r M)
      (initializationProbabilitySpace n r :
        Measure (InitializationCoordinate n r → ℝ)) := by
  change HasCondDistrib
    (fun z => outerWeightMatrixParametricMatrixPairFunctional n r
      (outerWeightMatrixEnvironmentHiddenTaylorProjectionMatrix n r M)
      (outerWeightMatrixEnvironmentHiddenTaylorNormalProjectionMatrix n r M)
      (outerWeightMatrixEnvironmentTuple n r z, initializationOuterWeightMatrix n r z))
    (outerWeightMatrixEnvironmentTuple n r)
    (initializationOuterWeightMatrixParametricMatrixPairConditionalKernel n r
      (outerWeightMatrixEnvironmentHiddenTaylorProjectionMatrix n r M)
      (outerWeightMatrixEnvironmentHiddenTaylorNormalProjectionMatrix n r M))
    (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
  exact initialization_outerWeightMatrixParametricMatrixPairFunctional_hasCondDistrib n r
    (outerWeightMatrixEnvironmentHiddenTaylorProjectionMatrix n r M)
    (outerWeightMatrixEnvironmentHiddenTaylorNormalProjectionMatrix n r M)
    (measurable_outerWeightMatrixEnvironmentHiddenTaylorProjectionMatrix n r M)
    (measurable_outerWeightMatrixEnvironmentHiddenTaylorNormalProjectionMatrix n r M)

/-- Every hidden-Taylor conditional fiber is a jointly Gaussian outer matrix pair. -/
theorem
    initializationOuterWeightMatrixEnvironmentHiddenTaylorProjectionConditionalKernel_hasGaussianLaw
    (n r M : ℕ) (e : OuterWeightMatrixEnvironment n r) :
    HasGaussianLaw id
      (initializationOuterWeightMatrixEnvironmentHiddenTaylorProjectionConditionalKernel
        n r M e) := by
  simpa only
    [initializationOuterWeightMatrixEnvironmentHiddenTaylorProjectionConditionalKernel] using
    initializationOuterWeightMatrixParametricMatrixPairConditionalKernel_hasGaussianLaw n r
      (outerWeightMatrixEnvironmentHiddenTaylorProjectionMatrix n r M)
      (outerWeightMatrixEnvironmentHiddenTaylorNormalProjectionMatrix n r M)
      (measurable_outerWeightMatrixEnvironmentHiddenTaylorProjectionMatrix n r M)
      (measurable_outerWeightMatrixEnvironmentHiddenTaylorNormalProjectionMatrix n r M) e

end

end MMNNTrain
