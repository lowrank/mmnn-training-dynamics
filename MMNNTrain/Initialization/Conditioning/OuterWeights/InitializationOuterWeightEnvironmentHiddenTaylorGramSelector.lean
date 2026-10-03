import MMNNTrain.Scaffold.LinearAlgebra.FiniteMatrixGramSelector
import MMNNTrain.Initialization.Conditioning.OuterWeights.InitializationOuterWeightEnvironmentHiddenTaylorSubspace
import MMNNTrain.Initialization.Conditioning.OuterWeights.InitializationOuterWeightStarProjectionMatrix
import MMNNTrain.Initialization.Fields.Uniform.InitializationParametricOuterWeightMatrixPairConditionalGaussian
import MMNNTrain.Initialization.Fields.Uniform.InitializationParametricOuterWeightMatrixProjectionFiberIndependence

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

/-- Pointwise, the selected phase matrix is the standard coordinate star-projection matrix. -/
theorem outerWeightMatrixEnvironmentHiddenTaylorProjectionMatrix_eq_starProjectionMatrix
    (n r M : ℕ) (e : OuterWeightMatrixEnvironment n r) :
    outerWeightMatrixEnvironmentHiddenTaylorProjectionMatrix n r M e =
      outerWeightStarProjectionMatrix r
        (outerWeightMatrixEnvironmentHiddenTaylorSubspace n r M e) := by
  rw [Matrix.ext_iff_mulVec]
  intro row
  rw [outerWeightStarProjectionMatrix_mulVec]
  apply (EuclideanSpace.equiv (Fin r) ℝ).symm.injective
  have h := DFunLike.congr_fun
    (outerWeightMatrixEnvironmentHiddenTaylorProjectionMatrix_toEuclideanLin_eq n r M e)
    (WithLp.toLp 2 row)
  change WithLp.toLp 2
    ((outerWeightMatrixEnvironmentHiddenTaylorProjectionMatrix n r M e).mulVec row) =
      (outerWeightTangentialProjection r
        (outerWeightMatrixEnvironmentHiddenTaylorSubspace n r M e))
        ((EuclideanSpace.equiv (Fin r) ℝ).symm row)
  rw [show outerWeightTangentialProjection r
      (outerWeightMatrixEnvironmentHiddenTaylorSubspace n r M e) =
        (outerWeightMatrixEnvironmentHiddenTaylorSubspace n r M e).starProjection by rfl]
  exact h

/-- Pointwise, the selected normal matrix is the standard coordinate normal projection. -/
theorem outerWeightMatrixEnvironmentHiddenTaylorNormalProjectionMatrix_eq_normalProjectionMatrix
    (n r M : ℕ) (e : OuterWeightMatrixEnvironment n r) :
    outerWeightMatrixEnvironmentHiddenTaylorNormalProjectionMatrix n r M e =
      outerWeightNormalProjectionMatrix r
        (outerWeightMatrixEnvironmentHiddenTaylorSubspace n r M e) := by
  rw [outerWeightMatrixEnvironmentHiddenTaylorNormalProjectionMatrix,
    outerWeightNormalProjectionMatrix_eq_one_sub,
    outerWeightMatrixEnvironmentHiddenTaylorProjectionMatrix_eq_starProjectionMatrix]

/-- The actual environment-indexed tangential/normal outer-matrix action. -/
def initializationOuterWeightMatrixEnvironmentHiddenTaylorProjectionPairFunctional (n r M : ℕ)
    (z : InitializationCoordinate n r → ℝ) :
    (Fin n → Fin r → ℝ) × (Fin n → Fin r → ℝ) :=
  outerWeightMatrixParametricMatrixPairFunctional n r
    (outerWeightMatrixEnvironmentHiddenTaylorProjectionMatrix n r M)
    (outerWeightMatrixEnvironmentHiddenTaylorNormalProjectionMatrix n r M)
    (outerWeightMatrixEnvironmentTuple n r z, initializationOuterWeightMatrix n r z)

/-- The environment-selected tangential/normal outer-matrix pair is measurable. -/
theorem measurable_initializationOuterWeightMatrixEnvironmentHiddenTaylorProjectionPairFunctional
    (n r M : ℕ) :
    Measurable (initializationOuterWeightMatrixEnvironmentHiddenTaylorProjectionPairFunctional
      n r M) := by
  unfold initializationOuterWeightMatrixEnvironmentHiddenTaylorProjectionPairFunctional
  apply (measurable_outerWeightMatrixParametricMatrixPairFunctional n r
    (outerWeightMatrixEnvironmentHiddenTaylorProjectionMatrix n r M)
    (outerWeightMatrixEnvironmentHiddenTaylorNormalProjectionMatrix n r M)
    (measurable_outerWeightMatrixEnvironmentHiddenTaylorProjectionMatrix n r M)
    (measurable_outerWeightMatrixEnvironmentHiddenTaylorNormalProjectionMatrix n r M)).comp
  exact (measurable_outerWeightMatrixEnvironmentTuple n r).prodMk
    (measurable_initializationOuterWeightMatrix n r)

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

/-- In every frozen all-outer-free fiber, the selected phase and normal matrices are independent. -/
theorem
initializationOuterWeightMatrixEnvironmentHiddenTaylorProjectionConditionalKernel_fiber_indepFun
    (n r M : ℕ) (e : OuterWeightMatrixEnvironment n r) :
    IndepFun Prod.fst Prod.snd
      (initializationOuterWeightMatrixEnvironmentHiddenTaylorProjectionConditionalKernel
        n r M e) := by
  apply initializationOuterWeightMatrixPairConditionalKernel_fiber_indepFun_of_starProjection
    (outerWeightMatrixEnvironmentHiddenTaylorProjectionMatrix n r M)
    (outerWeightMatrixEnvironmentHiddenTaylorNormalProjectionMatrix n r M)
    (measurable_outerWeightMatrixEnvironmentHiddenTaylorProjectionMatrix n r M)
    (measurable_outerWeightMatrixEnvironmentHiddenTaylorNormalProjectionMatrix n r M)
    (outerWeightMatrixEnvironmentHiddenTaylorSubspace n r M)
  intro env row
  unfold outerWeightMatrixParametricMatrixPairFunctional
  apply Prod.ext <;> funext k
  · change (outerWeightMatrixEnvironmentHiddenTaylorProjectionMatrix n r M env).mulVec
      (row k) =
        (EuclideanSpace.equiv (Fin r) ℝ)
          (outerWeightTangentialProjection r
            (outerWeightMatrixEnvironmentHiddenTaylorSubspace n r M env)
            ((EuclideanSpace.equiv (Fin r) ℝ).symm (row k)))
    rw [outerWeightMatrixEnvironmentHiddenTaylorProjectionMatrix_eq_starProjectionMatrix,
      outerWeightStarProjectionMatrix_mulVec]
  · change (outerWeightMatrixEnvironmentHiddenTaylorNormalProjectionMatrix n r M env).mulVec
      (row k) =
        (EuclideanSpace.equiv (Fin r) ℝ)
          (outerWeightNormalProjection r
            (outerWeightMatrixEnvironmentHiddenTaylorSubspace n r M env)
            ((EuclideanSpace.equiv (Fin r) ℝ).symm (row k)))
    rw [outerWeightMatrixEnvironmentHiddenTaylorNormalProjectionMatrix_eq_normalProjectionMatrix,
      outerWeightNormalProjectionMatrix_mulVec]

/-- Within every frozen fiber, the normal matrix has a constant conditional law
after phase exposure. -/
theorem
initializationOuterWeightMatrixEnvironmentHiddenTaylorNormal_hasCondDistrib_given_phase
    (n r M : ℕ) (e : OuterWeightMatrixEnvironment n r) :
    HasCondDistrib Prod.snd Prod.fst
      (Kernel.const (Fin n → Fin r → ℝ)
        ((initializationOuterWeightMatrixEnvironmentHiddenTaylorProjectionConditionalKernel
          n r M e).map Prod.snd))
      (initializationOuterWeightMatrixEnvironmentHiddenTaylorProjectionConditionalKernel
        n r M e) := by
  let _ : IsFiniteKernel
      (initializationOuterWeightMatrixEnvironmentHiddenTaylorProjectionConditionalKernel
        n r M) := by
    unfold initializationOuterWeightMatrixEnvironmentHiddenTaylorProjectionConditionalKernel
    unfold initializationOuterWeightMatrixParametricMatrixPairConditionalKernel
    infer_instance
  have hIndependent :=
    initializationOuterWeightMatrixEnvironmentHiddenTaylorProjectionConditionalKernel_fiber_indepFun
      n r M e
  exact IndepFun.hasCondDistrib_const hIndependent measurable_fst measurable_snd

/-- The normal conditional kernel after retaining both the outer-free environment and phase. -/
def initializationOuterWeightMatrixEnvironmentHiddenTaylorNormalConditionalKernel (n r M : ℕ) :
    Kernel (OuterWeightMatrixEnvironment n r × (Fin n → Fin r → ℝ))
      (Fin n → Fin r → ℝ) :=
  Kernel.prodMkRight (Fin n → Fin r → ℝ)
    (initializationOuterWeightMatrixEnvironmentHiddenTaylorProjectionConditionalKernel n r M).snd

/-- The actual normal outer matrix has a global conditional law after environment
and phase exposure. -/
theorem
initializationOuterWeightMatrixEnvironmentHiddenTaylorNormal_hasCondDistrib_given_environment_phase
    (n r M : ℕ) :
    HasCondDistrib
      (fun z => (initializationOuterWeightMatrixEnvironmentHiddenTaylorProjectionPairFunctional
        n r M z).snd)
      (fun z =>
        (outerWeightMatrixEnvironmentTuple n r z,
          (initializationOuterWeightMatrixEnvironmentHiddenTaylorProjectionPairFunctional
            n r M z).fst))
      (initializationOuterWeightMatrixEnvironmentHiddenTaylorNormalConditionalKernel n r M)
      (initializationProbabilitySpace n r :
        Measure (InitializationCoordinate n r → ℝ)) := by
  let _ : IsMarkovKernel
      (initializationOuterWeightMatrixEnvironmentHiddenTaylorProjectionConditionalKernel
        n r M) := by
    unfold initializationOuterWeightMatrixEnvironmentHiddenTaylorProjectionConditionalKernel
    exact initializationOuterWeightMatrixParametricMatrixPairConditionalKernel_isMarkovKernel n r
      (outerWeightMatrixEnvironmentHiddenTaylorProjectionMatrix n r M)
      (outerWeightMatrixEnvironmentHiddenTaylorNormalProjectionMatrix n r M)
      (measurable_outerWeightMatrixEnvironmentHiddenTaylorProjectionMatrix n r M)
      (measurable_outerWeightMatrixEnvironmentHiddenTaylorNormalProjectionMatrix n r M)
  refine HasCondDistrib.snd_given_fst_of_fiber_indep
    (initializationProbabilitySpace n r)
    (outerWeightMatrixEnvironmentTuple n r)
    (initializationOuterWeightMatrixEnvironmentHiddenTaylorProjectionPairFunctional n r M)
    (initializationOuterWeightMatrixEnvironmentHiddenTaylorProjectionConditionalKernel n r M)
    (initialization_outerWeightMatrixEnvironmentHiddenTaylorProjectionPair_hasCondDistrib n r M) ?_
  intro e
  exact
    initializationOuterWeightMatrixEnvironmentHiddenTaylorProjectionConditionalKernel_fiber_indepFun
      n r M e

end

end MMNNTrain
