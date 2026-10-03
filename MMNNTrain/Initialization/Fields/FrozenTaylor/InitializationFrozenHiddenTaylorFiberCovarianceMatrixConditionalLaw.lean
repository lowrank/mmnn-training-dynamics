import MMNNTrain.Initialization.Fields.FrozenTaylor.InitializationFrozenHiddenTaylorFiberCovarianceConditionalLaw
import MMNNTrain.Initialization.Fields.FrozenTaylor.InitializationFrozenHiddenTaylorFiberCovarianceMatrixFiniteTest

/-!
Conditional law of a finite literal frozen cosine covariance matrix.

The common non-outer-feature environment is retained explicitly, while the
complete outer phase/weight row array remains a product fibre.  This is the
probabilistic interface required to transport finite-net matrix concentration
from a fixed fibre to initialization.
-/

namespace MMNNTrain

open MeasureTheory ProbabilityTheory

noncomputable section

/-- A centered bilinear frozen cosine covariance entry is jointly measurable
in the common environment and the complete outer-row array. -/
theorem measurable_uncurry_outerFeatureMatrixFiberFrozenHiddenTaylorCosineBilinearCenteredDeviation
    {n r M : ℕ} (f g : Lp ℝ 2 normalizedIntervalMeasure) :
    Measurable
      (fun er : ((Finset.univ \ initializationOuterFeatureCoordinates n r :
        Finset (InitializationCoordinate n r)) → ℝ) × (Fin n → ℝ × (Fin r → ℝ)) ↦
        outerFeatureMatrixFiberFrozenHiddenTaylorCosineBilinearCenteredDeviation M er.1 f g
          er.2) := by
  unfold outerFeatureMatrixFiberFrozenHiddenTaylorCosineBilinearCenteredDeviation
  exact
    ((measurable_uncurry_outerFeatureMatrixFiberFrozenHiddenTaylorCosineQuadraticCenteredDeviation
      (f + g)).sub
      (measurable_uncurry_outerFeatureMatrixFiberFrozenHiddenTaylorCosineQuadraticCenteredDeviation
        (f - g))).div measurable_const

/-- The finite centered covariance matrix is jointly measurable in the common
environment and the complete outer-row array. -/
theorem measurable_uncurry_outerFeatureMatrixFiberFrozenHiddenTaylorCosineCenteredCovarianceMatrix
    {n r M : ℕ} {ι : Type*} [Fintype ι]
    (tests : ι → Lp ℝ 2 normalizedIntervalMeasure) :
    Measurable
      (fun er : ((Finset.univ \ initializationOuterFeatureCoordinates n r :
        Finset (InitializationCoordinate n r)) → ℝ) × (Fin n → ℝ × (Fin r → ℝ)) ↦
        outerFeatureMatrixFiberFrozenHiddenTaylorCosineCenteredCovarianceMatrix M er.1 tests
          er.2) := by
  unfold outerFeatureMatrixFiberFrozenHiddenTaylorCosineCenteredCovarianceMatrix
  exact measurable_pi_lambda _ fun i ↦ measurable_pi_lambda _ fun j ↦
    measurable_uncurry_outerFeatureMatrixFiberFrozenHiddenTaylorCosineBilinearCenteredDeviation
      (tests i) (tests j)

/-- The common-environment conditional kernel of a finite centered literal
frozen cosine covariance matrix. -/
def initializationFrozenHiddenTaylorCosineCenteredCovarianceMatrixConditionalKernel
    {ι : Type*} [Fintype ι]
    (n r M : ℕ) (tests : ι → Lp ℝ 2 normalizedIntervalMeasure) :
    Kernel ((Finset.univ \ initializationOuterFeatureCoordinates n r :
      Finset (InitializationCoordinate n r)) → ℝ) (Matrix ι ι ℝ) :=
  ((Kernel.id ×ₖ Kernel.const
    ((Finset.univ \ initializationOuterFeatureCoordinates n r :
      Finset (InitializationCoordinate n r)) → ℝ)
    (outerFeatureMatrixFiberRowMeasure n r)).map
    (fun er ↦ outerFeatureMatrixFiberFrozenHiddenTaylorCosineCenteredCovarianceMatrix
      M er.1 tests er.2))

/-- The finite covariance-matrix kernel evaluates to the exact complete-row
product-fibre law at each fixed common environment. -/
theorem initializationFrozenHiddenTaylorCosineCenteredCovarianceMatrixConditionalKernel_apply
    {ι : Type*} [Fintype ι]
    (n r M : ℕ) (tests : ι → Lp ℝ 2 normalizedIntervalMeasure)
    (e : (Finset.univ \ initializationOuterFeatureCoordinates n r :
      Finset (InitializationCoordinate n r)) → ℝ) :
    initializationFrozenHiddenTaylorCosineCenteredCovarianceMatrixConditionalKernel n r M tests e =
      (outerFeatureMatrixFiberRowMeasure n r).map
        (fun rows ↦ outerFeatureMatrixFiberFrozenHiddenTaylorCosineCenteredCovarianceMatrix
          M e tests rows) := by
  let _ : ∀ k : Fin n, IsProbabilityMeasure
      ((initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).map
        (initializationOuterFeatureRowPair n r k)) := fun k ↦
    Measure.isProbabilityMeasure_map
      ((measurable_pi_apply _).prodMk
        (measurable_pi_lambda _ fun _ ↦ measurable_pi_apply _)).aemeasurable
  let _ : IsProbabilityMeasure (outerFeatureMatrixFiberRowMeasure n r) := by
    unfold outerFeatureMatrixFiberRowMeasure
    infer_instance
  unfold initializationFrozenHiddenTaylorCosineCenteredCovarianceMatrixConditionalKernel
  rw [Kernel.map_apply _
    (measurable_uncurry_outerFeatureMatrixFiberFrozenHiddenTaylorCosineCenteredCovarianceMatrix
      tests), Kernel.prod_apply, Kernel.id_apply, Kernel.const_apply, Measure.dirac_prod]
  have hmk : Measurable (Prod.mk e : (Fin n → ℝ × (Fin r → ℝ)) →
      ((Finset.univ \ initializationOuterFeatureCoordinates n r :
        Finset (InitializationCoordinate n r)) → ℝ) × (Fin n → ℝ × (Fin r → ℝ))) :=
    measurable_const.prodMk measurable_id
  rw [Measure.map_map
    (measurable_uncurry_outerFeatureMatrixFiberFrozenHiddenTaylorCosineCenteredCovarianceMatrix
      tests) hmk]
  rfl

/-- The finite literal covariance-matrix conditional kernel is Markov. -/
theorem
    initializationFrozenHiddenTaylorCosineCenteredCovarianceMatrixConditionalKernel_isMarkovKernel
    {ι : Type*} [Fintype ι]
    (n r M : ℕ) (tests : ι → Lp ℝ 2 normalizedIntervalMeasure) :
    IsMarkovKernel
      (initializationFrozenHiddenTaylorCosineCenteredCovarianceMatrixConditionalKernel
        n r M tests) := by
  let _ : ∀ k : Fin n, IsProbabilityMeasure
      ((initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).map
        (initializationOuterFeatureRowPair n r k)) := fun k ↦
    Measure.isProbabilityMeasure_map
      ((measurable_pi_apply _).prodMk
        (measurable_pi_lambda _ fun _ ↦ measurable_pi_apply _)).aemeasurable
  let _ : IsProbabilityMeasure (outerFeatureMatrixFiberRowMeasure n r) := by
    unfold outerFeatureMatrixFiberRowMeasure
    infer_instance
  unfold initializationFrozenHiddenTaylorCosineCenteredCovarianceMatrixConditionalKernel
  exact Kernel.IsMarkovKernel.map _
    (measurable_uncurry_outerFeatureMatrixFiberFrozenHiddenTaylorCosineCenteredCovarianceMatrix
      tests)

/-- At initialization, a finite centered literal frozen covariance matrix has
its exact common-environment complete-row product conditional law. -/
theorem initialization_frozenHiddenTaylorCosineCenteredCovarianceMatrix_hasCondDistrib
    {ι : Type*} [Fintype ι]
    (n r M : ℕ) (tests : ι → Lp ℝ 2 normalizedIntervalMeasure) :
    HasCondDistrib
      (fun z : InitializationCoordinate n r → ℝ ↦
        outerFeatureMatrixFiberFrozenHiddenTaylorCosineCenteredCovarianceMatrix M
          (outerFeatureMatrixEnvironmentTuple n r z) tests
          (initializationOuterFeatureMatrix n r z))
      (outerFeatureMatrixEnvironmentTuple n r)
      (initializationFrozenHiddenTaylorCosineCenteredCovarianceMatrixConditionalKernel
        n r M tests)
      (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)) := by
  unfold initializationFrozenHiddenTaylorCosineCenteredCovarianceMatrixConditionalKernel
  unfold outerFeatureMatrixFiberRowMeasure
  rw [← initialization_outerFeatureMatrix_map_eq_pi_rowPair n r]
  exact IndepFun.hasCondDistrib_parametric_map
    (initialization_outerFeatureMatrix_indepFun_environment n r)
    (by
      unfold outerFeatureMatrixEnvironmentTuple
      exact measurable_pi_lambda _ fun q ↦
        measurable_pi_apply (q : InitializationCoordinate n r))
    (measurable_initializationOuterFeatureMatrix n r)
    (fun er ↦ outerFeatureMatrixFiberFrozenHiddenTaylorCosineCenteredCovarianceMatrix
      M er.1 tests er.2)
    (measurable_uncurry_outerFeatureMatrixFiberFrozenHiddenTaylorCosineCenteredCovarianceMatrix
      tests)

end

end MMNNTrain
