import MMNNTrain.Initialization.Covariance.InitializationOuterFeatureMatrixFiberFiveCentered
import MMNNTrain.Initialization.ProbabilityBounds.InitializationParametricConditionalLaw

/-!
The conditional law of a centered complete-row five-mode statistic.

The common environment is fixed, while every outer phase/weight row retains
its exact joint initialization law.  This file deliberately stops at the
conditional law; concentration and population strictness are separate steps.
-/

namespace MMNNTrain

open MeasureTheory ProbabilityTheory

noncomputable section

/-- The complete-row product conditional kernel of one centered five-mode
Gram entry. -/
def initializationOuterFeatureMatrixFiberFiveCenteredDeviationConditionalKernel
    (n r : ℕ) (i j : Fin 5) :
    Kernel ((Finset.univ \ initializationOuterFeatureCoordinates n r :
      Finset (InitializationCoordinate n r)) → ℝ) ℝ :=
  ((Kernel.id ×ₖ Kernel.const
    ((Finset.univ \ initializationOuterFeatureCoordinates n r :
      Finset (InitializationCoordinate n r)) → ℝ)
    (outerFeatureMatrixFiberRowMeasure n r)).map
    (fun p ↦ outerFeatureMatrixFiberTrigonometricFiveNormalizedRowCenteredDeviation
      p.1 p.2 i j))

/-- Evaluating the conditional kernel fixes the common environment and maps
the exact product law of all complete outer rows. -/
theorem initializationOuterFeatureMatrixFiberFiveCenteredDeviationConditionalKernel_apply
    (n r : ℕ) (i j : Fin 5)
    (e : (Finset.univ \ initializationOuterFeatureCoordinates n r :
      Finset (InitializationCoordinate n r)) → ℝ) :
    initializationOuterFeatureMatrixFiberFiveCenteredDeviationConditionalKernel n r i j e =
      (outerFeatureMatrixFiberRowMeasure n r).map
        (fun rows ↦ outerFeatureMatrixFiberTrigonometricFiveNormalizedRowCenteredDeviation
          e rows i j) := by
  let _ : ∀ k : Fin n, IsProbabilityMeasure
      ((initializationProbabilitySpace n r :
        Measure (InitializationCoordinate n r → ℝ)).map
          (initializationOuterFeatureRowPair n r k)) := fun k ↦
    Measure.isProbabilityMeasure_map
      ((measurable_pi_apply _).prodMk
        (measurable_pi_lambda _ fun _ ↦ measurable_pi_apply _)).aemeasurable
  let _ : IsProbabilityMeasure (outerFeatureMatrixFiberRowMeasure n r) := by
    unfold outerFeatureMatrixFiberRowMeasure
    infer_instance
  unfold initializationOuterFeatureMatrixFiberFiveCenteredDeviationConditionalKernel
  rw [Kernel.map_apply _
    (measurable_uncurry_outerFeatureMatrixFiberTrigonometricFiveNormalizedRowCenteredDeviation
      i j), Kernel.prod_apply, Kernel.id_apply, Kernel.const_apply, Measure.dirac_prod]
  have hmk : Measurable (Prod.mk e : (Fin n → ℝ × (Fin r → ℝ)) →
      ((Finset.univ \ initializationOuterFeatureCoordinates n r :
        Finset (InitializationCoordinate n r)) → ℝ) × (Fin n → ℝ × (Fin r → ℝ))) :=
    measurable_const.prodMk measurable_id
  rw [Measure.map_map
    (measurable_uncurry_outerFeatureMatrixFiberTrigonometricFiveNormalizedRowCenteredDeviation
      i j) hmk]
  rfl

/-- A measurable complete-row statistic has a Markov conditional kernel. -/
theorem initializationOuterFeatureMatrixFiberFiveCenteredDeviationConditionalKernel_isMarkovKernel
    (n r : ℕ) (i j : Fin 5) :
    IsMarkovKernel
      (initializationOuterFeatureMatrixFiberFiveCenteredDeviationConditionalKernel n r i j) := by
  let _ : ∀ k : Fin n, IsProbabilityMeasure
      ((initializationProbabilitySpace n r :
        Measure (InitializationCoordinate n r → ℝ)).map
          (initializationOuterFeatureRowPair n r k)) := fun k ↦
    Measure.isProbabilityMeasure_map
      ((measurable_pi_apply _).prodMk
        (measurable_pi_lambda _ fun _ ↦ measurable_pi_apply _)).aemeasurable
  let _ : IsProbabilityMeasure (outerFeatureMatrixFiberRowMeasure n r) := by
    unfold outerFeatureMatrixFiberRowMeasure
    infer_instance
  unfold initializationOuterFeatureMatrixFiberFiveCenteredDeviationConditionalKernel
  exact Kernel.IsMarkovKernel.map _
    (measurable_uncurry_outerFeatureMatrixFiberTrigonometricFiveNormalizedRowCenteredDeviation
      i j)

/-- The initialized centered five-mode entry has the complete-row product
conditional law given the common environment. -/
theorem initialization_outerFeatureMatrixFiberFiveCenteredDeviation_hasCondDistrib
    (n r : ℕ) (i j : Fin 5) :
    HasCondDistrib
      (fun z : InitializationCoordinate n r → ℝ ↦
        outerFeatureMatrixFiberTrigonometricFiveNormalizedRowCenteredDeviation
          (outerFeatureMatrixEnvironmentTuple n r z)
          (initializationOuterFeatureMatrix n r z) i j)
      (outerFeatureMatrixEnvironmentTuple n r)
      (initializationOuterFeatureMatrixFiberFiveCenteredDeviationConditionalKernel n r i j)
      (initializationProbabilitySpace n r :
        Measure (InitializationCoordinate n r → ℝ)) := by
  unfold initializationOuterFeatureMatrixFiberFiveCenteredDeviationConditionalKernel
  unfold outerFeatureMatrixFiberRowMeasure
  rw [← initialization_outerFeatureMatrix_map_eq_pi_rowPair n r]
  exact IndepFun.hasCondDistrib_parametric_map
    (initialization_outerFeatureMatrix_indepFun_environment n r)
    (by
      unfold outerFeatureMatrixEnvironmentTuple
      exact measurable_pi_lambda _
        (fun q ↦ measurable_pi_apply (q : InitializationCoordinate n r)))
    (measurable_initializationOuterFeatureMatrix n r)
    (fun p ↦ outerFeatureMatrixFiberTrigonometricFiveNormalizedRowCenteredDeviation
      p.1 p.2 i j)
    (measurable_uncurry_outerFeatureMatrixFiberTrigonometricFiveNormalizedRowCenteredDeviation i j)

end

end MMNNTrain
