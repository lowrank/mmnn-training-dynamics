import MMNNTrain.Initialization.Conditioning.OuterWeights.InitializationOuterWeightMatrixConditionalLaw
import MMNNTrain.Initialization.ProbabilityBounds.InitializationParametricConditionalLaw
import Mathlib.Analysis.Matrix.MeasurableSpace
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence

namespace MMNNTrain

open MeasureTheory ProbabilityTheory

noncomputable section

def outerWeightMatrixParametricMatrixPairFunctional {E : Type*} [MeasurableSpace E]
    (n r : ℕ) (P Q : E → Matrix (Fin r) (Fin r) ℝ) :
    E × (Fin n → Fin r → ℝ) →
      (Fin n → Fin r → ℝ) × (Fin n → Fin r → ℝ) :=
  fun ew =>
    (fun k i => ∑ j, P ew.1 i j * ew.2 k j,
      fun k i => ∑ j, Q ew.1 i j * ew.2 k j)

theorem measurable_outerWeightMatrixParametricMatrixPairFunctional
    {E : Type*} [MeasurableSpace E] (n r : ℕ)
    (P Q : E → Matrix (Fin r) (Fin r) ℝ) (hP : Measurable P) (hQ : Measurable Q) :
    Measurable (outerWeightMatrixParametricMatrixPairFunctional n r P Q) := by
  unfold outerWeightMatrixParametricMatrixPairFunctional
  apply Measurable.prodMk
  · refine measurable_pi_lambda _ fun k => measurable_pi_lambda _ fun i => ?_
    apply Finset.measurable_sum
    intro j _
    exact ((hP.eval_matrix.comp measurable_fst).mul
      ((measurable_pi_apply j).comp ((measurable_pi_apply k).comp measurable_snd)))
  · refine measurable_pi_lambda _ fun k => measurable_pi_lambda _ fun i => ?_
    apply Finset.measurable_sum
    intro j _
    exact ((hQ.eval_matrix.comp measurable_fst).mul
      ((measurable_pi_apply j).comp ((measurable_pi_apply k).comp measurable_snd)))

def initializationOuterWeightMatrixParametricMatrixPairConditionalKernel
    (n r : ℕ)
    (P Q : ((Finset.univ \ initializationOuterWeightCoordinates n r :
      Finset (InitializationCoordinate n r)) → ℝ) → Matrix (Fin r) (Fin r) ℝ) :
    Kernel ((Finset.univ \ initializationOuterWeightCoordinates n r :
      Finset (InitializationCoordinate n r)) → ℝ)
      ((Fin n → Fin r → ℝ) × (Fin n → Fin r → ℝ)) :=
  ((Kernel.id ×ₖ Kernel.const _
    ((initializationProbabilitySpace n r :
      Measure (InitializationCoordinate n r → ℝ)).map
      (initializationOuterWeightMatrix n r))).map
    (outerWeightMatrixParametricMatrixPairFunctional n r P Q))

/-- The measurable parametric matrix-pair conditional kernel is Markov. -/
theorem initializationOuterWeightMatrixParametricMatrixPairConditionalKernel_isMarkovKernel
    (n r : ℕ)
    (P Q : ((Finset.univ \ initializationOuterWeightCoordinates n r :
      Finset (InitializationCoordinate n r)) → ℝ) → Matrix (Fin r) (Fin r) ℝ)
    (hP : Measurable P) (hQ : Measurable Q) :
    IsMarkovKernel
      (initializationOuterWeightMatrixParametricMatrixPairConditionalKernel n r P Q) := by
  let _ : IsProbabilityMeasure
      ((initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).map
        (initializationOuterWeightMatrix n r)) :=
    Measure.isProbabilityMeasure_map (measurable_initializationOuterWeightMatrix n r).aemeasurable
  unfold initializationOuterWeightMatrixParametricMatrixPairConditionalKernel
  apply Kernel.IsMarkovKernel.map
  exact measurable_outerWeightMatrixParametricMatrixPairFunctional n r P Q hP hQ

theorem initialization_outerWeightMatrixParametricMatrixPairFunctional_hasCondDistrib
    (n r : ℕ)
    (P Q : ((Finset.univ \ initializationOuterWeightCoordinates n r :
      Finset (InitializationCoordinate n r)) → ℝ) → Matrix (Fin r) (Fin r) ℝ)
    (hP : Measurable P) (hQ : Measurable Q) :
    HasCondDistrib
      (fun z : InitializationCoordinate n r → ℝ =>
        outerWeightMatrixParametricMatrixPairFunctional n r P Q
          (outerWeightMatrixEnvironmentTuple n r z, initializationOuterWeightMatrix n r z))
      (outerWeightMatrixEnvironmentTuple n r)
      (initializationOuterWeightMatrixParametricMatrixPairConditionalKernel n r P Q)
      (initializationProbabilitySpace n r :
        Measure (InitializationCoordinate n r → ℝ)) := by
  exact IndepFun.hasCondDistrib_parametric_map
    (initialization_outerWeightMatrix_indepFun_environment n r)
    (by
      unfold outerWeightMatrixEnvironmentTuple
      exact measurable_pi_lambda _
        (fun q => measurable_pi_apply (q : InitializationCoordinate n r)))
    (measurable_initializationOuterWeightMatrix n r)
    (outerWeightMatrixParametricMatrixPairFunctional n r P Q)
    (measurable_outerWeightMatrixParametricMatrixPairFunctional n r P Q hP hQ)

theorem initializationOuterWeightMatrixParametricMatrixPairConditionalKernel_apply
    (n r : ℕ)
    (P Q : ((Finset.univ \ initializationOuterWeightCoordinates n r :
      Finset (InitializationCoordinate n r)) → ℝ) → Matrix (Fin r) (Fin r) ℝ)
    (hP : Measurable P) (hQ : Measurable Q)
    (e : (Finset.univ \ initializationOuterWeightCoordinates n r :
      Finset (InitializationCoordinate n r)) → ℝ) :
    initializationOuterWeightMatrixParametricMatrixPairConditionalKernel n r P Q e =
      (initializationProbabilitySpace n r :
        Measure (InitializationCoordinate n r → ℝ)).map
        (fun z => outerWeightMatrixParametricMatrixPairFunctional n r P Q
          (e, initializationOuterWeightMatrix n r z)) := by
  unfold initializationOuterWeightMatrixParametricMatrixPairConditionalKernel
  rw [Kernel.map_apply _
    (measurable_outerWeightMatrixParametricMatrixPairFunctional n r P Q hP hQ),
    Kernel.prod_apply, Kernel.id_apply, Kernel.const_apply, Measure.dirac_prod]
  have hmk : Measurable (fun matrix : Fin n → Fin r → ℝ => (e, matrix)) :=
    measurable_const.prodMk measurable_id
  have hfun := measurable_outerWeightMatrixParametricMatrixPairFunctional n r P Q hP hQ
  rw [Measure.map_map hfun hmk]
  rw [Measure.map_map (hfun.comp hmk) (measurable_initializationOuterWeightMatrix n r)]
  rfl

end

end MMNNTrain
