import MMNNTrain.Initialization.Conditioning.Amplitudes.InitializationAmplitudeProjectedGaussian
import Mathlib.Probability.HasCondDistrib

/-!
The non-adaptive conditional-law statement for the standardized amplitude
block.  This is deliberately prior to the environment-dependent spectral
projections: their joint measurability is a separate obligation.
-/

namespace MMNNTrain

open MeasureTheory ProbabilityTheory

noncomputable section

/-- Given the complete non-amplitude environment, the standardized Euclidean
amplitude vector has its unconditional law.  The conditional kernel is
constant because the two finite coordinate blocks are independent. -/
theorem initialization_standardizedOutputAmplitudeEuclideanVector_hasCondDistrib
    (n r : ℕ) :
    HasCondDistrib
      (initializationStandardizedOutputAmplitudeEuclideanVector n r)
      (nonAmplitudeEnvironmentTuple n r)
      (Kernel.const (NonAmplitudeEnvironment n r)
        ((initializationProbabilitySpace n r :
          Measure (InitializationCoordinate n r → ℝ)).map
          (initializationStandardizedOutputAmplitudeEuclideanVector n r)))
      (initializationProbabilitySpace n r :
        Measure (InitializationCoordinate n r → ℝ)) := by
  have hEnvironment : Measurable (nonAmplitudeEnvironmentTuple n r) := by
    unfold nonAmplitudeEnvironmentTuple
    refine measurable_pi_lambda
      (fun z : InitializationCoordinate n r → ℝ =>
        fun j : ↥(Finset.univ \ initializationOutputAmplitudeCoordinates n r :
          Finset (InitializationCoordinate n r)) => z (j : InitializationCoordinate n r))
      ?_
    intro j
    exact measurable_pi_apply (j : InitializationCoordinate n r)
  have hAmplitude : Measurable (initializationOutputAmplitudeVector n r) := by
    change Measurable (fun z : InitializationCoordinate n r → ℝ =>
      fun k => z (.outputAmplitude k))
    exact measurable_pi_lambda _ fun k => measurable_pi_apply _
  have hStandardized : Measurable (initializationStandardizedOutputAmplitudeVector n r) :=
    (initialAmplitudeStandardizationContinuousLinearMap n).continuous.measurable.comp hAmplitude
  have hEuclidean : Measurable (initializationStandardizedOutputAmplitudeEuclideanVector n r) :=
    (EuclideanSpace.equiv (Fin n) ℝ).symm.toContinuousLinearMap.continuous.measurable.comp
      hStandardized
  refine ⟨(hEnvironment.prodMk hEuclidean).aemeasurable, ?_⟩
  change (initializationProbabilitySpace n r :
      Measure (InitializationCoordinate n r → ℝ)).map
      (fun z => (nonAmplitudeEnvironmentTuple n r z,
        initializationStandardizedOutputAmplitudeEuclideanVector n r z)) = _
  rw [Measure.compProd_const]
  exact
    (initialization_standardizedOutputAmplitudeEuclideanVector_indepFun_nonAmplitudeEnvironmentTuple
      n r).symm.map_prod_eq_prod_map_map hEnvironment.aemeasurable hEuclidean.aemeasurable

end

end MMNNTrain
