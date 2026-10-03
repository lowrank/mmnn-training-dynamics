import MMNNTrain.Initialization.Reference.InitializationActualStrictHighProjectedGaussianNormTail
import MMNNTrain.Initialization.Compression.Spectral.InitializationActualCompressionStrictGaussianConditional
import MMNNTrain.Scaffold.Probability.Conditioning.ConditionalKernelTailIntegrationOnEvent

/-!
# Global finite-rank tail for the actual strict-high amplitude

The non-amplitude environment is selected by the initialization sample.
The fixed-environment rank bound is uniform, so the existing conditional
Gaussian pair kernel transports its tail without an environment charge.
-/

namespace MMNNTrain

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

noncomputable section

/-- The actual environment-selected high amplitude obeys the same finite-rank
Gaussian tail as each frozen fiber. -/
theorem measure_initializationActualStrictHighAmplitude_norm_sq_ge_of_failureBudget
    {n r M : ℕ} (hn : n ≠ 0) (tau : ℝ) {delta : ℝ} (hdelta : 0 < delta) :
    (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
      {z | (4 * (((r + 1) * (M + 1) : ℕ) : ℝ) / 3) *
          (Real.log delta⁻¹ + 1 / 2) ≤
        ‖(sourceActualCompressionStrictHighProjectionMatrix
          (M := M) (nonAmplitudeEnvironmentTuple n r z) tau).toEuclideanLin
          (initializationStandardizedOutputAmplitudeEuclideanVector n r z)‖ ^ 2} ≤
      ENNReal.ofReal delta := by
  let μ : Measure (InitializationCoordinate n r → ℝ) := initializationProbabilitySpace n r
  let X := nonAmplitudeEnvironmentTuple n r
  let Y := fun z : InitializationCoordinate n r → ℝ ↦
    sourceActualCompressionStrictProjectedAmplitudePair (X z) M tau
      (initializationStandardizedOutputAmplitudeEuclideanVector n r z)
  let κ := initializationSourceActualCompressionStrictProjectedAmplitudePairConditionalKernel
    n r M tau
  let B : Set (InitialAmplitudeEuclideanSpace n × InitialAmplitudeEuclideanSpace n) :=
    {p | (4 * (((r + 1) * (M + 1) : ℕ) : ℝ) / 3) *
        (Real.log delta⁻¹ + 1 / 2) ≤ ‖p.1‖ ^ 2}
  have hB : MeasurableSet B := by
    exact measurableSet_le measurable_const (measurable_fst.norm.pow_const 2)
  have hpair (e : NonAmplitudeEnvironment n r) :
      Measurable (sourceActualCompressionStrictProjectedAmplitudePair e M tau) := by
    unfold sourceActualCompressionStrictProjectedAmplitudePair
    have hhigh := (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ)
      (sourceActualCompressionStrictHighProjectionMatrix (M := M) e tau)).continuous.measurable
    have hlow := (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ)
      (sourceActualCompressionStrictHighComplementMatrix (M := M) e tau)).continuous.measurable
    exact hhigh.prodMk hlow
  have hamp : Measurable (initializationStandardizedOutputAmplitudeEuclideanVector n r) := by
    have hphysical : Measurable (initializationOutputAmplitudeVector n r) := by
      change Measurable (fun z : InitializationCoordinate n r → ℝ ↦
        fun k ↦ z (.outputAmplitude k))
      exact measurable_pi_lambda _ fun k ↦ measurable_pi_apply _
    have hstandardized : Measurable (initializationStandardizedOutputAmplitudeVector n r) :=
      (initialAmplitudeStandardizationContinuousLinearMap n).continuous.measurable.comp hphysical
    exact (EuclideanSpace.equiv (Fin n) ℝ).symm.toContinuousLinearMap.continuous.measurable.comp
      hstandardized
  have hκ (e : NonAmplitudeEnvironment n r) : κ e B ≤ ENNReal.ofReal delta := by
    rw [initializationSourceActualCompressionStrictProjectedAmplitudePairConditionalKernel_apply]
    rw [Measure.map_map (hpair e) hamp, Measure.map_apply ((hpair e).comp hamp) hB]
    have hreal :=
      measureReal_sourceActualCompressionStrictHighProjection_norm_sq_ge_of_failureBudget
        (M := M) hn e tau hdelta
    rw [← MeasureTheory.ofReal_measureReal]
    exact ENNReal.ofReal_le_ofReal hreal
  have hcond : HasCondDistrib Y X κ μ := by
    exact initialization_sourceActualCompressionStrictProjectedAmplitudePair_hasCondDistrib
      n r M tau
  let _ : IsProbabilityMeasure
      (μ.map (initializationStandardizedOutputAmplitudeEuclideanVector n r)) :=
    Measure.isProbabilityMeasure_map
      (initialization_standardizedOutputAmplitudeEuclideanVector_hasGaussianLaw n r).aemeasurable
  let _ : IsMarkovKernel κ := by
    unfold κ initializationSourceActualCompressionStrictProjectedAmplitudePairConditionalKernel
    exact Kernel.IsMarkovKernel.map _
      (measurable_sourceActualCompressionStrictProjectedAmplitudePair n r M tau)
  have hglobal := HasCondDistrib.measure_preimage_le_measure_map_compl_add_of_forall_on
    hcond MeasurableSet.univ hB (fun e _ ↦ hκ e)
  have hglobal' : μ (Y ⁻¹' B) ≤ ENNReal.ofReal delta := by
    simpa only [compl_univ, measure_empty, zero_add] using hglobal
  change μ (Y ⁻¹' B) ≤ ENNReal.ofReal delta
  exact hglobal'

#print axioms measure_initializationActualStrictHighAmplitude_norm_sq_ge_of_failureBudget

end

end MMNNTrain
