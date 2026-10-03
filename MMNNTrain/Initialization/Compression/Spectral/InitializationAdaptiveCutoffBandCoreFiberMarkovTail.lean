import MMNNTrain.Initialization.Compression.Spectral.InitializationAdaptiveCutoffBandConditionalTail
import MMNNTrain.Initialization.Reference.InitializationActualStrictComplementSourceFiberMarkovTail
import MMNNTrain.Scaffold.Probability.Conditioning.ParametricConditionalMapKernel

/-!
The finite-dimensional Gaussian Markov tail for the continuous cutoff-band
reference field.  The remaining analytic task is to charge the displayed
Hilbert--Schmidt event, not to derive another conditional law.
-/

namespace MMNNTrain

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

noncomputable section

private theorem measurable_initializationStandardizedOutputAmplitudeEuclideanVector_bandTail
    (n r : ℕ) :
    Measurable (initializationStandardizedOutputAmplitudeEuclideanVector n r) := by
  have hphysical : Measurable (initializationOutputAmplitudeVector n r) := by
    change Measurable (fun z : InitializationCoordinate n r → ℝ ↦
      fun k ↦ z (.outputAmplitude k))
    exact measurable_pi_lambda _ fun k ↦ measurable_pi_apply _
  have hstandardized : Measurable (initializationStandardizedOutputAmplitudeVector n r) :=
    (initialAmplitudeStandardizationContinuousLinearMap n).continuous.measurable.comp hphysical
  exact (EuclideanSpace.equiv (Fin n) ℝ).symm.toContinuousLinearMap.continuous.measurable.comp
    hstandardized

/-- On a fiber satisfying the exact Hilbert--Schmidt condition, the
cutoff-band core field has the dimension-free Gaussian Markov tail. -/
theorem initialization_adaptiveCutoffBandCore_fiber_markov_tail_of_hs
    {n r M : ℕ} {target : RealTrigPolynomial} {eta tau mu : ℝ} {hmu : 0 < mu}
    {shell : Set (InitializationCoordinate n r → ℝ)} {dimensionBound covarianceError : ℝ}
    (condition : InitializationPostFirstKickStrictReferenceCondition
      (n := n) (r := r) target eta M tau mu hmu shell dimensionBound covarianceError)
    (hn : n ≠ 0) (e : NonAmplitudeEnvironment n r) (high : InitialAmplitudeEuclideanSpace n)
    (sigma rho : ℝ) {radius : ℝ} (hradius : 0 < radius)
    (hhs : euclideanBasisHilbertSchmidtNorm
      ((initializationAdaptiveCutoffBandCoreLinearMap condition (e, high)).comp
        (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ)
          (sourceActualCompressionStrictHighComplementMatrix (M := M) e sigma))) ≤ rho) :
    (initializationAdaptiveCutoffBandCoreConditionalKernel condition sigma) (e, high)
      {f | radius ≤ ‖f‖} ≤ ENNReal.ofReal ((1 / 3 : ℝ) * rho ^ 2 / radius ^ 2) := by
  let T : InitialAmplitudeEuclideanSpace n →L[ℝ] Lp ℝ 2 normalizedIntervalMeasure :=
    (initializationAdaptiveCutoffBandCoreLinearMap condition (e, high)).comp
      (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ)
        (sourceActualCompressionStrictHighComplementMatrix (M := M) e sigma))
  have hmark :=
    measureReal_norm_apply_initializationStandardizedOutputAmplitude_ge_le_markov_of_hs
      (r := r) hn T rho hradius hhs
  have hB : MeasurableSet {f : Lp ℝ 2 normalizedIntervalMeasure | radius ≤ ‖f‖} :=
    measurableSet_le measurable_const continuous_norm.measurable
  have hF : Measurable (fun v : InitialAmplitudeEuclideanSpace n ↦
      initializationAdaptiveCutoffBandCoreMap condition ((e, high), v)) :=
    (measurable_initializationAdaptiveCutoffBandCoreMap condition).comp
      (measurable_const.prodMk measurable_id)
  have hpair : Measurable (sourceActualCompressionStrictProjectedAmplitudePair e M sigma) := by
    unfold sourceActualCompressionStrictProjectedAmplitudePair
    apply Measurable.prodMk
    · exact (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ)
        (sourceActualCompressionStrictHighProjectionMatrix (M := M) e sigma)).continuous.measurable
    · exact (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ)
        (sourceActualCompressionStrictHighComplementMatrix (M := M) e sigma)).continuous.measurable
  have hxi := measurable_initializationStandardizedOutputAmplitudeEuclideanVector_bandTail n r
  let _ : IsProbabilityMeasure
      (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)) :=
    (initializationProbabilitySpace n r).prop
  let _ : IsProbabilityMeasure
      ((initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).map
        (initializationStandardizedOutputAmplitudeEuclideanVector n r)) :=
    Measure.isProbabilityMeasure_map
      (initialization_standardizedOutputAmplitudeEuclideanVector_hasGaussianLaw n r).aemeasurable
  let _ : IsMarkovKernel
      (initializationSourceActualCompressionStrictProjectedAmplitudePairConditionalKernel
        n r M sigma) := by
    unfold initializationSourceActualCompressionStrictProjectedAmplitudePairConditionalKernel
    exact Kernel.IsMarkovKernel.map _
      (measurable_sourceActualCompressionStrictProjectedAmplitudePair n r M sigma)
  let _ : IsSFiniteKernel
      (Kernel.prodMkRight (InitialAmplitudeEuclideanSpace n)
        (initializationSourceActualCompressionStrictProjectedAmplitudePairConditionalKernel
          n r M sigma).snd) := by
    infer_instance
  rw [initializationAdaptiveCutoffBandCoreConditionalKernel,
    Kernel.compProd_deterministic_snd_apply]
  rw [Measure.map_apply hF hB]
  rw [Kernel.prodMkRight_apply, Kernel.snd_apply,
    initializationSourceActualCompressionStrictProjectedAmplitudePairConditionalKernel_apply
      n r M sigma e]
  rw [Measure.map_apply measurable_snd (hF hB),
    Measure.map_apply hpair (measurable_snd (hF hB)),
    Measure.map_apply hxi (hpair (measurable_snd (hF hB)))]
  rw [← MeasureTheory.ofReal_measureReal]
  apply ENNReal.ofReal_le_ofReal
  change (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).real
      {z | radius ≤ ‖T (initializationStandardizedOutputAmplitudeEuclideanVector n r z)‖} ≤ _
  exact hmark

/-- Membership in the named cutoff-band HS event supplies the fiberwise tail. -/
theorem initialization_adaptiveCutoffBandCore_fiber_markov_tail_of_mem_hsEvent
    {n r M : ℕ} {target : RealTrigPolynomial} {eta tau mu : ℝ} {hmu : 0 < mu}
    {shell : Set (InitializationCoordinate n r → ℝ)} {dimensionBound covarianceError : ℝ}
    (condition : InitializationPostFirstKickStrictReferenceCondition
      (n := n) (r := r) target eta M tau mu hmu shell dimensionBound covarianceError)
    (hn : n ≠ 0) (e : NonAmplitudeEnvironment n r) (high : InitialAmplitudeEuclideanSpace n)
    (sigma rho : ℝ) {radius : ℝ} (hradius : 0 < radius)
    (hhs : (e, high) ∈ initializationAdaptiveCutoffBandCoreHSEvent condition sigma rho) :
    (initializationAdaptiveCutoffBandCoreConditionalKernel condition sigma) (e, high)
      {f | radius ≤ ‖f‖} ≤ ENNReal.ofReal ((1 / 3 : ℝ) * rho ^ 2 / radius ^ 2) := by
  apply initialization_adaptiveCutoffBandCore_fiber_markov_tail_of_hs
    condition hn e high sigma rho hradius
  simpa only [initializationAdaptiveCutoffBandCoreHSEvent, Set.mem_ofPred_eq] using hhs

end

end MMNNTrain
