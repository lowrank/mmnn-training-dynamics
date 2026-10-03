import MMNNTrain.Initialization.Compression.Spectral.InitializationAdaptiveCutoffBandCoreFiberMarkovTail

/-!
Global transport of the cutoff-band core Markov tail.  The quantitative
analytic remainder is exactly the probability of the displayed HS event.
-/

namespace MMNNTrain

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

noncomputable section

/-- A measurable cutoff-band HS event gives the literal global Markov tail,
charging only the probability that the exposed lower-cutoff fiber misses it. -/
theorem measure_initializationAdaptiveCutoffBandCoreField_norm_ge_le_of_hsEvent
    {n r M : ℕ} {target : RealTrigPolynomial} {eta tau mu : ℝ} {hmu : 0 < mu}
    {shell : Set (InitializationCoordinate n r → ℝ)} {dimensionBound covarianceError : ℝ}
    (condition : InitializationPostFirstKickStrictReferenceCondition
      (n := n) (r := r) target eta M tau mu hmu shell dimensionBound covarianceError)
    (hn : n ≠ 0) (sigma rho : ℝ) {radius : ℝ} (hradius : 0 < radius)
    (hhs : MeasurableSet (initializationAdaptiveCutoffBandCoreHSEvent condition sigma rho)) :
    (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
      {z | radius ≤ ‖initializationAdaptiveCutoffBandCoreField condition sigma z‖} ≤
      (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).map
        (fun z : InitializationCoordinate n r → ℝ ↦
          (nonAmplitudeEnvironmentTuple n r z,
            (sourceShiftedLegendreHilbertOrthonormalCoordinateGramPositiveCutoffProjectionMatrix
              (M := M) (nonAmplitudeEnvironmentTuple n r z) (sigma ^ 2)).toEuclideanLin
                (initializationStandardizedOutputAmplitudeEuclideanVector n r z)))
        ((initializationAdaptiveCutoffBandCoreHSEvent condition sigma rho)ᶜ) +
        ENNReal.ofReal ((1 / 3 : ℝ) * rho ^ 2 / radius ^ 2) := by
  apply measure_initializationAdaptiveCutoffBandCoreField_norm_ge_le_of_kernel_on
    condition hn sigma radius (initializationAdaptiveCutoffBandCoreHSEvent condition sigma rho)
    hhs _
  intro x hx
  exact initialization_adaptiveCutoffBandCore_fiber_markov_tail_of_mem_hsEvent
    condition hn x.1 x.2 sigma rho hradius hx

end

end MMNNTrain
