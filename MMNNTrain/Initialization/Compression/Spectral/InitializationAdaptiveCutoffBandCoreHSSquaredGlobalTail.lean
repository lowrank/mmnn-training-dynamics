import MMNNTrain.Initialization.Compression.Spectral.InitializationAdaptiveCutoffBandCoreGlobalTail
import MMNNTrain.Initialization.Compression.Spectral.InitializationAdaptiveCutoffBandCoreHSSquaredEvent

/-!
Global cutoff-band tail transport directly from the finite squared-column
Hilbert--Schmidt event.
-/

namespace MMNNTrain

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

noncomputable section

/-- The measurable finite squared-column event yields the literal
cutoff-band tail after charging its complement. -/
theorem measure_initializationAdaptiveCutoffBandCoreField_norm_ge_le_of_hsSquaredEvent
    {n r M : ℕ} {target : RealTrigPolynomial} {eta tau mu : ℝ} {hmu : 0 < mu}
    {shell : Set (InitializationCoordinate n r → ℝ)} {dimensionBound covarianceError : ℝ}
    (condition : InitializationPostFirstKickStrictReferenceCondition
      (n := n) (r := r) target eta M tau mu hmu shell dimensionBound covarianceError)
    (hn : n ≠ 0) (sigma rho : ℝ) (hrho : 0 ≤ rho) {radius : ℝ} (hradius : 0 < radius)
    (hhs : MeasurableSet (initializationAdaptiveCutoffBandCoreHSSquaredEvent condition sigma rho)) :
    (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
      {z | radius ≤ ‖initializationAdaptiveCutoffBandCoreField condition sigma z‖} ≤
      (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).map
        (fun z : InitializationCoordinate n r → ℝ ↦
          (nonAmplitudeEnvironmentTuple n r z,
            (sourceShiftedLegendreHilbertOrthonormalCoordinateGramPositiveCutoffProjectionMatrix
              (M := M) (nonAmplitudeEnvironmentTuple n r z) (sigma ^ 2)).toEuclideanLin
                (initializationStandardizedOutputAmplitudeEuclideanVector n r z)))
        (initializationAdaptiveCutoffBandCoreHSSquaredEvent condition sigma rho)ᶜ +
        ENNReal.ofReal ((1 / 3 : ℝ) * rho ^ 2 / radius ^ 2) := by
  apply measure_initializationAdaptiveCutoffBandCoreField_norm_ge_le_of_kernel_on
    condition hn sigma radius
    (initializationAdaptiveCutoffBandCoreHSSquaredEvent condition sigma rho) hhs _
  intro x hx
  apply initialization_adaptiveCutoffBandCore_fiber_markov_tail_of_mem_hsEvent
    condition hn x.1 x.2 sigma rho hradius
  exact initializationAdaptiveCutoffBandCoreHSSquaredEvent_subset_hsEvent
    condition sigma rho hrho hx

end

end MMNNTrain
