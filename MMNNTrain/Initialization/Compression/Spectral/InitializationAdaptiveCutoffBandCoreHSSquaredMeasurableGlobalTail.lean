import MMNNTrain.Initialization.Compression.Spectral.InitializationAdaptiveCutoffBandCoreHSSquaredEventMeasurable
import MMNNTrain.Initialization.Compression.Spectral.InitializationAdaptiveCutoffBandCoreHSSquaredGlobalTail

/-!
The measurable finite squared-column cutoff-band event can be inserted
directly into the global conditional-tail transport.
-/

namespace MMNNTrain

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

noncomputable section

/-- The finite squared-column cutoff-band bound yields the global tail without
an additional measurability hypothesis. -/
theorem measure_initializationAdaptiveCutoffBandCoreField_norm_ge_le_of_hsSquared
    {n r M : ℕ} {target : RealTrigPolynomial} {eta tau mu : ℝ} {hmu : 0 < mu}
    {shell : Set (InitializationCoordinate n r → ℝ)} {dimensionBound covarianceError : ℝ}
    (condition : InitializationPostFirstKickStrictReferenceCondition
      (n := n) (r := r) target eta M tau mu hmu shell dimensionBound covarianceError)
    (hn : n ≠ 0) (sigma rho : ℝ) (hrho : 0 ≤ rho) {radius : ℝ} (hradius : 0 < radius) :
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
  exact measure_initializationAdaptiveCutoffBandCoreField_norm_ge_le_of_hsSquaredEvent
    condition hn sigma rho hrho hradius
    (measurableSet_initializationAdaptiveCutoffBandCoreHSSquaredEvent condition sigma rho)

end

end MMNNTrain
