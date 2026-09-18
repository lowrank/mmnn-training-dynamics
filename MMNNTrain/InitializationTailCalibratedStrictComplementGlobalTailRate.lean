import MMNNTrain.InitializationStrictComplementMarkovTailRate
import MMNNTrain.InitializationTailCalibratedStrictComplementGlobalTail

/-!
Scalar inverse-log post-processing for the global strict-complement tail.

The mesh-event failure remains separate.  Once its deterministic HS scale is
shown to be logarithmic, this module replaces the Markov charge in the global
tail by the desired inverse logarithm.
-/

namespace MMNNTrain

open MeasureTheory Set
open scoped ENNReal

noncomputable section

/-- A logarithmic bound on the mesh-resolved Hilbert--Schmidt scale turns the
global strict-complement source tail's Markov term into an inverse logarithm.
The calibrated mesh-event complement is intentionally retained as its own
probability charge. -/
theorem tailCalibrated_globalStrictComplementTail_logarithmic
    {n r M : ℕ} (N : ℕ) {δ : ℝ} (meshD tau tolerance A tailD : ℝ)
    (hN : 0 < N) (hn : n ≠ 0) (htau : 0 ≤ tau)
    (hresolution : InitializationComplexDiskLatticeFullHiddenOuterFeatureMeshResolution
      n r N
      (complexDiskLatticeEnergyThreshold n r (δ / 2))
      (initializationComplexDiskLatticeFullHiddenOuterFeatureOuterWeightTailThreshold n r δ) meshD)
    (hcertificate :
      InitializationComplexDiskLatticeFullHiddenOuterFeatureMeshResolvedDegreeCertificate
        n r N
        (complexDiskLatticeEnergyThreshold n r (δ / 2))
        (initializationComplexDiskLatticeFullHiddenOuterFeatureOutputTailThreshold n N
          (initializationComplexDiskLatticeFullHiddenEnvelope n 7 N
            (complexDiskLatticeNodeThreshold r 7 N (δ / 2))
            (complexDiskLatticeEnergyThreshold n r (δ / 2))
            (initializationComplexDiskLatticeFullHiddenBiasThreshold n r δ)) δ)
        (initializationComplexDiskLatticeFullHiddenOuterFeatureOuterWeightTailThreshold n r δ)
        meshD M tolerance)
    (htailD : 0 ≤ tailD) (hlog : 1 < Real.log (n : ℝ))
    (hrho : 0 ≤ tolerance + tau * Real.sqrt (((r + 1) * (M + 1) : ℕ) : ℝ))
    (hscale : tolerance + tau * Real.sqrt (((r + 1) * (M + 1) : ℕ) : ℝ) ≤
      (Real.log (n : ℝ)) ^ A) :
    (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
      (initializationActualStrictComplementSourceTailEvent n r M tau
        (strictComplementMarkovRadius n A tailD)) ≤
      (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
        (initializationComplexDiskLatticeFullHiddenOuterFeatureTailCalibratedEvent n r N δ)ᶜ +
        ENNReal.ofReal ((Real.log (n : ℝ)) ^ (-tailD)) := by
  calc
    (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
        (initializationActualStrictComplementSourceTailEvent n r M tau
          (strictComplementMarkovRadius n A tailD)) ≤
        (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
          (initializationComplexDiskLatticeFullHiddenOuterFeatureTailCalibratedEvent n r N δ)ᶜ +
          ENNReal.ofReal
            ((1 / 3 : ℝ) *
              (tolerance + tau * Real.sqrt (((r + 1) * (M + 1) : ℕ) : ℝ)) ^ 2 /
                strictComplementMarkovRadius n A tailD ^ 2) :=
      initializationComplexDiskLatticeFullHiddenOuterFeature_tailCalibrated_globalMarkovTail
        N meshD tau tolerance hN hn htau hresolution hcertificate
        (strictComplementMarkovRadius_pos (A := A) (D := tailD) hlog)
    _ ≤ (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
          (initializationComplexDiskLatticeFullHiddenOuterFeatureTailCalibratedEvent n r N δ)ᶜ +
          ENNReal.ofReal ((Real.log (n : ℝ)) ^ (-tailD)) :=
      add_le_add_left
        (ENNReal.ofReal_le_ofReal
          (strictComplementMarkov_charge_le_logarithmicTail A tailD
            (tolerance + tau * Real.sqrt (((r + 1) * (M + 1) : ℕ) : ℝ))
            htailD hlog hrho hscale)) _

end

end MMNNTrain
