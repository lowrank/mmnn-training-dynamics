import MMNNTrain.Initialization.Fields.Uniform.InitializationMeshResolvedStrictComplementGlobalTail
import MMNNTrain.Initialization.Compression.ComplexAnalytic.InitializationComplexDiskLatticeFullHiddenOuterFeatureGeneralDeltaDegreeCertificate
import MMNNTrain.Initialization.Compression.ComplexAnalytic.InitializationComplexDiskLatticeFullHiddenOuterFeatureGoodEventMeasurable

/-!
Global strict-complement source tails for the named calibrated mesh event.

This is the global counterpart of the existing fiber-tail module.  It keeps
the calibrated event's complement as a literal measure charge; the event's
separate finite probability ledger can then be attached without reopening the
conditional Gaussian argument.
-/

namespace MMNNTrain

open MeasureTheory Set
open scoped ENNReal

noncomputable section

/-- A tail-calibrated mesh certificate yields a global initialized
strict-complement source tail, with only the calibrated-event failure and the
dimension-free Markov charge remaining on the right. -/
theorem initializationComplexDiskLatticeFullHiddenOuterFeature_tailCalibrated_globalMarkovTail
    {n r M : ℕ} (N : ℕ) {δ : ℝ} (D tau tolerance : ℝ)
    (hN : 0 < N) (hn : n ≠ 0) (htau : 0 ≤ tau)
    (hresolution : InitializationComplexDiskLatticeFullHiddenOuterFeatureMeshResolution
      n r N
      (complexDiskLatticeEnergyThreshold n r (δ / 2))
      (initializationComplexDiskLatticeFullHiddenOuterFeatureOuterWeightTailThreshold n r δ) D)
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
        D M tolerance)
    {radius : ℝ} (hradius : 0 < radius) :
    (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
      (initializationActualStrictComplementSourceTailEvent n r M tau radius) ≤
      (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
        (initializationComplexDiskLatticeFullHiddenOuterFeatureTailCalibratedEvent n r N δ)ᶜ +
        ENNReal.ofReal
          ((1 / 3 : ℝ) *
            (tolerance + tau * Real.sqrt (((r + 1) * (M + 1) : ℕ) : ℝ)) ^ 2 / radius ^ 2) := by
  simpa only [initializationComplexDiskLatticeFullHiddenOuterFeatureTailCalibratedEvent] using
    measure_initializationActualStrictComplementSourceTailEvent_le_of_meshResolvedGoodEvent
      N
      (complexDiskLatticeNodeThreshold r 7 N (δ / 2))
      (complexDiskLatticeEnergyThreshold n r (δ / 2))
      (initializationComplexDiskLatticeFullHiddenBiasThreshold n r δ)
      (initializationComplexDiskLatticeFullHiddenOuterFeatureOutputTailThreshold n N
        (initializationComplexDiskLatticeFullHiddenEnvelope n 7 N
          (complexDiskLatticeNodeThreshold r 7 N (δ / 2))
          (complexDiskLatticeEnergyThreshold n r (δ / 2))
          (initializationComplexDiskLatticeFullHiddenBiasThreshold n r δ)) δ)
      (initializationComplexDiskLatticeFullHiddenOuterFeatureOuterWeightTailThreshold n r δ)
      D tau tolerance hN hn
      (Real.sqrt_nonneg _) htau hresolution hcertificate hradius

/-- At the canonical calibrated mesh, the existing mesh-resolution choice and
general-`δ` degree certificate give the global strict-complement tail at the
same named degree. -/
theorem initializationComplexDiskLatticeFullHiddenOuterFeature_generalDelta_globalMarkovTail
    {n r M : ℕ} {δ D tau tolerance : ℝ} (hn : n ≠ 0) (hD : 0 < D)
    (htau : 0 ≤ tau)
    (hcertificate :
      InitializationComplexDiskLatticeFullHiddenOuterFeatureGeneralDeltaDegreeCertificate
        n r δ D M tolerance)
    {radius : ℝ} (hradius : 0 < radius) :
    (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
      (initializationActualStrictComplementSourceTailEvent n r M tau radius) ≤
      (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
        (initializationComplexDiskLatticeFullHiddenOuterFeatureTailCalibratedEvent n r
          (initializationComplexDiskLatticeFullHiddenOuterFeatureTailCalibratedMeshChoice n r δ D)
          δ)ᶜ +
        ENNReal.ofReal
          ((1 / 3 : ℝ) *
            (tolerance + tau * Real.sqrt (((r + 1) * (M + 1) : ℕ) : ℝ)) ^ 2 / radius ^ 2) := by
  apply initializationComplexDiskLatticeFullHiddenOuterFeature_tailCalibrated_globalMarkovTail
    (initializationComplexDiskLatticeFullHiddenOuterFeatureTailCalibratedMeshChoice n r δ D)
    D tau tolerance
  · exact initializationComplexDiskLatticeFullHiddenOuterFeatureMeshResolutionChoice_pos n r
      (complexDiskLatticeEnergyThreshold n r (δ / 2))
      (initializationComplexDiskLatticeFullHiddenOuterFeatureOuterWeightTailThreshold n r δ) D
  · exact hn
  · exact htau
  · exact initializationComplexDiskLatticeFullHiddenOuterFeatureMeshResolution_of_choice
      n r
      (complexDiskLatticeEnergyThreshold n r (δ / 2))
      (initializationComplexDiskLatticeFullHiddenOuterFeatureOuterWeightTailThreshold n r δ)
      D (Real.sqrt_nonneg _) hD
  · exact hcertificate
  · exact hradius

/-- An established real lower bound for the calibrated mesh event converts a
global strict-complement source tail with that event charge into a fully
explicit ENNReal bound. -/
theorem measure_initializationActualStrictComplementSourceTailEvent_le_of_tailCalibratedEvent_lower
    {n r M : ℕ} (N : ℕ) (δ tau radius b : ℝ) {charge : ℝ≥0∞}
    (htail :
      (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
        (initializationActualStrictComplementSourceTailEvent n r M tau radius) ≤
        (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
          (initializationComplexDiskLatticeFullHiddenOuterFeatureTailCalibratedEvent n r N δ)ᶜ +
          charge)
    (hlower : 1 - b ≤
      (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).real
        (initializationComplexDiskLatticeFullHiddenOuterFeatureTailCalibratedEvent n r N δ)) :
    (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
      (initializationActualStrictComplementSourceTailEvent n r M tau radius) ≤
      ENNReal.ofReal b + charge := by
  calc
    (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
        (initializationActualStrictComplementSourceTailEvent n r M tau radius) ≤
        (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
          (initializationComplexDiskLatticeFullHiddenOuterFeatureTailCalibratedEvent n r N δ)ᶜ +
          charge := htail
    _ ≤ ENNReal.ofReal b + charge :=
      add_le_add_left
        (measure_compl_le_of_measureReal_lower
          (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
          (initializationComplexDiskLatticeFullHiddenOuterFeatureTailCalibratedEvent n r N δ)
          (measurableSet_initializationComplexDiskLatticeFullHiddenOuterFeatureTailCalibratedEvent
            n r N δ)
          b hlower) _

end

end MMNNTrain
