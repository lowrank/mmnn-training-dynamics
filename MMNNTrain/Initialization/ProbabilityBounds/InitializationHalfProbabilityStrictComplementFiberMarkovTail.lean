import MMNNTrain.Initialization.Compression.ComplexAnalytic.InitializationComplexDiskLatticeFullHiddenOuterFeatureHalfProbabilityLogDegree
import MMNNTrain.Initialization.ProbabilityBounds.InitializationTailCalibratedStrictComplementFiberMarkovTail

/-!
The fixed half-probability radius-seven event at its canonical logarithmic
degree also supplies the actual strict-complement conditional fiber Markov
tail through the mesh-resolved fiber-tail theorem.  This is a joint
presentation of existing event, degree, and fiber-tail certificates; it makes
no additional probability or initialization claim.
-/

namespace MMNNTrain

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

noncomputable section

/-- The existing canonical degree, abbreviated for the joint fiber-tail
statement below. -/
abbrev halfProbabilityStrictTailDegree (n r : ℕ) (D tolerance : ℝ) : ℕ :=
  initializationComplexDiskLatticeFullHiddenOuterFeatureHalfProbabilityLogDegree
    n r D tolerance

/-- The canonical half-probability calibrated event has measure at least one
half, and every one of its environments gives the actual strict-complement
conditional fiber Markov tail at the existing logarithmic degree. -/
theorem
    halfProbability_logDegree_strictComplement_fiberMarkovTail
    (n r : ℕ) (hn : n ≠ 0) (hr : r ≠ 0) {D tolerance tau : ℝ}
    (hD : 0 < D) (htolerance : 0 < tolerance) (htau : 0 ≤ tau) :
    (1 / 2 : ℝ) ≤
        (initializationProbabilitySpace n r :
          Measure (InitializationCoordinate n r → ℝ)).real
          (initializationComplexDiskLatticeFullHiddenOuterFeatureTailCalibratedEvent
            n r
            (initializationComplexDiskLatticeFullHiddenOuterFeatureTailCalibratedMeshChoice
              n r (1 / 4) D)
            (1 / 4)) ∧
      ∀ z ∈ initializationComplexDiskLatticeFullHiddenOuterFeatureTailCalibratedEvent
          n r
          (initializationComplexDiskLatticeFullHiddenOuterFeatureTailCalibratedMeshChoice
            n r (1 / 4) D)
          (1 / 4),
        ∀ high : InitialAmplitudeEuclideanSpace n, ∀ {radius : ℝ}, 0 < radius →
          initializationActualStrictEnvironmentHighComplementKernel n r
            (halfProbabilityStrictTailDegree n r D tolerance)
            tau
            (nonAmplitudeEnvironmentTuple n r z, high)
            {u | radius ≤ ‖sourceInitialAmplitudeL2HilbertEuclideanContinuousLinearMap
              (nonAmplitudeEnvironmentTuple n r z) u‖} ≤
            ENNReal.ofReal
              ((1 / 3 : ℝ) *
                (tolerance + tau * Real.sqrt (((r + 1) *
                  (halfProbabilityStrictTailDegree n r D tolerance + 1) : ℕ) : ℝ)) ^ 2 /
                  radius ^ 2) := by
  let N := initializationComplexDiskLatticeFullHiddenOuterFeatureTailCalibratedMeshChoice
    n r (1 / 4) D
  constructor
  · exact
      (initializationComplexDiskLatticeFullHiddenOuterFeature_halfProbability_logDegree
        n r hn hr hD htolerance).1
  · intro z hz high radius hradius
    exact
      initializationComplexDiskLatticeFullHiddenOuterFeature_generalDelta_fiberMarkovTail
        z high hz hn hD htau
        (by
          simpa only [
            InitializationComplexDiskLatticeFullHiddenOuterFeatureGeneralDeltaDegreeCertificate,
            halfProbabilityStrictTailDegree,
            initializationComplexDiskLatticeFullHiddenOuterFeatureHalfProbabilityLogDegree,
            N
          ]
            using
              initializationComplexDiskLatticeFullHiddenOuterFeatureMeshResolvedDegreeCertificate_of_logDegree
                n r N
                (complexDiskLatticeEnergyThreshold n r ((1 / 4) / 2))
                (initializationComplexDiskLatticeFullHiddenOuterFeatureOutputTailThreshold
                  n
                  N
                  (initializationComplexDiskLatticeFullHiddenEnvelope n 7 N
                    (complexDiskLatticeNodeThreshold r 7 N ((1 / 4) / 2))
                    (complexDiskLatticeEnergyThreshold n r ((1 / 4) / 2))
                    (initializationComplexDiskLatticeFullHiddenBiasThreshold n r (1 / 4)))
                  (1 / 4))
                (initializationComplexDiskLatticeFullHiddenOuterFeatureOuterWeightTailThreshold n r
                  (1 / 4))
                D tolerance htolerance)
        hradius

end

end MMNNTrain
