import MMNNTrain.Initialization.Compression.ComplexAnalytic.InitializationComplexDiskLatticeFullHiddenOuterFeatureTailCalibration
import MMNNTrain.Initialization.Compression.ComplexAnalytic.InitializationComplexDiskLatticeFullHiddenOuterFeatureMeshResolvedDegreeCertificate

/-!
The calibrated radius-seven outer-feature event and the mesh-resolved
direct-Taylor degree certificate have complementary roles: the former spends
the finite probability ledger, while the latter gives deterministic source
operator bounds on that event.  This file records their exact conjunction.
It deliberately makes no choice of mesh, width, or failure probability.
-/

namespace MMNNTrain

open MeasureTheory ProbabilityTheory Set

noncomputable section

/-- The radius-seven outer-feature event with the node, energy, bias, output,
and outer-weight thresholds fixed by the existing `δ`-budget calibrations. -/
def initializationComplexDiskLatticeFullHiddenOuterFeatureTailCalibratedEvent
    (n r N : ℕ) (δ : ℝ) : Set (InitializationCoordinate n r → ℝ) :=
  initializationComplexDiskLatticeFullHiddenOuterFeatureGoodEvent n r 7 N
    (complexDiskLatticeNodeThreshold r 7 N (δ / 2))
    (complexDiskLatticeEnergyThreshold n r (δ / 2))
    (initializationComplexDiskLatticeFullHiddenBiasThreshold n r δ)
    (initializationComplexDiskLatticeFullHiddenOuterFeatureOutputTailThreshold n N
      (initializationComplexDiskLatticeFullHiddenEnvelope n 7 N
        (complexDiskLatticeNodeThreshold r 7 N (δ / 2))
        (complexDiskLatticeEnergyThreshold n r (δ / 2))
        (initializationComplexDiskLatticeFullHiddenBiasThreshold n r δ)) δ)
    (initializationComplexDiskLatticeFullHiddenOuterFeatureOuterWeightTailThreshold n r δ)

/-- The calibrated radius-seven event has probability at least `1 - 2δ`, and
on every sample in it a mesh-resolved degree certificate controls both the
source direct-Taylor error operator and its direct-Taylor null sector.  Every
finite tail charge is displayed among the hypotheses; no asymptotic parameter
selection is performed here. -/
theorem initializationComplexDiskLatticeFullHiddenOuterFeature_tailCalibrated_meshResolvedDegreeCertificate
    (n r N : ℕ) (hn : n ≠ 0) (hr : r ≠ 0) (hN : 0 < N)
    {δ : ℝ} (hδ : 0 < δ)
    (hnodeBudget : δ / 2 < 8 * (complexDiskLatticeNodeTailCount r N : ℝ))
    (henergyBudget : δ / 2 ≤ 4 * (r : ℝ) * (n : ℝ))
    (hbiasBudget : δ ≤ 4 * (r : ℝ))
    (houtputBudget : δ ≤ 8 * (n : ℝ) * (complexDiskLatticeMesh 7 N).card)
    (houterBudget : δ ≤ 4 * (n : ℝ) * (r : ℝ))
    (D : ℝ) (M : ℕ) (tolerance : ℝ)
    (hresolution :
      InitializationComplexDiskLatticeFullHiddenOuterFeatureMeshResolution n r N
        (complexDiskLatticeEnergyThreshold n r (δ / 2))
        (initializationComplexDiskLatticeFullHiddenOuterFeatureOuterWeightTailThreshold n r δ)
        D)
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
        D M tolerance) :
    1 - 2 * δ ≤
        (initializationProbabilitySpace n r :
          Measure (InitializationCoordinate n r → ℝ)).real
          (initializationComplexDiskLatticeFullHiddenOuterFeatureTailCalibratedEvent
            n r N δ) ∧
      ∀ z ∈ initializationComplexDiskLatticeFullHiddenOuterFeatureTailCalibratedEvent
          n r N δ,
        ‖sourceInitialAmplitudeDirectTaylorEuclideanError
            (nonAmplitudeEnvironmentTuple n r z) M‖ ≤ tolerance ∧
          ‖(sourceInitialAmplitudeL2HilbertEuclideanContinuousLinearMap
              (nonAmplitudeEnvironmentTuple n r z)).comp
              (sourceDirectTaylorNullSingularProjection
                (nonAmplitudeEnvironmentTuple n r z) M)‖ ≤ tolerance := by
  constructor
  · simpa only [initializationComplexDiskLatticeFullHiddenOuterFeatureTailCalibratedEvent]
      using
        initializationComplexDiskLatticeFullHiddenOuterFeatureGoodEvent_radiusSeven_measureReal_lower_tail_calibrated
          n r N hn hr hN hδ hnodeBudget henergyBudget hbiasBudget houtputBudget houterBudget
  · intro z hz
    have hz' : z ∈ initializationComplexDiskLatticeFullHiddenOuterFeatureGoodEvent n r 7 N
        (complexDiskLatticeNodeThreshold r 7 N (δ / 2))
        (complexDiskLatticeEnergyThreshold n r (δ / 2))
        (initializationComplexDiskLatticeFullHiddenBiasThreshold n r δ)
        (initializationComplexDiskLatticeFullHiddenOuterFeatureOutputTailThreshold n N
          (initializationComplexDiskLatticeFullHiddenEnvelope n 7 N
            (complexDiskLatticeNodeThreshold r 7 N (δ / 2))
            (complexDiskLatticeEnergyThreshold n r (δ / 2))
            (initializationComplexDiskLatticeFullHiddenBiasThreshold n r δ)) δ)
        (initializationComplexDiskLatticeFullHiddenOuterFeatureOuterWeightTailThreshold n r δ) := by
      simpa only [initializationComplexDiskLatticeFullHiddenOuterFeatureTailCalibratedEvent] using hz
    have hW : 0 ≤
        initializationComplexDiskLatticeFullHiddenOuterFeatureOuterWeightTailThreshold n r δ :=
      Real.sqrt_nonneg _
    constructor
    · exact
        initializationComplexDiskLatticeFullHiddenOuterFeatureGoodEvent_opNorm_sourceInitialAmplitudeDirectTaylorEuclideanError_le_of_meshResolvedDegreeCertificate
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
          D z hN hz' M tolerance hn hW hresolution hcertificate
    · exact
        initializationComplexDiskLatticeFullHiddenOuterFeatureGoodEvent_opNorm_sourceInitialAmplitudeL2HilbertEuclideanContinuousLinearMap_comp_sourceDirectTaylorNullSingularProjection_le_of_meshResolvedDegreeCertificate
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
          D z hN hz' M tolerance hn hW hresolution hcertificate

end

end MMNNTrain
