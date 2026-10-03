import MMNNTrain.Initialization.Compression.ComplexAnalytic.InitializationComplexDiskLatticeFullHiddenOuterFeatureTailCalibratedMeshChoiceDegreeCertificate

/-!
The calibrated outer-feature event exposes five elementary finite
union-budget side conditions.  At the fixed failure budget `δ = 1 / 4`, all
five follow from nonzero widths and the nonempty radius-seven mesh.  This
file packages that deliberately constant-probability specialization; it does
not choose a degree or establish an asymptotic rate.
-/

namespace MMNNTrain

open MeasureTheory ProbabilityTheory Set

noncomputable section

/-- The mesh-resolved Cauchy certificate at the fixed failure budget
`δ = 1 / 4`. -/
abbrev InitializationComplexDiskLatticeFullHiddenOuterFeatureHalfProbabilityDegreeCertificate
    (n r : ℕ) (D : ℝ) (M : ℕ) (tolerance : ℝ) : Prop :=
  InitializationComplexDiskLatticeFullHiddenOuterFeatureMeshResolvedDegreeCertificate
    n r
    (initializationComplexDiskLatticeFullHiddenOuterFeatureTailCalibratedMeshChoice
      n r (1 / 4) D)
    (complexDiskLatticeEnergyThreshold n r ((1 / 4) / 2))
    (initializationComplexDiskLatticeFullHiddenOuterFeatureOutputTailThreshold n
      (initializationComplexDiskLatticeFullHiddenOuterFeatureTailCalibratedMeshChoice
        n r (1 / 4) D)
      (initializationComplexDiskLatticeFullHiddenEnvelope n 7
        (initializationComplexDiskLatticeFullHiddenOuterFeatureTailCalibratedMeshChoice
          n r (1 / 4) D)
        (complexDiskLatticeNodeThreshold r 7
          (initializationComplexDiskLatticeFullHiddenOuterFeatureTailCalibratedMeshChoice
            n r (1 / 4) D)
          ((1 / 4) / 2))
        (complexDiskLatticeEnergyThreshold n r ((1 / 4) / 2))
        (initializationComplexDiskLatticeFullHiddenBiasThreshold n r (1 / 4)))
      (1 / 4))
    (initializationComplexDiskLatticeFullHiddenOuterFeatureOuterWeightTailThreshold n r
      (1 / 4))
    D M tolerance

private theorem one_le_complexDiskLatticeNodeTailCount (r N : ℕ) (hr : r ≠ 0) :
    (1 : ℝ) ≤ complexDiskLatticeNodeTailCount r N := by
  have hcount : 0 < complexDiskLatticeNodeTailCount r N := by
    unfold complexDiskLatticeNodeTailCount
    positivity
  exact_mod_cast Nat.succ_le_of_lt hcount

private theorem one_le_radiusSeven_complexDiskLatticeMesh_card (N : ℕ) (hN : 0 < N) :
    (1 : ℝ) ≤ (complexDiskLatticeMesh 7 N).card := by
  obtain ⟨ξ, hξ, _⟩ := complexDiskLatticeMesh_covers (R := (7 : ℝ))
    (by norm_num) hN 0 (by norm_num)
  exact_mod_cast Nat.succ_le_of_lt (Finset.card_pos.mpr ⟨ξ, hξ⟩)

/-- At nonzero widths, the canonical mesh and a mesh-resolved degree
certificate give a literal half-probability event on which both source
direct-Taylor operator bounds hold. -/
theorem initializationComplexDiskLatticeFullHiddenOuterFeature_halfProbability_degreeCertificate
    (n r : ℕ) (hn : n ≠ 0) (hr : r ≠ 0) {D : ℝ} (hD : 0 < D)
    (M : ℕ) (tolerance : ℝ)
    (hcertificate :
      InitializationComplexDiskLatticeFullHiddenOuterFeatureHalfProbabilityDegreeCertificate
        n r D M tolerance) :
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
        ‖sourceInitialAmplitudeDirectTaylorEuclideanError
            (nonAmplitudeEnvironmentTuple n r z) M‖ ≤ tolerance ∧
          ‖(sourceInitialAmplitudeL2HilbertEuclideanContinuousLinearMap
              (nonAmplitudeEnvironmentTuple n r z)).comp
              (sourceDirectTaylorNullSingularProjection
                (nonAmplitudeEnvironmentTuple n r z) M)‖ ≤ tolerance := by
  have hnOne : (1 : ℝ) ≤ n := by
    exact_mod_cast Nat.succ_le_of_lt (Nat.pos_of_ne_zero hn)
  have hrOne : (1 : ℝ) ≤ r := by
    exact_mod_cast Nat.succ_le_of_lt (Nat.pos_of_ne_zero hr)
  have hN : 0 <
      initializationComplexDiskLatticeFullHiddenOuterFeatureTailCalibratedMeshChoice
        n r (1 / 4) D :=
    initializationComplexDiskLatticeFullHiddenOuterFeatureMeshResolutionChoice_pos n r
      (complexDiskLatticeEnergyThreshold n r ((1 / 4) / 2))
      (initializationComplexDiskLatticeFullHiddenOuterFeatureOuterWeightTailThreshold
        n r (1 / 4)) D
  have hnodeOne : (1 : ℝ) ≤ complexDiskLatticeNodeTailCount r
      (initializationComplexDiskLatticeFullHiddenOuterFeatureTailCalibratedMeshChoice
        n r (1 / 4) D) :=
    one_le_complexDiskLatticeNodeTailCount r _ hr
  have hcardOne : (1 : ℝ) ≤ (complexDiskLatticeMesh 7
      (initializationComplexDiskLatticeFullHiddenOuterFeatureTailCalibratedMeshChoice
        n r (1 / 4) D)).card :=
    one_le_radiusSeven_complexDiskLatticeMesh_card _ hN
  have hnodeBudget : (1 / 4 : ℝ) / 2 < 8 *
      (complexDiskLatticeNodeTailCount r
        (initializationComplexDiskLatticeFullHiddenOuterFeatureTailCalibratedMeshChoice
          n r (1 / 4) D) : ℝ) := by
    nlinarith
  have henergyBudget : (1 / 4 : ℝ) / 2 ≤ 4 * (r : ℝ) * (n : ℝ) := by
    nlinarith [mul_le_mul hnOne hrOne (by norm_num : (0 : ℝ) ≤ 1)
      (by positivity : (0 : ℝ) ≤ n)]
  have hbiasBudget : (1 / 4 : ℝ) ≤ 4 * (r : ℝ) := by
    nlinarith
  have houtputBudget : (1 / 4 : ℝ) ≤ 8 * (n : ℝ) *
      (complexDiskLatticeMesh 7
        (initializationComplexDiskLatticeFullHiddenOuterFeatureTailCalibratedMeshChoice
          n r (1 / 4) D)).card := by
    nlinarith [mul_le_mul hnOne hcardOne (by norm_num : (0 : ℝ) ≤ 1)
      (by positivity : (0 : ℝ) ≤ n)]
  have houterBudget : (1 / 4 : ℝ) ≤ 4 * (n : ℝ) * (r : ℝ) := by
    nlinarith [mul_le_mul hnOne hrOne (by norm_num : (0 : ℝ) ≤ 1)
      (by positivity : (0 : ℝ) ≤ n)]
  convert
    initializationComplexDiskLatticeFullHiddenOuterFeature_tailCalibrated_meshChoice_degreeCertificate
      n r hn hr (show (0 : ℝ) < 1 / 4 by norm_num) hD hnodeBudget henergyBudget
      hbiasBudget houtputBudget houterBudget M tolerance hcertificate using 1
  all_goals norm_num

end

end MMNNTrain
