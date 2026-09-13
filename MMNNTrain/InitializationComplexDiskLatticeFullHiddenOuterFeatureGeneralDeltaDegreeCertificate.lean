import MMNNTrain.InitializationComplexDiskLatticeFullHiddenOuterFeatureTailCalibratedMeshChoiceDegreeCertificate

/-!
For every failure budget at most one, nonzero widths automatically discharge
the five elementary finite union-budget inequalities in the calibrated
radius-seven event.  The mesh-resolved direct-Taylor degree certificate is
still an explicit hypothesis: this is ledger bookkeeping only, with no
width-rate or degree selection.
-/

namespace MMNNTrain

open MeasureTheory ProbabilityTheory Set

noncomputable section

/-- The existing mesh-resolved certificate, specialized only to the canonical
calibrated mesh.  This abbreviation introduces no new degree condition. -/
abbrev InitializationComplexDiskLatticeFullHiddenOuterFeatureGeneralDeltaDegreeCertificate
    (n r : ℕ) (δ D : ℝ) (M : ℕ) (tolerance : ℝ) : Prop :=
  InitializationComplexDiskLatticeFullHiddenOuterFeatureMeshResolvedDegreeCertificate
    n r
    (initializationComplexDiskLatticeFullHiddenOuterFeatureTailCalibratedMeshChoice n r δ D)
    (complexDiskLatticeEnergyThreshold n r (δ / 2))
    (initializationComplexDiskLatticeFullHiddenOuterFeatureOutputTailThreshold n
      (initializationComplexDiskLatticeFullHiddenOuterFeatureTailCalibratedMeshChoice n r δ D)
      (initializationComplexDiskLatticeFullHiddenEnvelope n 7
        (initializationComplexDiskLatticeFullHiddenOuterFeatureTailCalibratedMeshChoice
          n r δ D)
        (complexDiskLatticeNodeThreshold r 7
          (initializationComplexDiskLatticeFullHiddenOuterFeatureTailCalibratedMeshChoice
            n r δ D)
          (δ / 2))
        (complexDiskLatticeEnergyThreshold n r (δ / 2))
        (initializationComplexDiskLatticeFullHiddenBiasThreshold n r δ)) δ)
    (initializationComplexDiskLatticeFullHiddenOuterFeatureOuterWeightTailThreshold n r δ)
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

/-- For `0 < δ ≤ 1`, nonzero widths and the canonical positive mesh discharge
all five finite union-budget conditions.  With any supplied mesh-resolved
degree certificate, the calibrated event therefore has probability at least
`1 - 2 δ` and supplies both direct-Taylor operator bounds. -/
theorem initializationComplexDiskLatticeFullHiddenOuterFeature_generalDelta_degreeCertificate
    (n r : ℕ) (hn : n ≠ 0) (hr : r ≠ 0)
    {δ D : ℝ} (hδ : 0 < δ) (hδone : δ ≤ 1) (hD : 0 < D)
    (M : ℕ) (tolerance : ℝ)
    (hcertificate :
      InitializationComplexDiskLatticeFullHiddenOuterFeatureGeneralDeltaDegreeCertificate
        n r δ D M tolerance) :
    1 - 2 * δ ≤
        (initializationProbabilitySpace n r :
          Measure (InitializationCoordinate n r → ℝ)).real
          (initializationComplexDiskLatticeFullHiddenOuterFeatureTailCalibratedEvent
            n r
            (initializationComplexDiskLatticeFullHiddenOuterFeatureTailCalibratedMeshChoice
              n r δ D)
            δ) ∧
      ∀ z ∈ initializationComplexDiskLatticeFullHiddenOuterFeatureTailCalibratedEvent
          n r
          (initializationComplexDiskLatticeFullHiddenOuterFeatureTailCalibratedMeshChoice
            n r δ D)
          δ,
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
        n r δ D :=
    initializationComplexDiskLatticeFullHiddenOuterFeatureMeshResolutionChoice_pos n r
      (complexDiskLatticeEnergyThreshold n r (δ / 2))
      (initializationComplexDiskLatticeFullHiddenOuterFeatureOuterWeightTailThreshold n r δ)
      D
  have hnodeOne : (1 : ℝ) ≤ complexDiskLatticeNodeTailCount r
      (initializationComplexDiskLatticeFullHiddenOuterFeatureTailCalibratedMeshChoice
        n r δ D) :=
    one_le_complexDiskLatticeNodeTailCount r _ hr
  have hcardOne : (1 : ℝ) ≤ (complexDiskLatticeMesh 7
      (initializationComplexDiskLatticeFullHiddenOuterFeatureTailCalibratedMeshChoice
        n r δ D)).card :=
    one_le_radiusSeven_complexDiskLatticeMesh_card _ hN
  have hnodeBudget : δ / 2 < 8 *
      (complexDiskLatticeNodeTailCount r
        (initializationComplexDiskLatticeFullHiddenOuterFeatureTailCalibratedMeshChoice
          n r δ D) : ℝ) := by
    nlinarith
  have henergyBudget : δ / 2 ≤ 4 * (r : ℝ) * (n : ℝ) := by
    have hprod : (1 : ℝ) ≤ (r : ℝ) * (n : ℝ) :=
      by simpa using mul_le_mul hrOne hnOne (by norm_num) (by positivity)
    nlinarith
  have hbiasBudget : δ ≤ 4 * (r : ℝ) := by
    nlinarith
  have houtputBudget : δ ≤ 8 * (n : ℝ) *
      (complexDiskLatticeMesh 7
        (initializationComplexDiskLatticeFullHiddenOuterFeatureTailCalibratedMeshChoice
          n r δ D)).card := by
    have hprod : (1 : ℝ) ≤ (n : ℝ) *
        (complexDiskLatticeMesh 7
          (initializationComplexDiskLatticeFullHiddenOuterFeatureTailCalibratedMeshChoice
            n r δ D)).card :=
      by simpa using mul_le_mul hnOne hcardOne (by norm_num) (by positivity)
    nlinarith
  have houterBudget : δ ≤ 4 * (n : ℝ) * (r : ℝ) := by
    have hprod : (1 : ℝ) ≤ (n : ℝ) * (r : ℝ) :=
      by simpa using mul_le_mul hnOne hrOne (by norm_num) (by positivity)
    nlinarith
  exact
    initializationComplexDiskLatticeFullHiddenOuterFeature_tailCalibrated_meshChoice_degreeCertificate
      n r hn hr hδ hD hnodeBudget henergyBudget hbiasBudget houtputBudget houterBudget
      M tolerance hcertificate

end

end MMNNTrain
