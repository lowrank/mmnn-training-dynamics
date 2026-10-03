import MMNNTrain.Initialization.Compression.ComplexAnalytic.InitializationComplexDiskLatticeFullHiddenOuterFeatureTailCalibratedMeshChoiceDegreeCertificate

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

/-- A positive radius-seven mesh and `δ ≤ 1` automatically meet all five
finite union-budget side conditions. -/
theorem complexDiskLattice_radiusSeven_unionBudgets_of_le_one
    (n r N : ℕ) (hn : n ≠ 0) (hr : r ≠ 0) (hN : 0 < N)
    {δ : ℝ} (hδone : δ ≤ 1) :
    δ / 2 < 8 * (complexDiskLatticeNodeTailCount r N : ℝ) ∧
    δ / 2 ≤ 4 * (r : ℝ) * (n : ℝ) ∧
    δ ≤ 4 * (r : ℝ) ∧
    δ ≤ 8 * (n : ℝ) * (complexDiskLatticeMesh 7 N).card ∧
    δ ≤ 4 * (n : ℝ) * (r : ℝ) := by
  have hnOne : (1 : ℝ) ≤ n := by
    exact_mod_cast Nat.succ_le_of_lt (Nat.pos_of_ne_zero hn)
  have hrOne : (1 : ℝ) ≤ r := by
    exact_mod_cast Nat.succ_le_of_lt (Nat.pos_of_ne_zero hr)
  have hnodeOne : (1 : ℝ) ≤ complexDiskLatticeNodeTailCount r N :=
    one_le_complexDiskLatticeNodeTailCount r N hr
  have hcardOne : (1 : ℝ) ≤ (complexDiskLatticeMesh 7 N).card :=
    one_le_radiusSeven_complexDiskLatticeMesh_card N hN
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · nlinarith
  · have hprod : (1 : ℝ) ≤ (r : ℝ) * (n : ℝ) :=
      by simpa using mul_le_mul hrOne hnOne (by norm_num) (by positivity)
    nlinarith
  · nlinarith
  · have hprod : (1 : ℝ) ≤ (n : ℝ) *
        (complexDiskLatticeMesh 7 N).card :=
      by simpa using mul_le_mul hnOne hcardOne (by norm_num) (by positivity)
    nlinarith
  · have hprod : (1 : ℝ) ≤ (n : ℝ) * (r : ℝ) :=
      by simpa using mul_le_mul hnOne hrOne (by norm_num) (by positivity)
    nlinarith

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
  have hN : 0 <
      initializationComplexDiskLatticeFullHiddenOuterFeatureTailCalibratedMeshChoice
        n r δ D :=
    initializationComplexDiskLatticeFullHiddenOuterFeatureMeshResolutionChoice_pos n r
      (complexDiskLatticeEnergyThreshold n r (δ / 2))
      (initializationComplexDiskLatticeFullHiddenOuterFeatureOuterWeightTailThreshold n r δ)
      D
  obtain ⟨hnodeBudget, henergyBudget, hbiasBudget, houtputBudget,
    houterBudget⟩ := complexDiskLattice_radiusSeven_unionBudgets_of_le_one
      n r _ hn hr hN hδone
  exact
    initializationComplexDiskLatticeFullHiddenOuterFeature_tailCalibrated_meshChoice_degreeCertificate
      n r hn hr hδ hD hnodeBudget henergyBudget hbiasBudget houtputBudget houterBudget
      M tolerance hcertificate

#print axioms complexDiskLattice_radiusSeven_unionBudgets_of_le_one

end

end MMNNTrain
