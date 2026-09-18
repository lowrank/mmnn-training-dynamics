import MMNNTrain.InitializationCauchyPositiveReferenceDeterminantExplicitProbability

/-!
The finite Cauchy source-error event is given an explicit complement bound.
This is stronger than its earlier lower-probability ledger for the purpose of
joining it to other good events: no measurability conversion is required.
-/

namespace MMNNTrain

open MeasureTheory ProbabilityTheory Set

noncomputable section

/-- The complement of the feature-level row-energy Cauchy event is covered by
the four named finite tail charges; the compact fixed block has zero charge. -/
theorem initialization_complexDiskLatticeFullHiddenOuterRowEnergyFeatureGoodEvent_compl_measureReal_le
    (n r : ℕ) (N : ℕ) (nodeBound energyBound biasBound sourceEpsilon sigma : ℝ)
    (hn : n ≠ 0) (hr : r ≠ 0) (hN : 0 < N) (hnodeBound : 0 < nodeBound)
    (henergyBound : 0 ≤ energyBound) (hbiasBound : 0 ≤ biasBound)
    (hsourceEpsilon : 0 ≤ sourceEpsilon) (hsigma : 0 ≤ sigma) :
    (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).real
      (initializationComplexDiskLatticeFullHiddenOuterRowEnergyFeatureGoodEvent
        n r 7 N nodeBound energyBound biasBound sourceEpsilon sigma)ᶜ ≤
      cauchyRowEnergyFailure n r N nodeBound energyBound biasBound sourceEpsilon sigma := by
  let μ : Measure (InitializationCoordinate n r → ℝ) := initializationProbabilitySpace n r
  let energyBad : Set (InitializationCoordinate n r → ℝ) :=
    initializationComplexDiskLatticeEnergyMeshBadEvent n r 7 N nodeBound energyBound
  let biasBad : Set (InitializationCoordinate n r → ℝ) :=
    allHiddenBiasAbsTailEvent n r biasBound
  let outputBad : Set (InitializationCoordinate n r → ℝ) :=
    initializationComplexDiskLatticeFullHiddenAllOutputNormTailEvent
      n r 7 N nodeBound energyBound biasBound sourceEpsilon
  let outerBad : Set (InitializationCoordinate n r → ℝ) :=
    allOuterWeightRowEnergyTailEvent n r sigma
  let supportBad : Set (InitializationCoordinate n r → ℝ) :=
    (allUniformFixedBlockEvent n r)ᶜ
  have henergyENN : μ energyBad ≤
      initializationComplexDiskLatticeEnergyFailureBudget n r 7 N nodeBound energyBound := by
    simpa only [μ, energyBad] using
      initialization_complexDiskLattice_energyMeshBadEvent_measure_le_failureBudget
        n r 7 N hn hnodeBound henergyBound
  have henergyBudget_ne_top :
      initializationComplexDiskLatticeEnergyFailureBudget n r 7 N nodeBound energyBound ≠ ∞ := by
    unfold initializationComplexDiskLatticeEnergyFailureBudget
    apply ENNReal.add_ne_top.mpr
    constructor
    · apply ENNReal.sum_ne_top.mpr
      intro ξ _
      apply ENNReal.sum_ne_top.mpr
      intro i _
      exact ENNReal.ofReal_ne_top
    · exact ENNReal.ofReal_ne_top
  have henergy : μ.real energyBad ≤
      (initializationComplexDiskLatticeEnergyFailureBudget
        n r 7 N nodeBound energyBound).toReal := by
    change (μ energyBad).toReal ≤
      (initializationComplexDiskLatticeEnergyFailureBudget
        n r 7 N nodeBound energyBound).toReal
    exact ENNReal.toReal_le_toReal (measure_ne_top _ _) henergyBudget_ne_top |>.mpr henergyENN
  have hbias : μ.real biasBad ≤
      2 * (r : ℝ) * Real.exp (-biasBound ^ 2 / (2 * (trainableVariance n : ℝ))) := by
    simpa only [μ, biasBad] using
      initialization_allHiddenBias_absTail_measureReal_le_two_mul_r_mul_exp n r hbiasBound
  let outputCharge : ℝ := 4 * Real.exp (-((sourceEpsilon / 2) ^ 2) /
    (2 * ((initializationComplexDiskLatticeFullHiddenEnvelope
      n 7 N nodeBound energyBound biasBound) ^ 2 / 3)))
  have houtENN : μ outputBad ≤ (n : ENNReal) *
      ((complexDiskLatticeMesh 7 N).card : ENNReal) * ENNReal.ofReal outputCharge := by
    simpa only [μ, outputBad, outputCharge] using
      initialization_complexDiskLatticeFullHiddenAllOutputNormTail_measure_le
        n r 7 nodeBound energyBound biasBound N hr (by norm_num) hN hnodeBound hbiasBound
          hsourceEpsilon
  have hout : μ.real outputBad ≤
      (n : ℝ) * (complexDiskLatticeMesh 7 N).card * outputCharge := by
    change (μ outputBad).toReal ≤
      (n : ℝ) * (complexDiskLatticeMesh 7 N).card * outputCharge
    calc
      (μ outputBad).toReal ≤ ((n : ENNReal) *
          ((complexDiskLatticeMesh 7 N).card : ENNReal) * ENNReal.ofReal outputCharge).toReal :=
        ENNReal.toReal_mono
          (ENNReal.mul_ne_top
            (ENNReal.mul_ne_top ENNReal.coe_ne_top ENNReal.coe_ne_top)
            ENNReal.ofReal_ne_top) houtENN
      _ = (n : ℝ) * (complexDiskLatticeMesh 7 N).card * outputCharge := by
        rw [ENNReal.toReal_mul, ENNReal.toReal_mul,
          ENNReal.toReal_ofReal (by positivity)]
        simp
  have houter : μ.real outerBad ≤
      2 * (n : ℝ) * (r : ℝ) * Real.exp (-(3 * sigma / 2)) := by
    simpa only [μ, outerBad] using
      initialization_allOuterWeight_row_energy_tail_measureReal_le_two_mul_n_mul_r_mul_exp
        n r hr hsigma
  have hsupport : ∀ᵐ z ∂μ, z ∈ allUniformFixedBlockEvent n r := by
    simpa only [μ] using ae_mem_allUniformFixedBlockEvent n r
  have hsupport_zero : μ.real supportBad = 0 := by
    change (μ (allUniformFixedBlockEvent n r)ᶜ).toReal = 0
    have hnull : μ (allUniformFixedBlockEvent n r)ᶜ = 0 := by
      simpa only [Set.mem_compl_iff, not_not] using (ae_iff.mp hsupport)
    rw [hnull]
    rfl
  have hsubset :
      (initializationComplexDiskLatticeFullHiddenOuterRowEnergyFeatureGoodEvent
        n r 7 N nodeBound energyBound biasBound sourceEpsilon sigma)ᶜ ⊆
        energyBad ∪ (biasBad ∪ (outputBad ∪ (outerBad ∪ supportBad))) := by
    intro z hz
    change z ∉ initializationComplexDiskLatticeFullHiddenOuterRowEnergyGoodEvent
      n r 7 N nodeBound energyBound biasBound sourceEpsilon sigma ∩
        allUniformFixedBlockEvent n r at hz
    by_cases hsupp : z ∈ allUniformFixedBlockEvent n r
    · have hrowbad : z ∉ initializationComplexDiskLatticeFullHiddenOuterRowEnergyGoodEvent
          n r 7 N nodeBound energyBound biasBound sourceEpsilon sigma := by
        intro hrow
        exact hz ⟨hrow, hsupp⟩
      by_cases houterBad : z ∈ outerBad
      · exact Or.inr (Or.inr (Or.inr (Or.inl houterBad)))
      by_cases houtBad : z ∈ outputBad
      · exact Or.inr (Or.inr (Or.inl houtBad))
      have hfullbad : z ∉ initializationComplexDiskLatticeFullHiddenGoodEvent
          n r 7 N nodeBound energyBound biasBound := by
        intro hfull
        apply hrowbad
        exact ⟨⟨hfull, houtBad⟩, houterBad⟩
      by_cases hbiasBad : z ∈ biasBad
      · exact Or.inr (Or.inl hbiasBad)
      have henergyGoodbad : z ∉ initializationComplexDiskLatticeEnergyGoodEvent
          n r 7 N nodeBound energyBound := by
        intro henergyGood
        apply hfullbad
        exact ⟨henergyGood, hbiasBad⟩
      by_cases henergyBad : z ∈ energyBad
      · exact Or.inl henergyBad
      have hfrequency :
          initializationUniformFixedBlock n r z ∈ uniformFixedBlockInnerFrequencyUnitEvent n := by
        change (∀ j : Fin n, z (.innerFrequency j) ∈ Set.Icc (-1 : ℝ) 1) ∧
          (∀ j : Fin n, z (.innerPhase j) ∈ Set.Icc (-1 : ℝ) 1) ∧
            ∀ k : Fin n, z (.outerBias k) ∈ Set.Icc (-Real.pi) Real.pi at hsupp
        change ∀ j : Fin n, |z (.innerFrequency j)| ≤ 1
        intro j
        exact abs_le.mpr (hsupp.1 j)
      exact False.elim (henergyGoodbad ⟨hfrequency, henergyBad⟩)
    · exact Or.inr (Or.inr (Or.inr (Or.inr hsupp)))
  calc
    μ.real
        (initializationComplexDiskLatticeFullHiddenOuterRowEnergyFeatureGoodEvent
          n r 7 N nodeBound energyBound biasBound sourceEpsilon sigma)ᶜ ≤
        μ.real (energyBad ∪ (biasBad ∪ (outputBad ∪ (outerBad ∪ supportBad))) ) :=
      measureReal_mono hsubset (measure_ne_top _ _)
    _ ≤ μ.real energyBad + μ.real (biasBad ∪ (outputBad ∪ (outerBad ∪ supportBad))) :=
      measureReal_union_le _ _
    _ ≤ μ.real energyBad +
        (μ.real biasBad + μ.real (outputBad ∪ (outerBad ∪ supportBad))) := by
      gcongr
      exact measureReal_union_le _ _
    _ ≤ μ.real energyBad +
        (μ.real biasBad + (μ.real outputBad + μ.real (outerBad ∪ supportBad))) := by
      gcongr
      exact measureReal_union_le _ _
    _ ≤ μ.real energyBad +
        (μ.real biasBad + (μ.real outputBad + (μ.real outerBad + μ.real supportBad))) := by
      gcongr
      exact measureReal_union_le _ _
    _ ≤ (initializationComplexDiskLatticeEnergyFailureBudget
          n r 7 N nodeBound energyBound).toReal +
        (2 * (r : ℝ) * Real.exp (-biasBound ^ 2 / (2 * (trainableVariance n : ℝ))) +
          ((n : ℝ) * (complexDiskLatticeMesh 7 N).card * outputCharge +
            (2 * (n : ℝ) * (r : ℝ) * Real.exp (-(3 * sigma / 2)) + 0))) := by
      gcongr
    _ = cauchyRowEnergyFailure n r N nodeBound energyBound biasBound sourceEpsilon sigma := by
      unfold cauchyRowEnergyFailure outputCharge
      ring

end

end MMNNTrain
