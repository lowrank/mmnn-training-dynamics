import MMNNTrain.Initialization.Covariance.InitializationOuterFeatureMatrixFiberGaussianChordReferenceTailFiveMean
import MMNNTrain.Initialization.Covariance.InitializationOuterFeatureMatrixFiberGaussianChordRelativeBandRadiusEnvelopeGrid
import MMNNTrain.Initialization.Fields.Uniform.InitializationUniformFixedBlockGaussianChordProfileRadiusEnvelope

/-!
The compactified continuation of the rank-calibrated relative Gaussian-chord
tail.  A supplied gridwise profile-radius budget converts its varying
fixed-pair threshold to the existing uniform mesh threshold.
-/

namespace MMNNTrain

open MeasureTheory ProbabilityTheory Set

noncomputable section

/-- A uniform grid tolerance dominates the pairwise relative-band thresholds. -/
theorem initialization_referenceAbsTailSourceGrid_subset_relativeBandReferenceTail
    {n r : ℕ} (sites : Finset ℝ) (delta eta deviation : ℝ)
    (hthreshold : ∀ x ∈ sites, ∀ y ∈ sites,
      2 * delta / 9 +
        initializationUniformFixedBlockGaussianChordProfileReferenceTailRadius n r x y eta ≤
          deviation) :
    initializationOuterFeatureMatrixFiberGaussianChordReferenceAbsTailSourceGridEvent
      n r sites deviation ⊆
      initializationOuterFeatureMatrixFiberGaussianChordRelativeBandReferenceTailSourceGridEvent
        n r sites delta eta := by
  intro z hz
  simp only [initializationOuterFeatureMatrixFiberGaussianChordReferenceAbsTailSourceGridEvent,
    initializationOuterFeatureMatrixFiberGaussianChordReferenceAbsTailEvent,
    initializationOuterFeatureMatrixFiberGaussianChordRelativeBandReferenceTailSourceGridEvent,
    finiteSourceGridBadEvent, Set.mem_iUnion, Set.mem_ofPred_eq] at hz ⊢
  rcases hz with ⟨x, hx, y, hfar⟩
  refine ⟨x, hx, y, ?_⟩
  exact lt_of_le_of_lt (hthreshold x hx y y.property) hfar

/-- The relative-band grid complement supplies the existing compactified
reference-tail complement when its profile-radius budget is available. -/
theorem not_mem_referenceAbsTailCompactifiedEvent_of_not_mem_relativeBandReferenceTail
    {n r N : ℕ} (hn : n ≠ 0) (hN : 0 < N)
    (z : InitializationCoordinate n r → ℝ) {delta eta deviation tau : ℝ} (htau : 0 ≤ tau)
    (hfrequency : z ∈ allInnerFrequencyUnitEvent n r)
    (henergyTail : z ∉ allHiddenWeightRowEnergyTailEvent n r tau)
    (hgrid : z ∉
      initializationOuterFeatureMatrixFiberGaussianChordRelativeBandReferenceTailSourceGridEvent
        n r (compactifiedChordSourceGrid N) delta eta)
    (hthreshold : ∀ x ∈ compactifiedChordSourceGrid N,
      ∀ y ∈ compactifiedChordSourceGrid N,
        2 * delta / 9 +
          initializationUniformFixedBlockGaussianChordProfileReferenceTailRadius n r x y eta ≤
            deviation) :
    z ∉ initializationOuterFeatureMatrixFiberGaussianChordReferenceAbsTailCompactifiedEvent
      n r N deviation tau := by
  apply not_mem_initializationOuterFeatureMatrixFiberGaussianChordReferenceAbsTailCompactifiedEvent
    hn hN z htau hfrequency henergyTail
  intro hold
  apply hgrid
  exact initialization_referenceAbsTailSourceGrid_subset_relativeBandReferenceTail
    (compactifiedChordSourceGrid N) delta eta deviation hthreshold hold

/-- The rank-calibrated relative-band tail controls the same compactified
reference event, plus only the existing all-row energy charge. -/
theorem relativeBandReferenceTail_compactified_measureReal_le
    {n r N : ℕ} (k : Fin n) (hn : n ≠ 0) (hr : 0 < r) (hN : 0 < N)
    (delta eta deviation tau : ℝ) (hdelta : 0 ≤ delta) (hdelta_lt_one : delta < 1)
    (hdelta_rank : 2 / (9 * (r : ℝ) + 2) ≤ delta) (heta : 0 ≤ eta) (htau : 0 ≤ tau)
    (hthreshold : ∀ x ∈ compactifiedChordSourceGrid N,
      ∀ y ∈ compactifiedChordSourceGrid N,
        2 * delta / 9 +
          initializationUniformFixedBlockGaussianChordProfileReferenceTailRadius n r x y eta ≤
            deviation) :
    (initializationProbabilitySpace n r :
      Measure (InitializationCoordinate n r → ℝ)).real
      (initializationOuterFeatureMatrixFiberGaussianChordReferenceAbsTailCompactifiedEvent
        n r N deviation tau) ≤
      ((N + 1 : ℕ) : ℝ) ^ 2 *
          initializationOuterFeatureMatrixFiberGaussianChordRelativeBandReferenceTailRankCharge
            n r delta eta +
        2 * (r : ℝ) * (n : ℝ) * Real.exp (-(3 * tau / 2)) := by
  let μ : Measure (InitializationCoordinate n r → ℝ) := initializationProbabilitySpace n r
  let continuum :=
    initializationOuterFeatureMatrixFiberGaussianChordReferenceAbsTailCompactifiedEvent n r N
      deviation tau
  let grid :=
    initializationOuterFeatureMatrixFiberGaussianChordRelativeBandReferenceTailSourceGridEvent n r
      (compactifiedChordSourceGrid N) delta eta
  let energy := allHiddenWeightRowEnergyTailEvent n r tau
  let supported : Set (InitializationCoordinate n r → ℝ) :=
    Set.inter (allInnerFrequencyUnitEvent n r) continuum
  have hae : continuum =ᵐ[μ] supported := by
    filter_upwards [ae_mem_allInnerFrequencyUnitEvent n r] with z hz
    apply propext
    constructor
    · exact fun h ↦ ⟨hz, h⟩
    · exact fun h ↦ h.2
  have hsubset : supported ⊆ energy ∪ grid := by
    intro z hz
    rcases hz with ⟨hfrequency, hcontinuum⟩
    by_cases henergy : z ∈ energy
    · exact Or.inl henergy
    right
    by_contra hgrid
    exact (not_mem_referenceAbsTailCompactifiedEvent_of_not_mem_relativeBandReferenceTail
      hn hN z htau hfrequency henergy hgrid hthreshold) hcontinuum
  have hgridBound : μ.real grid ≤
      ((N + 1 : ℕ) : ℝ) ^ 2 *
        initializationOuterFeatureMatrixFiberGaussianChordRelativeBandReferenceTailRankCharge
          n r delta eta := by
    dsimp only [μ, grid]
    exact initialization_relativeBandReferenceTail_compactifiedGrid_measureReal_le
      k hr delta eta hdelta hdelta_lt_one hdelta_rank heta hN
  have henergyBound : μ.real energy ≤
      2 * (r : ℝ) * (n : ℝ) * Real.exp (-(3 * tau / 2)) := by
    dsimp only [μ, energy]
    exact initialization_allHiddenWeight_row_energy_tail_measureReal_le_two_mul_r_mul_n_mul_exp
      n r hn htau
  change μ.real continuum ≤ _
  rw [measureReal_congr hae]
  calc
    μ.real supported ≤ μ.real (energy ∪ grid) :=
      measureReal_mono hsubset (measure_ne_top _ _)
    _ ≤ μ.real energy + μ.real grid := measureReal_union_le _ _
    _ ≤ _ := by simpa only [add_comm] using add_le_add henergyBound hgridBound

/-- The deterministic compactified tolerance obtained from the global
profile-radius envelope. -/
def initializationOuterFeatureMatrixFiberGaussianChordRelativeBandProfileMeshDeviation
    (n : ℕ) (delta eta : ℝ) : ℝ :=
  2 * delta / 9 + eta / (18 * (n : ℝ)) +
    Real.exp (-eta ^ 2 / (2 * ∑ _j ∈ (Finset.univ : Finset (Fin n)),
      boundedIntervalSubgaussianVariance 0 4))

/-- The relative-band compactified tail needs no supplied pairwise
profile-radius budget: the compiled global Lipschitz--Hoeffding envelope
provides its explicit mesh deviation. -/
theorem relativeBandReferenceTail_compactified_measureReal_le_of_profileRadiusEnvelope
    {n r N : ℕ} (k : Fin n) (hn : n ≠ 0) (hr : 0 < r) (hN : 0 < N)
    (delta eta tau : ℝ) (hdelta : 0 ≤ delta) (hdelta_lt_one : delta < 1)
    (hdelta_rank : 2 / (9 * (r : ℝ) + 2) ≤ delta) (heta : 0 ≤ eta) (htau : 0 ≤ tau) :
    (initializationProbabilitySpace n r :
      Measure (InitializationCoordinate n r → ℝ)).real
      (initializationOuterFeatureMatrixFiberGaussianChordReferenceAbsTailCompactifiedEvent
        n r N
          (initializationOuterFeatureMatrixFiberGaussianChordRelativeBandProfileMeshDeviation
            n delta eta) tau) ≤
      ((N + 1 : ℕ) : ℝ) ^ 2 *
          initializationOuterFeatureMatrixFiberGaussianChordRelativeBandReferenceTailRankCharge
            n r delta eta +
        2 * (r : ℝ) * (n : ℝ) * Real.exp (-(3 * tau / 2)) := by
  apply relativeBandReferenceTail_compactified_measureReal_le
    k hn hr hN delta eta
      (initializationOuterFeatureMatrixFiberGaussianChordRelativeBandProfileMeshDeviation
        n delta eta) tau hdelta hdelta_lt_one hdelta_rank heta htau
  intro x _ y _
  unfold initializationOuterFeatureMatrixFiberGaussianChordRelativeBandProfileMeshDeviation
  calc
    2 * delta / 9 +
        initializationUniformFixedBlockGaussianChordProfileReferenceTailRadius n r x y eta ≤
        2 * delta / 9 +
          (eta / (18 * (n : ℝ)) +
            Real.exp (-eta ^ 2 / (2 * ∑ _j ∈ (Finset.univ : Finset (Fin n)),
              boundedIntervalSubgaussianVariance 0 4))) := by
          gcongr
          exact initializationUniformFixedBlockGaussianChordProfileReferenceTailRadius_le_eta_div
            hn hr x y eta heta
    _ = _ := by ring

/-- The compactified relative-band ledger controls every five-mode reference
entrywise neighborhood satisfying the already compiled mesh budget. -/
theorem relativeBandReferenceTail_fiveMeanEvent_compl_measureReal_le
    {n r N : ℕ} (k : Fin n) (hn : n ≠ 0) (hr : 0 < r) (hN : 0 < N)
    (delta eta deviation tau : ℝ) (hdelta : 0 ≤ delta) (hdelta_lt_one : delta < 1)
    (hdelta_rank : 2 / (9 * (r : ℝ) + 2) ≤ delta) (heta : 0 ≤ eta) (htau : 0 ≤ tau)
    (hdeviation : 0 ≤ deviation)
    (hthreshold : ∀ x ∈ compactifiedChordSourceGrid N,
      ∀ y ∈ compactifiedChordSourceGrid N,
        2 * delta / 9 +
          initializationUniformFixedBlockGaussianChordProfileReferenceTailRadius n r x y eta ≤
            deviation)
    (rho : Matrix (Fin 5) (Fin 5) ℝ)
    (hbudget : ∀ i j : Fin 5,
      (n : ℝ) * 4 *
          (deviation + initializationOuterFeatureMatrixFiberGaussianChordReferenceAbsTailMeshExcess
            n r N tau) < rho i j) :
    (initializationProbabilitySpace n r :
      Measure (InitializationCoordinate n r → ℝ)).real
      (initializationOuterFeatureMatrixFiberFiveMeanReferenceEntrywiseEvent
        (n := n) (r := r)
        (initializationOuterFeatureMatrixFiberFivePopulationReference n r) rho)ᶜ ≤
      ((N + 1 : ℕ) : ℝ) ^ 2 *
          initializationOuterFeatureMatrixFiberGaussianChordRelativeBandReferenceTailRankCharge
            n r delta eta +
        2 * (r : ℝ) * (n : ℝ) * Real.exp (-(3 * tau / 2)) := by
  calc
    (initializationProbabilitySpace n r :
      Measure (InitializationCoordinate n r → ℝ)).real
        (initializationOuterFeatureMatrixFiberFiveMeanReferenceEntrywiseEvent
          (n := n) (r := r)
          (initializationOuterFeatureMatrixFiberFivePopulationReference n r) rho)ᶜ ≤
        (initializationProbabilitySpace n r :
          Measure (InitializationCoordinate n r → ℝ)).real
          (initializationOuterFeatureMatrixFiberGaussianChordReferenceAbsTailCompactifiedEvent
            n r N deviation tau) := by
          apply measureReal_mono
          · simpa only [compl_compl] using Set.compl_subset_compl.mpr
              (referenceTail_compl_subset_fiveMeanEvent hn hdeviation htau rho hbudget)
          · exact measure_ne_top _ _
    _ ≤ _ := relativeBandReferenceTail_compactified_measureReal_le
      k hn hr hN delta eta deviation tau hdelta hdelta_lt_one hdelta_rank heta htau hthreshold

/-- The five-mode entrywise ledger with the profile-radius hypothesis
discharged by the uniform Lipschitz--Hoeffding envelope. -/
theorem relativeBandReferenceTail_fiveMeanEvent_compl_measureReal_le_of_profileRadiusEnvelope
    {n r N : ℕ} (k : Fin n) (hn : n ≠ 0) (hr : 0 < r) (hN : 0 < N)
    (delta eta tau : ℝ) (hdelta : 0 ≤ delta) (hdelta_lt_one : delta < 1)
    (hdelta_rank : 2 / (9 * (r : ℝ) + 2) ≤ delta) (heta : 0 ≤ eta) (htau : 0 ≤ tau)
    (rho : Matrix (Fin 5) (Fin 5) ℝ)
    (hbudget : ∀ i j : Fin 5,
      (n : ℝ) * 4 *
          (initializationOuterFeatureMatrixFiberGaussianChordRelativeBandProfileMeshDeviation
              n delta eta +
            initializationOuterFeatureMatrixFiberGaussianChordReferenceAbsTailMeshExcess
              n r N tau) < rho i j) :
    (initializationProbabilitySpace n r :
      Measure (InitializationCoordinate n r → ℝ)).real
      (initializationOuterFeatureMatrixFiberFiveMeanReferenceEntrywiseEvent
        (n := n) (r := r)
        (initializationOuterFeatureMatrixFiberFivePopulationReference n r) rho)ᶜ ≤
      ((N + 1 : ℕ) : ℝ) ^ 2 *
          initializationOuterFeatureMatrixFiberGaussianChordRelativeBandReferenceTailRankCharge
            n r delta eta +
        2 * (r : ℝ) * (n : ℝ) * Real.exp (-(3 * tau / 2)) := by
  have hdeviation : 0 ≤
      initializationOuterFeatureMatrixFiberGaussianChordRelativeBandProfileMeshDeviation
        n delta eta := by
    unfold initializationOuterFeatureMatrixFiberGaussianChordRelativeBandProfileMeshDeviation
    have hnReal : 0 < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
    positivity
  calc
    (initializationProbabilitySpace n r :
      Measure (InitializationCoordinate n r → ℝ)).real
        (initializationOuterFeatureMatrixFiberFiveMeanReferenceEntrywiseEvent
          (n := n) (r := r)
          (initializationOuterFeatureMatrixFiberFivePopulationReference n r) rho)ᶜ ≤
        (initializationProbabilitySpace n r :
          Measure (InitializationCoordinate n r → ℝ)).real
          (initializationOuterFeatureMatrixFiberGaussianChordReferenceAbsTailCompactifiedEvent
            n r N
              (initializationOuterFeatureMatrixFiberGaussianChordRelativeBandProfileMeshDeviation
                n delta eta) tau) := by
          apply measureReal_mono
          · simpa only [compl_compl] using Set.compl_subset_compl.mpr
              (referenceTail_compl_subset_fiveMeanEvent
                hn hdeviation htau rho hbudget)
          · exact measure_ne_top _ _
    _ ≤ _ := relativeBandReferenceTail_compactified_measureReal_le_of_profileRadiusEnvelope
      k hn hr hN delta eta tau hdelta hdelta_lt_one hdelta_rank heta htau

/-- The uniform profile envelope feeds the existing determinant and
quadratic-margin ledger without any remaining profile-radius hypothesis. -/
theorem relativeBandReferenceTail_fiveGramMargin_measureReal_le_of_profileRadiusEnvelope
    {n r N : ℕ} (k : Fin n) (hn : n ≠ 0) (hr : 0 < r) (hN : 0 < N)
    (delta eta tau : ℝ) (hdelta : 0 ≤ delta) (hdelta_lt_one : delta < 1)
    (hdelta_rank : 2 / (9 * (r : ℝ) + 2) ≤ delta) (heta : 0 ≤ eta) (htau : 0 ≤ tau)
    (rho : Matrix (Fin 5) (Fin 5) ℝ)
    (hstable : ∀ B : Matrix (Fin 5) (Fin 5) ℝ,
      finiteFiveMatrixEntrywiseClose
        (initializationOuterFeatureMatrixFiberFivePopulationReference n r) B rho →
        (initializationOuterFeatureMatrixFiberFivePopulationReference n r).det / 2 ≤ B.det)
    (hbudget : ∀ i j : Fin 5,
      (n : ℝ) * 4 *
          (initializationOuterFeatureMatrixFiberGaussianChordRelativeBandProfileMeshDeviation
              n delta eta +
            initializationOuterFeatureMatrixFiberGaussianChordReferenceAbsTailMeshExcess
              n r N tau) < rho i j)
    {epsilon : ℝ} (hepsilon : 0 ≤ epsilon) :
    (initializationProbabilitySpace n r :
      Measure (InitializationCoordinate n r → ℝ)).real
      (finiteFiveGramQuadraticMarginBadEvent
        (initializationOuterFeatureMatrixFiberFiveNormalizedRowGramMatrix (n := n) (r := r))
        (((initializationOuterFeatureMatrixFiberFivePopulationReference n r).det / 2) /
          (5 * (n : ℝ)) ^ 4) epsilon) ≤
      50 * Real.exp (-epsilon ^ 2 /
        (2 * ∑ _k : Fin n, boundedIntervalSubgaussianVariance (-1) 1)) +
        (((N + 1 : ℕ) : ℝ) ^ 2 *
          initializationOuterFeatureMatrixFiberGaussianChordRelativeBandReferenceTailRankCharge
            n r delta eta +
          2 * (r : ℝ) * (n : ℝ) * Real.exp (-(3 * tau / 2))) := by
  let deviation :=
    initializationOuterFeatureMatrixFiberGaussianChordRelativeBandProfileMeshDeviation n delta eta
  let reference := initializationOuterFeatureMatrixFiberFivePopulationReference n r
  let determinantEvent := initializationOuterFeatureMatrixFiberFiveMeanDeterminantEvent
    (n := n) (r := r) (reference.det / 2)
  have hdeviation : 0 ≤ deviation := by
    dsimp only [deviation]
    unfold initializationOuterFeatureMatrixFiberGaussianChordRelativeBandProfileMeshDeviation
    have hnReal : 0 < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
    positivity
  have htail_subset :
      (initializationOuterFeatureMatrixFiberGaussianChordReferenceAbsTailCompactifiedEvent
        n r N deviation tau)ᶜ ⊆ determinantEvent := by
    apply Set.Subset.trans (referenceTail_compl_subset_fiveMeanEvent
      hn hdeviation htau rho (by simpa only [deviation] using hbudget))
    dsimp only [reference, determinantEvent]
    exact initializationOuterFeatureMatrixFiberFiveMeanReferenceEntrywiseEvent_subset_detEvent
      reference rho hstable
  have hdeterminant_compl : determinantEventᶜ ⊆
      initializationOuterFeatureMatrixFiberGaussianChordReferenceAbsTailCompactifiedEvent
        n r N deviation tau := by
    simpa only [compl_compl] using Set.compl_subset_compl.mpr htail_subset
  have hmargin :
      (initializationProbabilitySpace n r :
        Measure (InitializationCoordinate n r → ℝ)).real
        (finiteFiveGramQuadraticMarginBadEvent
          (initializationOuterFeatureMatrixFiberFiveNormalizedRowGramMatrix (n := n) (r := r))
          ((reference.det / 2) / (5 * (n : ℝ)) ^ 4) epsilon) ≤
        50 * Real.exp (-epsilon ^ 2 /
          (2 * ∑ _k : Fin n, boundedIntervalSubgaussianVariance (-1) 1)) +
          (initializationProbabilitySpace n r :
            Measure (InitializationCoordinate n r → ℝ)).real determinantEventᶜ := by
    apply initializationOuterFeatureMatrixFiniteFiveQuadraticMarginBadEvent_measureReal_le_add
      hn determinantEvent
    · intro z hz x
      exact quadratic_lower_initializationOuterFeatureMatrixFiberFiveMean_of_det_lower
        hn z hz x
    · exact hepsilon
  change _ ≤ _
  calc
    _ ≤ 50 * Real.exp (-epsilon ^ 2 /
          (2 * ∑ _k : Fin n, boundedIntervalSubgaussianVariance (-1) 1)) +
        (initializationProbabilitySpace n r :
          Measure (InitializationCoordinate n r → ℝ)).real determinantEventᶜ := hmargin
    _ ≤ 50 * Real.exp (-epsilon ^ 2 /
          (2 * ∑ _k : Fin n, boundedIntervalSubgaussianVariance (-1) 1)) +
        (initializationProbabilitySpace n r :
          Measure (InitializationCoordinate n r → ℝ)).real
          (initializationOuterFeatureMatrixFiberGaussianChordReferenceAbsTailCompactifiedEvent
            n r N deviation tau) := by
          apply add_le_add_right
          exact measureReal_mono (μ := initializationProbabilitySpace n r)
            hdeterminant_compl
    _ ≤ _ := by
      gcongr
      simpa only [deviation] using
        (relativeBandReferenceTail_compactified_measureReal_le_of_profileRadiusEnvelope
          k hn hr hN delta eta tau hdelta hdelta_lt_one hdelta_rank heta htau)

end

end MMNNTrain
