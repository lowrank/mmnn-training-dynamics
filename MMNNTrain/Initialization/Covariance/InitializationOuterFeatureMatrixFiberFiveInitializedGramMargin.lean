import MMNNTrain.Scaffold.LinearAlgebra.FiniteFiveGramDynamicCenterMarginEvent
import MMNNTrain.Initialization.Covariance.InitializationOuterFeatureMatrixFiberFiveInitializedEntrywiseTail

/-!
The dynamic-center margin ledger for the actual complete-row five-mode Gram.

The center is its exact product-row population matrix conditional on the
common environment.  A lower margin and complement probability for that center
remain explicit analytic inputs.
-/

namespace MMNNTrain

open MeasureTheory ProbabilityTheory
open scoped ENNReal

noncomputable section

/-- The actual initialized width-rescaled five-mode row Gram matrix, written
as its complete-row normalized sum. -/
def initializationOuterFeatureMatrixFiberFiveNormalizedRowGramMatrix
    {n r : ℕ} (z : InitializationCoordinate n r → ℝ) : Matrix (Fin 5) (Fin 5) ℝ :=
  fun i j ↦ outerFeatureMatrixFiberTrigonometricFiveNormalizedRowSum
    (outerFeatureMatrixEnvironmentTuple n r z) (initializationOuterFeatureMatrix n r z) i j

/-- The exact product-row population matrix conditional on the common
environment. -/
def initializationOuterFeatureMatrixFiberFiveMeanMatrix
    {n r : ℕ} (z : InitializationCoordinate n r → ℝ) : Matrix (Fin 5) (Fin 5) ℝ :=
  fun i j ↦ outerFeatureMatrixFiberTrigonometricFiveNormalizedRowMean
    (outerFeatureMatrixEnvironmentTuple n r z) i j

/-- The actual complete-row normalized Gram is width times the literal source
analysis row Gram of the reassembled non-amplitude environment. -/
theorem initializationOuterFeatureMatrixFiberFiveNormalizedRowGramMatrix_eq_width_smul_rowGram
    {n r : ℕ} (z : InitializationCoordinate n r → ℝ) :
    initializationOuterFeatureMatrixFiberFiveNormalizedRowGramMatrix z =
      (n : ℝ) • RealTrigPolynomial.sourceTrigonometricFiveOutputAnalysisRowGram
        (nonAmplitudeEnvironmentTuple n r
          (outerFeatureMatrixReassembly n r (outerFeatureMatrixEnvironmentTuple n r z)
            (initializationOuterFeatureMatrix n r z))) := by
  ext i j
  change outerFeatureMatrixFiberTrigonometricFiveNormalizedRowSum
      (outerFeatureMatrixEnvironmentTuple n r z) (initializationOuterFeatureMatrix n r z) i j =
    (n : ℝ) * RealTrigPolynomial.sourceTrigonometricFiveOutputAnalysisRowGram
      (nonAmplitudeEnvironmentTuple n r
        (outerFeatureMatrixReassembly n r (outerFeatureMatrixEnvironmentTuple n r z)
          (initializationOuterFeatureMatrix n r z))) i j
  exact outerFeatureMatrixFiberTrigonometricFiveNormalizedRowSum_eq_width_mul_rowGram
    (outerFeatureMatrixEnvironmentTuple n r z) (initializationOuterFeatureMatrix n r z) i j

/-- Every actual complete-row normalized Gram matrix is positive semidefinite. -/
theorem posSemidef_initializationOuterFeatureMatrixFiberFiveNormalizedRowGramMatrix
    {n r : ℕ} (z : InitializationCoordinate n r → ℝ) :
    (initializationOuterFeatureMatrixFiberFiveNormalizedRowGramMatrix z).PosSemidef := by
  rw [initializationOuterFeatureMatrixFiberFiveNormalizedRowGramMatrix_eq_width_smul_rowGram]
  exact (RealTrigPolynomial.posSemidef_sourceTrigonometricFiveOutputAnalysisRowGram _).smul
    (Nat.cast_nonneg n)

/-- The initialized centered statistic is exactly the actual complete-row
Gram entry minus its dynamic product-row population center. -/
theorem initializationOuterFeatureMatrixFiberFiveNormalizedRowGram_sub_mean_eq_centered
    {n r : ℕ} (z : InitializationCoordinate n r → ℝ) (i j : Fin 5) :
    initializationOuterFeatureMatrixFiberFiveNormalizedRowGramMatrix z i j -
      initializationOuterFeatureMatrixFiberFiveMeanMatrix z i j =
        initializationOuterFeatureMatrixFiberFiveCenteredDeviationMatrix z i j := by
  rfl

/-- The dynamic actual-Gram deviation event is the already compiled literal
union of the twenty-five initialized centered entry events. -/
theorem initializationOuterFeatureMatrixFiniteFiveDynamicDeviationBadEvent_eq_centered
    {n r : ℕ} (epsilon : ℝ) :
    finiteFiveDynamicGramEntryDeviationBadEvent
        (initializationOuterFeatureMatrixFiberFiveNormalizedRowGramMatrix (n := n) (r := r))
        (initializationOuterFeatureMatrixFiberFiveMeanMatrix (n := n) (r := r)) epsilon =
      initializationOuterFeatureMatrixFiniteFiveCenteredBadEvent (n := n) (r := r) epsilon := by
  rw [initializationOuterFeatureMatrixFiniteFiveCenteredBadEvent]
  ext z
  simp only [finiteFiveDynamicGramEntryDeviationBadEvent, finiteFiveEntryBadEvent,
    Set.mem_iUnion, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨i, j, hij⟩
    refine ⟨i, j, ?_⟩
    rwa [initializationOuterFeatureMatrixFiberFiveNormalizedRowGram_sub_mean_eq_centered
      z i j] at hij
  · rintro ⟨i, j, hij⟩
    refine ⟨i, j, ?_⟩
    rwa [initializationOuterFeatureMatrixFiberFiveNormalizedRowGram_sub_mean_eq_centered
      z i j]

/-- The actual complete-row Gram has the global fifty-charge tail around its
exact common-environment product-row population matrix. -/
theorem initializationOuterFeatureMatrixFiniteFiveDynamicDeviation_measure_le_fifty_mul_exp
    {n r : ℕ} (hn : n ≠ 0) {epsilon : ℝ} (hepsilon : 0 ≤ epsilon) :
    (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
      (finiteFiveDynamicGramEntryDeviationBadEvent
        (initializationOuterFeatureMatrixFiberFiveNormalizedRowGramMatrix (n := n) (r := r))
        (initializationOuterFeatureMatrixFiberFiveMeanMatrix (n := n) (r := r)) epsilon) ≤
      50 * ENNReal.ofReal (Real.exp (-epsilon ^ 2 /
        (2 * ∑ _k : Fin n, boundedIntervalSubgaussianVariance (-1) 1))) := by
  rw [initializationOuterFeatureMatrixFiniteFiveDynamicDeviationBadEvent_eq_centered]
  exact initializationOuterFeatureMatrixFiniteFiveCenteredBadEvent_measure_le_fifty_mul_exp
    hn hepsilon

/-- On any supplied population-margin event, failure of the transferred
complete-row Gram margin is contained in the centered-entry deviation event. -/
theorem initializationOuterFeatureMatrixFiniteFiveQuadraticMarginBadEvent_inter_subset_centered
    {n r : ℕ} (E : Set (InitializationCoordinate n r → ℝ)) {gamma epsilon : ℝ}
    (hlower : ∀ z ∈ E, ∀ x,
      gamma * dotProduct x x ≤ dotProduct x
        (Matrix.mulVec (initializationOuterFeatureMatrixFiberFiveMeanMatrix z) x))
    (hepsilon : 0 ≤ epsilon) :
    finiteFiveGramQuadraticMarginBadEvent
        (initializationOuterFeatureMatrixFiberFiveNormalizedRowGramMatrix (n := n) (r := r))
        gamma epsilon ∩ E ⊆
      initializationOuterFeatureMatrixFiniteFiveCenteredBadEvent (n := n) (r := r) epsilon := by
  rw [← initializationOuterFeatureMatrixFiniteFiveDynamicDeviationBadEvent_eq_centered]
  exact finiteFiveGramQuadraticMarginBadEvent_inter_subset_dynamicEntryDeviationBadEvent
    (initializationOuterFeatureMatrixFiberFiveNormalizedRowGramMatrix (n := n) (r := r))
    (initializationOuterFeatureMatrixFiberFiveMeanMatrix (n := n) (r := r)) E hlower hepsilon

/-- The centered-entry tail controls complete-row Gram-margin failure while a
supplied population-margin event holds. -/
theorem initializationOuterFeatureMatrixFiniteFiveQuadraticMarginBadEvent_inter_measure_le
    {n r : ℕ} (hn : n ≠ 0) (E : Set (InitializationCoordinate n r → ℝ))
    {gamma epsilon : ℝ}
    (hlower : ∀ z ∈ E, ∀ x,
      gamma * dotProduct x x ≤ dotProduct x
        (Matrix.mulVec (initializationOuterFeatureMatrixFiberFiveMeanMatrix z) x))
    (hepsilon : 0 ≤ epsilon) :
    (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
        (finiteFiveGramQuadraticMarginBadEvent
          (initializationOuterFeatureMatrixFiberFiveNormalizedRowGramMatrix (n := n) (r := r))
          gamma epsilon ∩ E) ≤
      50 * ENNReal.ofReal (Real.exp (-epsilon ^ 2 /
        (2 * ∑ _k : Fin n, boundedIntervalSubgaussianVariance (-1) 1))) := by
  calc
    (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
        (finiteFiveGramQuadraticMarginBadEvent
          (initializationOuterFeatureMatrixFiberFiveNormalizedRowGramMatrix (n := n) (r := r))
          gamma epsilon ∩ E) ≤
        (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
          (initializationOuterFeatureMatrixFiniteFiveCenteredBadEvent
            (n := n) (r := r) epsilon) :=
      measure_mono
        (initializationOuterFeatureMatrixFiniteFiveQuadraticMarginBadEvent_inter_subset_centered
          E hlower hepsilon)
    _ ≤ 50 * ENNReal.ofReal (Real.exp (-epsilon ^ 2 /
        (2 * ∑ _k : Fin n, boundedIntervalSubgaussianVariance (-1) 1))) :=
      initializationOuterFeatureMatrixFiniteFiveCenteredBadEvent_measure_le_fifty_mul_exp
        hn hepsilon

/-- The global complete-row margin ledger charges only the finite centered
tail plus the complement of a supplied population-margin event. -/
theorem initializationOuterFeatureMatrixFiniteFiveQuadraticMarginBadEvent_measure_le_add
    {n r : ℕ} (hn : n ≠ 0) (E : Set (InitializationCoordinate n r → ℝ))
    {gamma epsilon : ℝ}
    (hlower : ∀ z ∈ E, ∀ x,
      gamma * dotProduct x x ≤ dotProduct x
        (Matrix.mulVec (initializationOuterFeatureMatrixFiberFiveMeanMatrix z) x))
    (hepsilon : 0 ≤ epsilon) :
    (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
        (finiteFiveGramQuadraticMarginBadEvent
          (initializationOuterFeatureMatrixFiberFiveNormalizedRowGramMatrix (n := n) (r := r))
          gamma epsilon) ≤
      50 * ENNReal.ofReal (Real.exp (-epsilon ^ 2 /
        (2 * ∑ _k : Fin n, boundedIntervalSubgaussianVariance (-1) 1))) +
        (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)) Eᶜ := by
  let bad : Set (InitializationCoordinate n r → ℝ) :=
    finiteFiveGramQuadraticMarginBadEvent
      (initializationOuterFeatureMatrixFiberFiveNormalizedRowGramMatrix (n := n) (r := r))
      gamma epsilon
  have hsubset : bad ⊆ (bad ∩ E) ∪ Eᶜ := by
    intro z hz
    by_cases hzE : z ∈ E
    · exact Or.inl ⟨hz, hzE⟩
    · exact Or.inr (by simpa only [Set.mem_compl_iff] using hzE)
  calc
    (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)) bad ≤
        (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
          ((bad ∩ E) ∪ Eᶜ) := measure_mono hsubset
    _ ≤ (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
          (bad ∩ E) +
        (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)) Eᶜ :=
      measure_union_le _ _
    _ ≤ 50 * ENNReal.ofReal (Real.exp (-epsilon ^ 2 /
        (2 * ∑ _k : Fin n, boundedIntervalSubgaussianVariance (-1) 1))) +
        (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)) Eᶜ := by
      apply add_le_add_left
      exact initializationOuterFeatureMatrixFiniteFiveQuadraticMarginBadEvent_inter_measure_le
        hn E hlower hepsilon

/-- The same complete-row margin ledger stated in real probability, for
combination with real-valued initialization-tail charges. -/
theorem initializationOuterFeatureMatrixFiniteFiveQuadraticMarginBadEvent_measureReal_le_add
    {n r : ℕ} (hn : n ≠ 0) (E : Set (InitializationCoordinate n r → ℝ))
    {gamma epsilon : ℝ}
    (hlower : ∀ z ∈ E, ∀ x,
      gamma * dotProduct x x ≤ dotProduct x
        (Matrix.mulVec (initializationOuterFeatureMatrixFiberFiveMeanMatrix z) x))
    (hepsilon : 0 ≤ epsilon) :
    (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).real
        (finiteFiveGramQuadraticMarginBadEvent
          (initializationOuterFeatureMatrixFiberFiveNormalizedRowGramMatrix (n := n) (r := r))
          gamma epsilon) ≤
      50 * Real.exp (-epsilon ^ 2 /
        (2 * ∑ _k : Fin n, boundedIntervalSubgaussianVariance (-1) 1)) +
        (initializationProbabilitySpace n r :
          Measure (InitializationCoordinate n r → ℝ)).real Eᶜ := by
  let μ : Measure (InitializationCoordinate n r → ℝ) := initializationProbabilitySpace n r
  let c : ℝ := 50 * Real.exp (-epsilon ^ 2 /
    (2 * ∑ _k : Fin n, boundedIntervalSubgaussianVariance (-1) 1))
  have hcenter_ne_top : 50 * ENNReal.ofReal (Real.exp (-epsilon ^ 2 /
      (2 * ∑ _k : Fin n, boundedIntervalSubgaussianVariance (-1) 1))) ≠ ∞ := by
    finiteness
  have htail : μ
      (finiteFiveGramQuadraticMarginBadEvent
        (initializationOuterFeatureMatrixFiberFiveNormalizedRowGramMatrix (n := n) (r := r))
        gamma epsilon) ≤
      50 * ENNReal.ofReal (Real.exp (-epsilon ^ 2 /
        (2 * ∑ _k : Fin n, boundedIntervalSubgaussianVariance (-1) 1))) + μ Eᶜ := by
    dsimp only [μ]
    exact initializationOuterFeatureMatrixFiniteFiveQuadraticMarginBadEvent_measure_le_add
      hn E hlower hepsilon
  change μ.real _ ≤ c + μ.real Eᶜ
  rw [Measure.real]
  calc
    (μ (finiteFiveGramQuadraticMarginBadEvent
      (initializationOuterFeatureMatrixFiberFiveNormalizedRowGramMatrix (n := n) (r := r))
      gamma epsilon)).toReal ≤
        (50 * ENNReal.ofReal (Real.exp (-epsilon ^ 2 /
          (2 * ∑ _k : Fin n, boundedIntervalSubgaussianVariance (-1) 1))) + μ Eᶜ).toReal :=
      (ENNReal.toReal_le_toReal (measure_ne_top _ _)
        (ENNReal.add_ne_top.mpr ⟨hcenter_ne_top, measure_ne_top _ _⟩)).mpr htail
    _ = c + (μ Eᶜ).toReal := by
      rw [ENNReal.toReal_add hcenter_ne_top (measure_ne_top _ _)]
      dsimp only [c]
      rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_nonneg _)]
      norm_num

end

end MMNNTrain
