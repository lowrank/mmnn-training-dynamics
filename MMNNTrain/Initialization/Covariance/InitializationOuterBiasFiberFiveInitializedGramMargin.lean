import MMNNTrain.Scaffold.LinearAlgebra.FiniteFiveGramDynamicCenterMarginEvent
import MMNNTrain.Initialization.Covariance.InitializationOuterBiasFiberFiveGramFiberMargin
import MMNNTrain.Initialization.Covariance.InitializationOuterBiasFiberFiveInitializedEntrywiseTail

/-!
Initialized margin ledger for the width-rescaled five-mode row Gram matrix.

The exact random fiber mean is used as the dynamic center.  Consequently the
existing unconditional centered-entry tail gives a global tail for the actual
Gram matrix.  Any event on which that random center has a quadratic lower
margin supplies the only additional term in the final margin ledger.
-/

namespace MMNNTrain

open MeasureTheory ProbabilityTheory
open scoped ENNReal

noncomputable section

/-- The actual initialized width-rescaled five-mode row Gram matrix. -/
def initializationSourceTrigonometricFiveWidthRescaledRowGramMatrix
    {n r : ℕ} (z : InitializationCoordinate n r → ℝ) : Matrix (Fin 5) (Fin 5) ℝ :=
  sourceTrigonometricFiveWidthRescaledRowGramMatrix
    (outerBiasVectorEnvironmentTuple n r z) (initializationOuterBiasVector n r z)

/-- The initialized exact product-phase fiber mean of the width-rescaled Gram matrix. -/
def initializationSourceTrigonometricFiveNormalizedRowFiberMeanMatrix
    {n r : ℕ} (z : InitializationCoordinate n r → ℝ) : Matrix (Fin 5) (Fin 5) ℝ :=
  sourceTrigonometricFiveNormalizedRowFiberMeanMatrix (outerBiasVectorEnvironmentTuple n r z)

/-- The initialized centered matrix is exactly actual Gram minus its dynamic fiber mean. -/
theorem initializationSourceTrigonometricFiveWidthRescaledRowGram_sub_fiberMean_eq_centered
    {n r : ℕ} (z : InitializationCoordinate n r → ℝ) (i j : Fin 5) :
    initializationSourceTrigonometricFiveWidthRescaledRowGramMatrix z i j -
      initializationSourceTrigonometricFiveNormalizedRowFiberMeanMatrix z i j =
        initializationSourceTrigonometricFiveNormalizedRowCenteredDeviationMatrix z i j := by
  simpa only [initializationSourceTrigonometricFiveWidthRescaledRowGramMatrix,
    initializationSourceTrigonometricFiveNormalizedRowFiberMeanMatrix,
    initializationSourceTrigonometricFiveNormalizedRowCenteredDeviationMatrix,
    sourceTrigonometricFiveNormalizedRowCenteredDeviationMatrix] using
    sourceTrigonometricFiveWidthRescaledRowGram_sub_fiberMean_eq_centeredDeviation
      (outerBiasVectorEnvironmentTuple n r z) (initializationOuterBiasVector n r z) i j

/-- The dynamic actual-Gram deviation event is the frozen initialized centered entry union. -/
theorem initializationFiniteFiveWidthRescaledRowGramDynamicDeviationBadEvent_eq_centered
    {n r : ℕ} (epsilon : ℝ) :
    finiteFiveDynamicGramEntryDeviationBadEvent
        (initializationSourceTrigonometricFiveWidthRescaledRowGramMatrix (n := n) (r := r))
        (initializationSourceTrigonometricFiveNormalizedRowFiberMeanMatrix (n := n) (r := r))
        epsilon =
      initializationFiniteFiveCenteredRowGramEntryBadEvent (n := n) (r := r) epsilon := by
  rw [initializationFiniteFiveCenteredRowGramEntryBadEvent]
  ext z
  simp only [finiteFiveDynamicGramEntryDeviationBadEvent, finiteFiveEntryBadEvent,
    Set.mem_iUnion, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨i, j, hij⟩
    refine ⟨i, j, ?_⟩
    rwa [initializationSourceTrigonometricFiveWidthRescaledRowGram_sub_fiberMean_eq_centered
      z i j] at hij
  · rintro ⟨i, j, hij⟩
    refine ⟨i, j, ?_⟩
    rwa [initializationSourceTrigonometricFiveWidthRescaledRowGram_sub_fiberMean_eq_centered
      z i j]

/-- The actual initialized Gram matrix has the existing global `50`-charge tail around its
random exact fiber mean. -/
theorem initialization_finiteFiveWidthRescaledRowGramDeviation_measure_le_fifty_mul_exp
    {n r : ℕ} (hn : n ≠ 0) {epsilon : ℝ} (hepsilon : 0 ≤ epsilon) :
    (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
      (finiteFiveDynamicGramEntryDeviationBadEvent
        (initializationSourceTrigonometricFiveWidthRescaledRowGramMatrix (n := n) (r := r))
        (initializationSourceTrigonometricFiveNormalizedRowFiberMeanMatrix (n := n) (r := r))
        epsilon) ≤
      50 * ENNReal.ofReal (Real.exp (-epsilon ^ 2 /
        (2 * ∑ _k : Fin n, boundedIntervalSubgaussianVariance (-1) 1))) := by
  rw [initializationFiniteFiveWidthRescaledRowGramDynamicDeviationBadEvent_eq_centered]
  exact initialization_finiteFiveCenteredRowGramDeviationBadEvent_measure_le_fifty_mul_exp
    hn hepsilon

/-- On an explicitly supplied environment-margin event, a transferred actual-Gram margin
failure is contained in the initialized centered-entry bad event. -/
theorem initializationFiniteFiveWidthRescaledRowGramQuadraticMarginBadEvent_inter_subset_centered
    {n r : ℕ} (E : Set (InitializationCoordinate n r → ℝ)) {gamma epsilon : ℝ}
    (hlower : ∀ z ∈ E, ∀ x,
      gamma * dotProduct x x ≤ dotProduct x
        (Matrix.mulVec (initializationSourceTrigonometricFiveNormalizedRowFiberMeanMatrix z) x))
    (hepsilon : 0 ≤ epsilon) :
    finiteFiveGramQuadraticMarginBadEvent
        (initializationSourceTrigonometricFiveWidthRescaledRowGramMatrix (n := n) (r := r))
        gamma epsilon ∩ E ⊆
      initializationFiniteFiveCenteredRowGramEntryBadEvent (n := n) (r := r) epsilon := by
  rw [← initializationFiniteFiveWidthRescaledRowGramDynamicDeviationBadEvent_eq_centered]
  exact finiteFiveGramQuadraticMarginBadEvent_inter_subset_dynamicEntryDeviationBadEvent
    (initializationSourceTrigonometricFiveWidthRescaledRowGramMatrix (n := n) (r := r))
    (initializationSourceTrigonometricFiveNormalizedRowFiberMeanMatrix (n := n) (r := r)) E
    hlower hepsilon

/-- The initialized centered-entry tail bounds margin failure restricted to any supplied
environment-margin event. -/
theorem initialization_finiteFiveWidthRescaledRowGramQuadraticMarginBadEvent_inter_measure_le
    {n r : ℕ} (hn : n ≠ 0) (E : Set (InitializationCoordinate n r → ℝ))
    {gamma epsilon : ℝ}
    (hlower : ∀ z ∈ E, ∀ x,
      gamma * dotProduct x x ≤ dotProduct x
        (Matrix.mulVec (initializationSourceTrigonometricFiveNormalizedRowFiberMeanMatrix z) x))
    (hepsilon : 0 ≤ epsilon) :
    (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
        (finiteFiveGramQuadraticMarginBadEvent
          (initializationSourceTrigonometricFiveWidthRescaledRowGramMatrix (n := n) (r := r))
          gamma epsilon ∩ E) ≤
      50 * ENNReal.ofReal (Real.exp (-epsilon ^ 2 /
        (2 * ∑ _k : Fin n, boundedIntervalSubgaussianVariance (-1) 1))) := by
  calc
    (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
        (finiteFiveGramQuadraticMarginBadEvent
          (initializationSourceTrigonometricFiveWidthRescaledRowGramMatrix (n := n) (r := r))
          gamma epsilon ∩ E) ≤
        (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
          (initializationFiniteFiveCenteredRowGramEntryBadEvent (n := n) (r := r) epsilon) :=
      measure_mono
        (initializationFiniteFiveWidthRescaledRowGramQuadraticMarginBadEvent_inter_subset_centered
          E hlower hepsilon)
    _ ≤ 50 * ENNReal.ofReal (Real.exp (-epsilon ^ 2 /
        (2 * ∑ _k : Fin n, boundedIntervalSubgaussianVariance (-1) 1))) :=
      initialization_finiteFiveCenteredRowGramDeviationBadEvent_measure_le_fifty_mul_exp
        hn hepsilon

/-- The global initialized margin ledger splits failure into the centered-entry charge and
the complement of any supplied environment-margin event. -/
theorem initialization_finiteFiveWidthRescaledRowGramQuadraticMarginBadEvent_measure_le_add
    {n r : ℕ} (hn : n ≠ 0) (E : Set (InitializationCoordinate n r → ℝ))
    {gamma epsilon : ℝ}
    (hlower : ∀ z ∈ E, ∀ x,
      gamma * dotProduct x x ≤ dotProduct x
        (Matrix.mulVec (initializationSourceTrigonometricFiveNormalizedRowFiberMeanMatrix z) x))
    (hepsilon : 0 ≤ epsilon) :
    (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
        (finiteFiveGramQuadraticMarginBadEvent
          (initializationSourceTrigonometricFiveWidthRescaledRowGramMatrix (n := n) (r := r))
          gamma epsilon) ≤
      50 * ENNReal.ofReal (Real.exp (-epsilon ^ 2 /
        (2 * ∑ _k : Fin n, boundedIntervalSubgaussianVariance (-1) 1))) +
        (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)) Eᶜ := by
  let bad : Set (InitializationCoordinate n r → ℝ) :=
    finiteFiveGramQuadraticMarginBadEvent
      (initializationSourceTrigonometricFiveWidthRescaledRowGramMatrix (n := n) (r := r))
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
      exact initialization_finiteFiveWidthRescaledRowGramQuadraticMarginBadEvent_inter_measure_le
        hn E hlower hepsilon

end

end MMNNTrain
