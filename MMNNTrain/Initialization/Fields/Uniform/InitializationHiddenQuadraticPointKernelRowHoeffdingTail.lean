import MMNNTrain.Scaffold.Probability.Concentration.FiniteFiveGramTwoSidedUnion
import MMNNTrain.Initialization.Fields.Uniform.InitializationHiddenQuadraticPointKernelRowHoeffding

/-!
The simultaneous fixed-fiber tail for the literal point-kernel hidden-score
row Gram.

Only the outer-weight rows are truncated.  This costs the existing Gaussian
union event and lets the standard scalar Hoeffding bound control all twenty-
five entries of the retained Gram.  The center is the exact truncated fiber
mean; no determinant margin or population identification is asserted here.
-/

namespace MMNNTrain

open MeasureTheory ProbabilityTheory

noncomputable section

/-- The matrix of retained complete-row sums for the point-kernel hidden-score
Gram on one common-environment fiber. -/
def outerFeatureMatrixFiberPointScoreTruncatedRowSumMatrix
    {n r : ℕ}
    (e : (Finset.univ \ initializationOuterFeatureCoordinates n r :
      Finset (InitializationCoordinate n r)) → ℝ)
    (target : ℝ → ℝ) (fixed : FixedParameters n r) (x : Fin 5 → ℝ)
    (a : Fin 5 → Fin r) (W : ℝ) (rows : Fin n → ℝ × (Fin r → ℝ)) :
    Matrix (Fin 5) (Fin 5) ℝ :=
  fun i j ↦ outerFeatureMatrixFiberPointScoreGramEntryOuterWeightTruncatedRowSum
    e target fixed x a W rows i j

/-- The exact product-fiber mean of the retained point-kernel hidden-score
Gram. -/
def outerFeatureMatrixFiberPointScoreTruncatedMeanMatrix
    {n r : ℕ}
    (e : (Finset.univ \ initializationOuterFeatureCoordinates n r :
      Finset (InitializationCoordinate n r)) → ℝ)
    (target : ℝ → ℝ) (fixed : FixedParameters n r) (x : Fin 5 → ℝ)
    (a : Fin 5 → Fin r) (W : ℝ) : Matrix (Fin 5) (Fin 5) ℝ :=
  fun i j ↦ outerFeatureMatrixFiberPointScoreGramEntryOuterWeightTruncatedMean
    e target fixed x a W i j

/-- The retained `5 × 5` Gram has the simultaneous fixed-fiber Hoeffding
tail around its exact truncated mean. -/
theorem measureReal_outerFeatureMatrixFiberPointScoreTruncatedDeviationBadEvent_le
    {n r : ℕ} (hn : n ≠ 0)
    (e : (Finset.univ \ initializationOuterFeatureCoordinates n r :
      Finset (InitializationCoordinate n r)) → ℝ)
    (target : ℝ → ℝ) (fixed : FixedParameters n r) (x : Fin 5 → ℝ)
    (a : Fin 5 → Fin r) (R W epsilon : ℝ)
    (hresidual : ∀ y, |outerFeatureMatrixFiberInitialResidualOffset e target y| ≤ R)
    (hW : 0 ≤ W) (htarget : Measurable target) (hepsilon : 0 ≤ epsilon) :
    (outerFeatureMatrixFiberRowMeasure n r).real
      (finiteFiveGramEntryDeviationBadEvent
        (outerFeatureMatrixFiberPointScoreTruncatedRowSumMatrix e target fixed x a W)
        (outerFeatureMatrixFiberPointScoreTruncatedMeanMatrix e target fixed x a W) epsilon) ≤
      50 * Real.exp (-epsilon ^ 2 /
        (2 * ∑ _k : Fin n, boundedIntervalSubgaussianVariance
          (-outerFeatureMatrixFiberPointScoreGramEntryEnvelope n R W)
          (outerFeatureMatrixFiberPointScoreGramEntryEnvelope n R W))) := by
  let _ : ∀ k : Fin n, IsProbabilityMeasure
      ((initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).map
        (initializationOuterFeatureRowPair n r k)) := fun k ↦
    Measure.isProbabilityMeasure_map
      ((measurable_pi_apply _).prodMk
        (measurable_pi_lambda _ fun _ ↦ measurable_pi_apply _)).aemeasurable
  let _ : IsProbabilityMeasure (outerFeatureMatrixFiberRowMeasure n r) := by
    unfold outerFeatureMatrixFiberRowMeasure
    infer_instance
  let mu : Measure (Fin n → ℝ × (Fin r → ℝ)) := outerFeatureMatrixFiberRowMeasure n r
  let q : ℝ := Real.exp (-epsilon ^ 2 /
    (2 * ∑ _k : Fin n, boundedIntervalSubgaussianVariance
      (-outerFeatureMatrixFiberPointScoreGramEntryEnvelope n R W)
      (outerFeatureMatrixFiberPointScoreGramEntryEnvelope n R W)))
  apply measureReal_finiteFiveGramEntryDeviationBadEvent_le_fifty_mul
  · intro i j
    change mu.real {rows | epsilon <
      outerFeatureMatrixFiberPointScoreGramEntryOuterWeightTruncatedRowSum
        e target fixed x a W rows i j -
        outerFeatureMatrixFiberPointScoreGramEntryOuterWeightTruncatedMean
          e target fixed x a W i j} ≤ q
    calc
      mu.real {rows | epsilon <
          outerFeatureMatrixFiberPointScoreGramEntryOuterWeightTruncatedRowSum
            e target fixed x a W rows i j -
            outerFeatureMatrixFiberPointScoreGramEntryOuterWeightTruncatedMean
              e target fixed x a W i j} ≤
          mu.real {rows | epsilon ≤
            outerFeatureMatrixFiberPointScoreGramEntryOuterWeightTruncatedCenteredDeviation
              e target fixed x a W rows i j} := by
            refine measureReal_mono ?_ (measure_ne_top _ _)
            intro rows hrows
            change epsilon <
              outerFeatureMatrixFiberPointScoreGramEntryOuterWeightTruncatedRowSum
                  e target fixed x a W rows i j -
                outerFeatureMatrixFiberPointScoreGramEntryOuterWeightTruncatedMean
                  e target fixed x a W i j at hrows
            change epsilon ≤
              outerFeatureMatrixFiberPointScoreGramEntryOuterWeightTruncatedCenteredDeviation
                e target fixed x a W rows i j
            exact hrows.le
      _ ≤ q := by
        simpa only [mu, q,
          outerFeatureMatrixFiberPointScoreGramEntryOuterWeightTruncatedCenteredDeviation]
          using measureReal_outerFeatureMatrixFiberPointScoreTruncatedCentered_ge_le
            hn e target fixed x a W i j R hresidual hW htarget hepsilon
  · intro i j
    change mu.real {rows |
      outerFeatureMatrixFiberPointScoreGramEntryOuterWeightTruncatedRowSum
        e target fixed x a W rows i j -
        outerFeatureMatrixFiberPointScoreGramEntryOuterWeightTruncatedMean
          e target fixed x a W i j < -epsilon} ≤ q
    calc
      mu.real {rows |
          outerFeatureMatrixFiberPointScoreGramEntryOuterWeightTruncatedRowSum
            e target fixed x a W rows i j -
            outerFeatureMatrixFiberPointScoreGramEntryOuterWeightTruncatedMean
              e target fixed x a W i j < -epsilon} ≤
          mu.real {rows |
            outerFeatureMatrixFiberPointScoreGramEntryOuterWeightTruncatedCenteredDeviation
              e target fixed x a W rows i j ≤ -epsilon} := by
            refine measureReal_mono ?_ (measure_ne_top _ _)
            intro rows hrows
            change
              outerFeatureMatrixFiberPointScoreGramEntryOuterWeightTruncatedRowSum
                  e target fixed x a W rows i j -
                outerFeatureMatrixFiberPointScoreGramEntryOuterWeightTruncatedMean
                  e target fixed x a W i j < -epsilon at hrows
            change
              outerFeatureMatrixFiberPointScoreGramEntryOuterWeightTruncatedCenteredDeviation
                e target fixed x a W rows i j ≤ -epsilon
            exact hrows.le
      _ ≤ q := by
        simpa only [mu, q,
          outerFeatureMatrixFiberPointScoreGramEntryOuterWeightTruncatedCenteredDeviation]
          using measureReal_outerFeatureMatrixFiberPointScoreTruncatedCentered_le_neg_le
            hn e target fixed x a W i j R hresidual hW htarget hepsilon

/-- The literal untruncated hidden-score Gram differs from its retained-row
sum only on the explicit outer-weight truncation event. -/
theorem finiteFiveGramEntryDeviationBadEvent_subset_outerWeightTruncation_union
    {n r : ℕ}
    (e : (Finset.univ \ initializationOuterFeatureCoordinates n r :
      Finset (InitializationCoordinate n r)) → ℝ)
    (target : ℝ → ℝ) (fixed : FixedParameters n r) (x : Fin 5 → ℝ)
    (a : Fin 5 → Fin r) (W epsilon : ℝ) :
    finiteFiveGramEntryDeviationBadEvent
        (fun rows ↦ outerFeatureMatrixFiberInitialHiddenKickPointScoreLinearizationRowGram
          e target fixed x a rows)
        (outerFeatureMatrixFiberPointScoreTruncatedMeanMatrix e target fixed x a W) epsilon ⊆
      outerFeatureMatrixFiberOuterWeightTruncationBadEvent (n := n) (r := r) W ∪
        finiteFiveGramEntryDeviationBadEvent
          (outerFeatureMatrixFiberPointScoreTruncatedRowSumMatrix e target fixed x a W)
          (outerFeatureMatrixFiberPointScoreTruncatedMeanMatrix e target fixed x a W) epsilon := by
  intro rows hrows
  by_cases htrunc : rows ∈
      outerFeatureMatrixFiberOuterWeightTruncationBadEvent (n := n) (r := r) W
  · exact Or.inl htrunc
  · right
    simp only [finiteFiveGramEntryDeviationBadEvent, finiteFiveEntryBadEvent,
      Set.mem_iUnion, Set.mem_ofPred_eq] at hrows ⊢
    obtain ⟨i, j, hij⟩ := hrows
    refine ⟨i, j, ?_⟩
    change epsilon <
      |outerFeatureMatrixFiberInitialHiddenKickPointScoreLinearizationRowGram
          e target fixed x a rows i j -
        outerFeatureMatrixFiberPointScoreGramEntryOuterWeightTruncatedMean
          e target fixed x a W i j| at hij
    change epsilon <
      |outerFeatureMatrixFiberPointScoreGramEntryOuterWeightTruncatedRowSum
          e target fixed x a W rows i j -
        outerFeatureMatrixFiberPointScoreGramEntryOuterWeightTruncatedMean
          e target fixed x a W i j|
    rw [← outerFeatureMatrixFiberPointScoreRowGram_eq_truncatedSum
      e target fixed x a W rows i j htrunc]
    exact hij

/-- The literal hidden-score Gram has one fixed-fiber `25`-entry tail: the
outer-weight truncation charge plus the retained-row Hoeffding charge. -/
theorem measureReal_outerFeatureMatrixFiberPointScoreDeviationBadEvent_le
    {n r : ℕ} (hn : n ≠ 0)
    (e : (Finset.univ \ initializationOuterFeatureCoordinates n r :
      Finset (InitializationCoordinate n r)) → ℝ)
    (target : ℝ → ℝ) (fixed : FixedParameters n r) (x : Fin 5 → ℝ)
    (a : Fin 5 → Fin r) (R W epsilon : ℝ)
    (hresidual : ∀ y, |outerFeatureMatrixFiberInitialResidualOffset e target y| ≤ R)
    (hW : 0 ≤ W) (htarget : Measurable target) (hepsilon : 0 ≤ epsilon) :
    (outerFeatureMatrixFiberRowMeasure n r).real
      (finiteFiveGramEntryDeviationBadEvent
        (fun rows ↦ outerFeatureMatrixFiberInitialHiddenKickPointScoreLinearizationRowGram
          e target fixed x a rows)
        (outerFeatureMatrixFiberPointScoreTruncatedMeanMatrix e target fixed x a W) epsilon) ≤
      (∑ _k : Fin n, ∑ _i : Fin r,
        2 * Real.exp (-W ^ 2 / (2 * (outerWeightVariance r : ℝ)))) +
        50 * Real.exp (-epsilon ^ 2 /
          (2 * ∑ _k : Fin n, boundedIntervalSubgaussianVariance
            (-outerFeatureMatrixFiberPointScoreGramEntryEnvelope n R W)
            (outerFeatureMatrixFiberPointScoreGramEntryEnvelope n R W))) := by
  let _ : ∀ k : Fin n, IsProbabilityMeasure
      ((initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).map
        (initializationOuterFeatureRowPair n r k)) := fun k ↦
    Measure.isProbabilityMeasure_map
      ((measurable_pi_apply _).prodMk
        (measurable_pi_lambda _ fun _ ↦ measurable_pi_apply _)).aemeasurable
  let _ : IsProbabilityMeasure (outerFeatureMatrixFiberRowMeasure n r) := by
    unfold outerFeatureMatrixFiberRowMeasure
    infer_instance
  let mu : Measure (Fin n → ℝ × (Fin r → ℝ)) := outerFeatureMatrixFiberRowMeasure n r
  let G : (Fin n → ℝ × (Fin r → ℝ)) → Matrix (Fin 5) (Fin 5) ℝ := fun rows ↦
    outerFeatureMatrixFiberInitialHiddenKickPointScoreLinearizationRowGram
      e target fixed x a rows
  let A : Matrix (Fin 5) (Fin 5) ℝ :=
    outerFeatureMatrixFiberPointScoreTruncatedMeanMatrix e target fixed x a W
  let H : (Fin n → ℝ × (Fin r → ℝ)) → Matrix (Fin 5) (Fin 5) ℝ :=
    outerFeatureMatrixFiberPointScoreTruncatedRowSumMatrix e target fixed x a W
  let T : Set (Fin n → ℝ × (Fin r → ℝ)) :=
    outerFeatureMatrixFiberOuterWeightTruncationBadEvent (n := n) (r := r) W
  calc
    mu.real (finiteFiveGramEntryDeviationBadEvent G A epsilon) ≤
        mu.real (T ∪ finiteFiveGramEntryDeviationBadEvent H A epsilon) := by
          refine measureReal_mono ?_ (measure_ne_top _ _)
          simpa only [G, A, H, T] using
            finiteFiveGramEntryDeviationBadEvent_subset_outerWeightTruncation_union
              e target fixed x a W epsilon
    _ ≤ mu.real T + mu.real (finiteFiveGramEntryDeviationBadEvent H A epsilon) :=
      measureReal_union_le _ _
    _ ≤ (∑ _k : Fin n, ∑ _i : Fin r,
        2 * Real.exp (-W ^ 2 / (2 * (outerWeightVariance r : ℝ)))) +
        50 * Real.exp (-epsilon ^ 2 /
          (2 * ∑ _k : Fin n, boundedIntervalSubgaussianVariance
            (-outerFeatureMatrixFiberPointScoreGramEntryEnvelope n R W)
            (outerFeatureMatrixFiberPointScoreGramEntryEnvelope n R W))) := by
      apply add_le_add
      · simpa only [mu, T] using
          measureReal_outerFeatureMatrixFiberOuterWeightTruncationBadEvent_le
            (n := n) (r := r) hW
      · simpa only [mu, H, A] using
          measureReal_outerFeatureMatrixFiberPointScoreTruncatedDeviationBadEvent_le
            hn e target fixed x a R W epsilon hresidual hW htarget hepsilon

end

end MMNNTrain
