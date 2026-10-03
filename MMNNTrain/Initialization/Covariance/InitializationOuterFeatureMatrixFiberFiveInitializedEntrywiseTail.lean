import MMNNTrain.Scaffold.Probability.Concentration.FiniteFiveGramEntrywiseUnionENNReal
import MMNNTrain.Initialization.Covariance.InitializationOuterFeatureMatrixFiberFiveInitializedTailENNReal

/-!
The simultaneous `5 × 5` entrywise tail around the exact, random,
common-environment fiber mean.  It is a finite-union result only.
-/

namespace MMNNTrain

open MeasureTheory ProbabilityTheory
open scoped ENNReal

noncomputable section

/-- The initialized matrix of deviations from exact complete-row fiber means. -/
def initializationOuterFeatureMatrixFiberFiveCenteredDeviationMatrix
    {n r : ℕ} (z : InitializationCoordinate n r → ℝ) : Matrix (Fin 5) (Fin 5) ℝ :=
  fun i j ↦ outerFeatureMatrixFiberTrigonometricFiveNormalizedRowCenteredDeviation
    (outerFeatureMatrixEnvironmentTuple n r z) (initializationOuterFeatureMatrix n r z) i j

/-- The literal union of all twenty-five initialized centered entry events. -/
@[irreducible]
def initializationOuterFeatureMatrixFiniteFiveCenteredBadEvent
    {n r : ℕ} (ε : ℝ) : Set (InitializationCoordinate n r → ℝ) :=
  finiteFiveEntryBadEvent (fun i j ↦
    {z | ε < |outerFeatureMatrixFiberTrigonometricFiveNormalizedRowCenteredDeviation
      (outerFeatureMatrixEnvironmentTuple n r z) (initializationOuterFeatureMatrix n r z) i j|})

/-- The literal initialized centered-entry union has the fifty-charge
complete-row Hoeffding bound. -/
theorem initializationOuterFeatureMatrixFiniteFiveCenteredBadEvent_measure_le_fifty_mul_exp
    {n r : ℕ} (hn : n ≠ 0) {ε : ℝ} (hε : 0 ≤ ε) :
    (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
      (initializationOuterFeatureMatrixFiniteFiveCenteredBadEvent (n := n) (r := r) ε) ≤
      50 * ENNReal.ofReal (Real.exp (-ε ^ 2 /
        (2 * ∑ _k : Fin n, boundedIntervalSubgaussianVariance (-1) 1))) := by
  rw [initializationOuterFeatureMatrixFiniteFiveCenteredBadEvent]
  let μ : Measure (InitializationCoordinate n r → ℝ) := initializationProbabilitySpace n r
  let bad : Fin 5 → Fin 5 → Set (InitializationCoordinate n r → ℝ) := fun i j ↦
    {z | ε < |outerFeatureMatrixFiberTrigonometricFiveNormalizedRowCenteredDeviation
      (outerFeatureMatrixEnvironmentTuple n r z) (initializationOuterFeatureMatrix n r z) i j|}
  let q : ENNReal := ENNReal.ofReal (Real.exp (-ε ^ 2 /
    (2 * ∑ _k : Fin n, boundedIntervalSubgaussianVariance (-1) 1)))
  change μ (finiteFiveEntryBadEvent bad) ≤ 50 * q
  calc
    μ (finiteFiveEntryBadEvent bad) ≤ ∑ i : Fin 5, ∑ j : Fin 5, μ (bad i j) :=
      measure_finiteFiveEntryBadEvent_le_sum μ bad
    _ ≤ ∑ _i : Fin 5, ∑ _j : Fin 5, 2 * q := by
      apply Finset.sum_le_sum
      intro i _
      apply Finset.sum_le_sum
      intro j _
      change μ {z | ε < |outerFeatureMatrixFiberTrigonometricFiveNormalizedRowCenteredDeviation
        (outerFeatureMatrixEnvironmentTuple n r z) (initializationOuterFeatureMatrix n r z)
          i j|} ≤ 2 * q
      let upper : Set (InitializationCoordinate n r → ℝ) := {z | ε ≤
        outerFeatureMatrixFiberTrigonometricFiveNormalizedRowCenteredDeviation
          (outerFeatureMatrixEnvironmentTuple n r z) (initializationOuterFeatureMatrix n r z) i j}
      let lower : Set (InitializationCoordinate n r → ℝ) := {z |
        outerFeatureMatrixFiberTrigonometricFiveNormalizedRowCenteredDeviation
          (outerFeatureMatrixEnvironmentTuple n r z) (initializationOuterFeatureMatrix n r z)
            i j ≤ -ε}
      calc
        μ {z | ε < |outerFeatureMatrixFiberTrigonometricFiveNormalizedRowCenteredDeviation
          (outerFeatureMatrixEnvironmentTuple n r z) (initializationOuterFeatureMatrix n r z)
            i j|} ≤ μ (upper ∪ lower) := measure_mono (by
              intro z hz
              change ε < |outerFeatureMatrixFiberTrigonometricFiveNormalizedRowCenteredDeviation
                (outerFeatureMatrixEnvironmentTuple n r z) (initializationOuterFeatureMatrix n r z)
                  i j| at hz
              by_cases hx :
                  0 ≤ outerFeatureMatrixFiberTrigonometricFiveNormalizedRowCenteredDeviation
                    (outerFeatureMatrixEnvironmentTuple n r z)
                    (initializationOuterFeatureMatrix n r z) i j
              · left
                change ε ≤ outerFeatureMatrixFiberTrigonometricFiveNormalizedRowCenteredDeviation
                  (outerFeatureMatrixEnvironmentTuple n r z)
                  (initializationOuterFeatureMatrix n r z) i j
                rw [abs_of_nonneg hx] at hz
                exact hz.le
              · right
                change outerFeatureMatrixFiberTrigonometricFiveNormalizedRowCenteredDeviation
                  (outerFeatureMatrixEnvironmentTuple n r z)
                  (initializationOuterFeatureMatrix n r z) i j ≤ -ε
                rw [abs_of_neg (lt_of_not_ge hx)] at hz
                linarith)
        _ ≤ μ upper + μ lower := measure_union_le _ _
        _ ≤ 2 * q := by
          rw [two_mul]
          apply add_le_add
          · simpa only [upper, μ, q] using
              initializationOuterFeatureMatrixFiberFiveCenteredDeviation_measure_Ici_le
                hn i j hε
          · simpa only [lower, μ, q] using
              initializationOuterFeatureMatrixFiberFiveCenteredDeviation_measure_Iic_neg_le
                hn i j hε
    _ = 50 * q := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      calc
        5 * (5 * (2 * q)) = ((5 * 5) * 2) * q := by
          rw [← mul_assoc, ← mul_assoc]
        _ = 50 * q := by norm_num
    _ = 50 * ENNReal.ofReal (Real.exp (-ε ^ 2 /
        (2 * ∑ _k : Fin n, boundedIntervalSubgaussianVariance (-1) 1))) := by rfl

end

end MMNNTrain
