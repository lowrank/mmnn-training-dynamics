import MMNNTrain.Scaffold.Probability.Concentration.FiniteFiveGramEntrywiseUnionENNReal
import MMNNTrain.Initialization.Covariance.InitializationOuterBiasFiberFiveInitializedTailENNReal

/-!
Unconditional simultaneous entrywise control for the initialized centered
five-mode Gram matrix.

This module takes the literal `5 × 5` union of the already integrated
one-entry tails.  The centering remains the environment-dependent exact
product-phase fiber mean; no deterministic population matrix or margin is
introduced here.
-/

namespace MMNNTrain

open MeasureTheory ProbabilityTheory
open scoped ENNReal

noncomputable section

/-- The initialized `5 × 5` matrix of deviations from the exact outer-bias
fiber means. -/
def initializationSourceTrigonometricFiveNormalizedRowCenteredDeviationMatrix
    {n r : ℕ} (z : InitializationCoordinate n r → ℝ) : Matrix (Fin 5) (Fin 5) ℝ :=
  fun i j ↦ sourceTrigonometricFiveNormalizedRowCenteredDeviation
    (outerBiasVectorEnvironmentTuple n r z) (initializationOuterBiasVector n r z) i j

/-- Frozen literal union of the `25` initialized centered entry bad events.

This is definitionally the entrywise event for the matrix above, while its
irreducible wrapper keeps that large MMNN expression out of later unification.
-/
@[irreducible]
def initializationFiniteFiveCenteredRowGramEntryBadEvent
    {n r : ℕ} (ε : ℝ) : Set (InitializationCoordinate n r → ℝ) :=
  finiteFiveEntryBadEvent (fun i j ↦
    {z | ε < |sourceTrigonometricFiveNormalizedRowCenteredDeviation
      (outerBiasVectorEnvironmentTuple n r z) (initializationOuterBiasVector n r z) i j|})

/-- The literal initialized centered `5 × 5` bad event has the `50`-fold
unconditional Hoeffding charge obtained from its upper and lower entry tails. -/
theorem initialization_finiteFiveCenteredRowGramDeviationBadEvent_measure_le_fifty_mul_exp
    {n r : ℕ} (hn : n ≠ 0) {ε : ℝ} (hε : 0 ≤ ε) :
    (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
      (initializationFiniteFiveCenteredRowGramEntryBadEvent (n := n) (r := r) ε) ≤
      50 * ENNReal.ofReal (Real.exp (-ε ^ 2 /
        (2 * ∑ _k : Fin n, boundedIntervalSubgaussianVariance (-1) 1))) := by
  rw [initializationFiniteFiveCenteredRowGramEntryBadEvent]
  let μ : Measure (InitializationCoordinate n r → ℝ) := initializationProbabilitySpace n r
  let bad : Fin 5 → Fin 5 → Set (InitializationCoordinate n r → ℝ) := fun i j ↦
    {z | ε < |sourceTrigonometricFiveNormalizedRowCenteredDeviation
      (outerBiasVectorEnvironmentTuple n r z) (initializationOuterBiasVector n r z) i j|}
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
      change μ {z | ε < |sourceTrigonometricFiveNormalizedRowCenteredDeviation
        (outerBiasVectorEnvironmentTuple n r z) (initializationOuterBiasVector n r z) i j|} ≤
        2 * q
      let upper : Set (InitializationCoordinate n r → ℝ) := {z | ε ≤
        sourceTrigonometricFiveNormalizedRowCenteredDeviation
          (outerBiasVectorEnvironmentTuple n r z) (initializationOuterBiasVector n r z) i j}
      let lower : Set (InitializationCoordinate n r → ℝ) := {z |
        sourceTrigonometricFiveNormalizedRowCenteredDeviation
          (outerBiasVectorEnvironmentTuple n r z) (initializationOuterBiasVector n r z) i j ≤ -ε}
      calc
        μ {z | ε < |sourceTrigonometricFiveNormalizedRowCenteredDeviation
          (outerBiasVectorEnvironmentTuple n r z) (initializationOuterBiasVector n r z) i j|} ≤
            μ (upper ∪ lower) := measure_mono (by
              intro z hz
              change ε < |sourceTrigonometricFiveNormalizedRowCenteredDeviation
                (outerBiasVectorEnvironmentTuple n r z)
                (initializationOuterBiasVector n r z) i j| at hz
              by_cases hx : 0 ≤ sourceTrigonometricFiveNormalizedRowCenteredDeviation
                  (outerBiasVectorEnvironmentTuple n r z) (initializationOuterBiasVector n r z) i j
              · left
                change ε ≤ sourceTrigonometricFiveNormalizedRowCenteredDeviation
                  (outerBiasVectorEnvironmentTuple n r z) (initializationOuterBiasVector n r z) i j
                rw [abs_of_nonneg hx] at hz
                exact hz.le
              · right
                change sourceTrigonometricFiveNormalizedRowCenteredDeviation
                  (outerBiasVectorEnvironmentTuple n r z)
                  (initializationOuterBiasVector n r z) i j ≤ -ε
                rw [abs_of_neg (lt_of_not_ge hx)] at hz
                linarith)
        _ ≤ μ upper + μ lower := measure_union_le _ _
        _ ≤ 2 * q := by
          rw [two_mul]
          apply add_le_add
          · simpa only [upper, μ, q] using
              initialization_sourceTrigonometricFiveNormalizedRowCenteredDeviation_measure_Ici_le
                hn i j hε
          · simpa only [lower, μ, q] using
            initialization_sourceTrigonometricFiveNormalizedRowCenteredDeviation_measure_Iic_neg_le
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
