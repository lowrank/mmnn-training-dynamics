import MMNNTrain.ConditionalKernelTailIntegrationOnEvent
import MMNNTrain.InitializationOuterFeatureMatrixFiberDirectTaylorConditionalLaw
import MMNNTrain.InitializationOuterFeatureMatrixFiberDirectTaylorEnvironmentEventTail

/-!
The global direct-Taylor four-entry tail around its random truncated fiber
mean.  It integrates the complete-row conditional law only over the common
environment event and charges its complement separately.
-/

namespace MMNNTrain

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

noncomputable section

namespace RealTrigPolynomial

/-- The initialized raw direct-Taylor two-by-two row-sum matrix, centered
entrywise by its random truncated fiber-mean matrix, exits an epsilon box. -/
def initializationOuterFeatureMatrixFiberDirectTaylorRawTruncatedCenteredTailEvent
    (target : RealTrigPolynomial) (n r M : ℕ) (W ε : ℝ) :
    Set (InitializationCoordinate n r → ℝ) :=
  finiteTwoGramEntryDeviationBadEvent
    (fun z ↦ target.outerFeatureMatrixFiberDirectTaylorRawTruncatedCenteredMatrixUncurry
      M (outerFeatureMatrixFiberOuterWeightRowGoodSet r W)
        (outerFeatureMatrixEnvironmentTuple n r z, initializationOuterFeatureMatrix n r z))
    0 ε

/-- The initialized direct-Taylor matrix has the explicit four-entry tail
around its random truncated fiber mean, with only the common-environment
complement charged.  No deterministic reference comparison is asserted. -/
theorem measureReal_initializationOuterFeatureMatrixFiberDirectTaylorRawTruncatedCenteredTail_le
    (target : RealTrigPolynomial) {n r M : ℕ} {W H ε : ℝ}
    (hW : 0 ≤ W) (hH : 0 ≤ H) (hε : 0 ≤ ε) :
    (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).real
      (initializationOuterFeatureMatrixFiberDirectTaylorRawTruncatedCenteredTailEvent
        target n r M W ε) ≤
      2 * Real.exp (-H ^ 2 / (2 * (trainableVariance n : ℝ))) +
        (∑ _i : Fin r, 2 * Real.exp (-H ^ 2 / (2 * (trainableVariance n : ℝ)))) +
        (∑ _i : Fin r, ∑ _j : Fin n,
          2 * Real.exp (-H ^ 2 / (2 * (trainableVariance n : ℝ)))) +
        8 * outerFeatureMatrixFiberDirectTaylorOuterWeightEnvelopeTailCharge n r W
          (directTaylorEnvironmentSummandCap n r W H M
            target.centeredTargetL2BasisNormCap) ε := by
  let μ : Measure (InitializationCoordinate n r → ℝ) := initializationProbabilitySpace n r
  let X : (InitializationCoordinate n r → ℝ) →
      ((Finset.univ \ initializationOuterFeatureCoordinates n r :
        Finset (InitializationCoordinate n r)) → ℝ) := outerFeatureMatrixEnvironmentTuple n r
  let good : Set (ℝ × (Fin r → ℝ)) := outerFeatureMatrixFiberOuterWeightRowGoodSet r W
  let Y : (InitializationCoordinate n r → ℝ) → Matrix (Fin 2) (Fin 2) ℝ := fun z ↦
    target.outerFeatureMatrixFiberDirectTaylorRawTruncatedCenteredMatrixUncurry M good
      (X z, initializationOuterFeatureMatrix n r z)
  let κ : Kernel ((Finset.univ \ initializationOuterFeatureCoordinates n r :
      Finset (InitializationCoordinate n r)) → ℝ) (Matrix (Fin 2) (Fin 2) ℝ) :=
    initializationOuterFeatureMatrixFiberDirectTaylorRawTruncatedCenteredMatrixConditionalKernel
      n r target M good
  let E : Set ((Finset.univ \ initializationOuterFeatureCoordinates n r :
      Finset (InitializationCoordinate n r)) → ℝ) :=
    outerFeatureMatrixFiberDirectTaylorEnvironmentGoodEvent n r H
  let B : Set (Matrix (Fin 2) (Fin 2) ℝ) :=
    finiteTwoGramEntryDeviationBadEvent (fun A ↦ A) 0 ε
  let q : ℝ := 8 * outerFeatureMatrixFiberDirectTaylorOuterWeightEnvelopeTailCharge n r W
    (directTaylorEnvironmentSummandCap n r W H M target.centeredTargetL2BasisNormCap) ε
  let c : ℝ≥0∞ := ENNReal.ofReal q
  let _ : IsProbabilityMeasure μ := by
    dsimp only [μ]
    infer_instance
  have hgood : MeasurableSet good := by
    dsimp only [good]
    exact measurableSet_outerFeatureMatrixFiberOuterWeightRowGoodSet r W
  let _ : IsMarkovKernel κ := by
    dsimp only [κ]
    exact
      initialization_outerFeatureMatrixFiberDirectTaylorRawTruncatedCenteredMatrix_isMarkovKernel
        n r target M good hgood
  let _ : IsSFiniteKernel κ := by infer_instance
  have hE : MeasurableSet E := by
    dsimp only [E]
    exact measurableSet_outerFeatureMatrixFiberDirectTaylorEnvironmentGoodEvent n r H
  have hB : MeasurableSet B := by
    dsimp only [B]
    apply measurableSet_finiteTwoGramEntryDeviationBadEvent
    intro i j
    exact (measurable_pi_apply j).comp (measurable_pi_apply i)
  have hqnonneg : 0 ≤ q := by
    dsimp only [q, outerFeatureMatrixFiberDirectTaylorOuterWeightEnvelopeTailCharge]
    apply mul_nonneg
    · norm_num
    · apply add_nonneg
      · apply Finset.sum_nonneg
        intro k _
        apply Finset.sum_nonneg
        intro l _
        exact mul_nonneg (by norm_num) (Real.exp_pos _).le
      · exact (Real.exp_pos _).le
  have hc : c ≠ ∞ := ENNReal.ofReal_ne_top
  have hcReal : c.toReal = q := by
    simp only [c, ENNReal.toReal_ofReal hqnonneg]
  have hkernel : ∀ e ∈ E, κ e B ≤ c := by
    intro e he
    have hF : Measurable (fun rows : Fin n → ℝ × (Fin r → ℝ) ↦
        target.outerFeatureMatrixFiberDirectTaylorRawTruncatedCenteredMatrixUncurry
          M good (e, rows)) :=
      (measurable_outerFeatureMatrixFiberDirectTaylorRawTruncatedCenteredMatrixUncurry
        target M good hgood).comp (measurable_const.prodMk measurable_id)
    have htail : (κ e).real B ≤ q := by
      rw [initialization_outerFeatureMatrixFiberDirectTaylorRawTruncatedCenteredMatrixKernel_apply
        n r target M good hgood e]
      change ((outerFeatureMatrixFiberRowMeasure n r).map
        (fun rows ↦ target.outerFeatureMatrixFiberDirectTaylorRawTruncatedCenteredMatrixUncurry
          M good (e, rows)) B).toReal ≤ q
      rw [Measure.map_apply hF hB]
      have hbad :
          (fun rows ↦ target.outerFeatureMatrixFiberDirectTaylorRawTruncatedCenteredMatrixUncurry
            M good (e, rows)) ⁻¹' B =
            finiteTwoGramEntryDeviationBadEvent
              (target.outerFeatureMatrixFiberDirectTaylorRowSumMatrix e M)
              (target.outerFeatureMatrixFiberDirectTaylorOuterWeightTruncatedMeanMatrix e M W)
              ε := by
        ext rows
        simp only [Set.mem_preimage, B, finiteTwoGramEntryDeviationBadEvent,
          finiteTwoEntryBadEvent, Set.mem_iUnion, Set.mem_ofPred_eq]
        constructor <;> rintro ⟨i, j, hij⟩ <;> refine ⟨i, j, ?_⟩
        all_goals
          have hzero : (0 : Matrix (Fin 2) (Fin 2) ℝ) i j = 0 := rfl
          simpa only [good,
            outerFeatureMatrixFiberDirectTaylorRawTruncatedCenteredMatrixUncurry,
            outerFeatureMatrixFiberDirectTaylorRawTruncatedCenteredDeviationUncurry,
            outerFeatureMatrixFiberDirectTaylorGramEntryRowSumUncurry,
            outerFeatureMatrixFiberDirectTaylorGramEntryRowSummandUncurry, Function.comp_apply,
            outerFeatureMatrixFiberDirectTaylorGramEntryRowSum,
            outerFeatureMatrixFiberDirectTaylorRowSumMatrix,
            outerFeatureMatrixFiberDirectTaylorOuterWeightTruncatedMeanMatrix, Pi.zero_apply,
            hzero, sub_zero] using hij
      rw [hbad]
      exact measureReal_outerFeatureFiberDirectTaylor_fourEntryTail_of_mem_environment_explicit
        e target M hW hH he hε
    apply (ENNReal.toReal_le_toReal (measure_ne_top _ _) hc).mp
    rw [hcReal]
    exact htail
  have hcond : HasCondDistrib Y X κ μ := by
    simpa only [Y, X, κ, μ] using
      initialization_outerFeatureMatrixFiberDirectTaylorRawTruncatedCenteredMatrix_hasCondDistrib
        n r target M good hgood
  have hmeasure := HasCondDistrib.measure_preimage_le_measure_map_compl_add_of_forall_on
    hcond hE hB hkernel
  have hright : μ.map X Eᶜ + c ≠ ∞ := by
    apply ENNReal.add_ne_top.mpr
    exact ⟨measure_ne_top _ _, hc⟩
  have hactual :
      initializationOuterFeatureMatrixFiberDirectTaylorRawTruncatedCenteredTailEvent
        target n r M W ε = Y ⁻¹' B := by
    ext z
    simp only [initializationOuterFeatureMatrixFiberDirectTaylorRawTruncatedCenteredTailEvent,
      Y, X, B, good, Set.mem_preimage, finiteTwoGramEntryDeviationBadEvent,
      finiteTwoEntryBadEvent, Set.mem_iUnion, Set.mem_ofPred_eq]
  calc
    (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).real
        (initializationOuterFeatureMatrixFiberDirectTaylorRawTruncatedCenteredTailEvent
          target n r M W ε) = μ.real (Y ⁻¹' B) := by
      rw [hactual]
    _ = (μ (Y ⁻¹' B)).toReal := rfl
    _ ≤ (μ.map X Eᶜ + c).toReal :=
      (ENNReal.toReal_le_toReal (measure_ne_top _ _) hright).mpr hmeasure
    _ = (μ.map X Eᶜ).toReal + c.toReal := ENNReal.toReal_add (measure_ne_top _ _) hc
    _ = (μ.map X Eᶜ).toReal + q := by rw [hcReal]
    _ ≤
        (2 * Real.exp (-H ^ 2 / (2 * (trainableVariance n : ℝ))) +
          (∑ _i : Fin r, 2 * Real.exp (-H ^ 2 / (2 * (trainableVariance n : ℝ)))) +
          (∑ _i : Fin r, ∑ _j : Fin n,
            2 * Real.exp (-H ^ 2 / (2 * (trainableVariance n : ℝ))))) + q := by
      apply add_le_add
      change ((initializationProbabilitySpace n r :
        Measure (InitializationCoordinate n r → ℝ)).map
          (outerFeatureMatrixEnvironmentTuple n r)).real
          (outerFeatureMatrixFiberDirectTaylorEnvironmentGoodEvent n r H)ᶜ ≤ _
      exact measureReal_map_outerFeatureMatrixEnvironmentTuple_environmentGoodEvent_compl_le hH
      exact le_refl q
    _ = _ := rfl

end RealTrigPolynomial

end

end MMNNTrain
