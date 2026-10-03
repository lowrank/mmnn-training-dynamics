import MMNNTrain.Initialization.Fields.Uniform.InitializationHiddenQuadraticPointKernelRowGramConditionalTailTransport
import MMNNTrain.Initialization.Fields.Uniform.InitializationHiddenQuadraticPointKernelRowHoeffdingTail

/-!
Conditional determinant lower tail for the literal point-kernel hidden-score
Gram.

All finite and probabilistic work is explicit here.  The only supplied
analytic input is a uniform determinant stability margin for the exact
truncated fiber mean on a measurable common-environment event.
-/

namespace MMNNTrain

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

noncomputable section

private theorem measurable_matrixFinFive_det :
    Measurable (fun G : Matrix (Fin 5) (Fin 5) ℝ ↦ G.det) := by
  simp_rw [Matrix.det_apply']
  apply Finset.measurable_sum
  intro sigma _
  exact measurable_const.mul <|
    Finset.measurable_prod _ fun i _ ↦
      (measurable_pi_apply i).comp (measurable_pi_apply (sigma i))

/-- On one common-environment fiber, a uniform determinant-stability margin
reduces literal determinant failure to the concrete `25`-entry deviation
event around the truncated fiber mean. -/
theorem finiteFivePointScoreDeterminantBad_subset_truncatedDeviation
    {n r : ℕ}
    (e : (Finset.univ \ initializationOuterFeatureCoordinates n r :
      Finset (InitializationCoordinate n r)) → ℝ)
    (target : ℝ → ℝ) (fixed : FixedParameters n r) (x : Fin 5 → ℝ)
    (a : Fin 5 → Fin r) (W rho d : ℝ)
    (hmargin : ∀ G : Matrix (Fin 5) (Fin 5) ℝ,
      (∀ i j, |G i j -
        outerFeatureMatrixFiberPointScoreTruncatedMeanMatrix e target fixed x a W i j| ≤ rho) →
      d ≤ G.det) :
    {rows | (outerFeatureMatrixFiberInitialHiddenKickPointScoreLinearizationRowGram
      e target fixed x a rows).det < d} ⊆
      finiteFiveGramEntryDeviationBadEvent
        (fun rows ↦ outerFeatureMatrixFiberInitialHiddenKickPointScoreLinearizationRowGram
          e target fixed x a rows)
        (outerFeatureMatrixFiberPointScoreTruncatedMeanMatrix e target fixed x a W) rho := by
  intro rows hrows
  by_contra hbad
  have hclose : ∀ i j,
      |outerFeatureMatrixFiberInitialHiddenKickPointScoreLinearizationRowGram
        e target fixed x a rows i j -
        outerFeatureMatrixFiberPointScoreTruncatedMeanMatrix e target fixed x a W i j| ≤ rho :=
    (not_mem_finiteFiveGramEntryDeviationBadEvent_iff
      (fun rows ↦ outerFeatureMatrixFiberInitialHiddenKickPointScoreLinearizationRowGram
        e target fixed x a rows)
      (outerFeatureMatrixFiberPointScoreTruncatedMeanMatrix e target fixed x a W) rho rows).mp hbad
  exact (not_lt_of_ge (hmargin _ hclose)) hrows

/-- A measurable common-environment event on which the residual is capped
and the truncated fiber mean has a uniform stable determinant floor gives an
explicit unconditional lower tail for the literal hidden-score determinant.

The conclusion is precisely the only probability input left by the concrete
hidden-score small-box ledger.  It does not prove the environment event's
complement charge or its stability premise. -/
theorem measure_initialHiddenKickPointScoreDetEvent_compl_le_of_truncatedFiberMargin
    {n r : ℕ} (hn : n ≠ 0)
    (target : ℝ → ℝ) (fixed : FixedParameters n r) (x : Fin 5 → ℝ)
    (a : Fin 5 → Fin r) (R W rho d : ℝ) (htarget : Measurable target)
    (E : Set ((Finset.univ \ initializationOuterFeatureCoordinates n r :
      Finset (InitializationCoordinate n r)) → ℝ))
    (hE : MeasurableSet E) (hW : 0 ≤ W) (hrho : 0 ≤ rho)
    (hresidual : ∀ e ∈ E, ∀ y,
      |outerFeatureMatrixFiberInitialResidualOffset e target y| ≤ R)
    (hmargin : ∀ e ∈ E, ∀ G : Matrix (Fin 5) (Fin 5) ℝ,
      (∀ i j, |G i j -
        outerFeatureMatrixFiberPointScoreTruncatedMeanMatrix e target fixed x a W i j| ≤ rho) →
      d ≤ G.det) :
    ((initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).map
      (nonAmplitudeEnvironmentTuple n r))
      (sourceInitialHiddenKickQuadraticLiteralLinearizationRowGramDetEvent target
        (fun j ↦ innerKernel fixed (x j)) a d)ᶜ ≤
      (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).map
          (outerFeatureMatrixEnvironmentTuple n r) Eᶜ +
        ENNReal.ofReal
          ((∑ _k : Fin n, ∑ _i : Fin r,
            2 * Real.exp (-W ^ 2 / (2 * (outerWeightVariance r : ℝ)))) +
            50 * Real.exp (-rho ^ 2 /
              (2 * ∑ _k : Fin n, boundedIntervalSubgaussianVariance
                (-outerFeatureMatrixFiberPointScoreGramEntryEnvelope n R W)
                (outerFeatureMatrixFiberPointScoreGramEntryEnvelope n R W)))) := by
  let _ : ∀ k : Fin n, IsProbabilityMeasure
      ((initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).map
        (initializationOuterFeatureRowPair n r k)) := fun k ↦
    Measure.isProbabilityMeasure_map
      ((measurable_pi_apply _).prodMk
        (measurable_pi_lambda _ fun _ ↦ measurable_pi_apply _)).aemeasurable
  let _ : IsProbabilityMeasure (outerFeatureMatrixFiberRowMeasure n r) := by
    unfold outerFeatureMatrixFiberRowMeasure
    infer_instance
  let B : Set (Matrix (Fin 5) (Fin 5) ℝ) := {G | G.det < d}
  let D : Set (NonAmplitudeEnvironment n r) :=
    sourceInitialHiddenKickQuadraticLiteralLinearizationRowGramDetEvent target
      (fun j ↦ innerKernel fixed (x j)) a d
  have hB : MeasurableSet B := by
    exact measurableSet_lt measurable_matrixFinFive_det measurable_const
  have hD : MeasurableSet D := by
    exact measurableSet_sourceInitialHiddenKickQuadraticLiteralLinearizationRowGramDetEvent
      target (fun j ↦ innerKernel fixed (x j)) a d htarget
      (fun j ↦ (continuous_innerKernel_right fixed (x j)).measurable)
  have hEnvironment : Measurable (nonAmplitudeEnvironmentTuple n r) := by
    unfold nonAmplitudeEnvironmentTuple
    exact measurable_pi_lambda _ fun j ↦ measurable_pi_apply (j : InitializationCoordinate n r)
  let c : ℝ :=
    (∑ _k : Fin n, ∑ _i : Fin r,
      2 * Real.exp (-W ^ 2 / (2 * (outerWeightVariance r : ℝ)))) +
      50 * Real.exp (-rho ^ 2 /
        (2 * ∑ _k : Fin n, boundedIntervalSubgaussianVariance
          (-outerFeatureMatrixFiberPointScoreGramEntryEnvelope n R W)
          (outerFeatureMatrixFiberPointScoreGramEntryEnvelope n R W)))
  have hfiber : ∀ e ∈ E,
      (outerFeatureMatrixFiberRowMeasure n r).map
        (fun rows ↦ outerFeatureMatrixFiberInitialHiddenKickPointScoreLinearizationRowGram
          e target fixed x a rows) B ≤ ENNReal.ofReal c := by
    intro e he
    let bad : Set (Fin n → ℝ × (Fin r → ℝ)) := {rows |
      (outerFeatureMatrixFiberInitialHiddenKickPointScoreLinearizationRowGram
        e target fixed x a rows).det < d}
    have hsubset : bad ⊆ finiteFiveGramEntryDeviationBadEvent
        (fun rows ↦ outerFeatureMatrixFiberInitialHiddenKickPointScoreLinearizationRowGram
          e target fixed x a rows)
        (outerFeatureMatrixFiberPointScoreTruncatedMeanMatrix e target fixed x a W) rho :=
      finiteFivePointScoreDeterminantBad_subset_truncatedDeviation
        e target fixed x a W rho d (hmargin e he)
    have hreal : (outerFeatureMatrixFiberRowMeasure n r).real bad ≤ c := by
      calc
        (outerFeatureMatrixFiberRowMeasure n r).real bad ≤
            (outerFeatureMatrixFiberRowMeasure n r).real
              (finiteFiveGramEntryDeviationBadEvent
                (fun rows ↦ outerFeatureMatrixFiberInitialHiddenKickPointScoreLinearizationRowGram
                  e target fixed x a rows)
                (outerFeatureMatrixFiberPointScoreTruncatedMeanMatrix e target fixed x a W) rho) :=
          measureReal_mono hsubset (measure_ne_top _ _)
        _ ≤ c := by
          simpa only [c] using
            measureReal_outerFeatureMatrixFiberPointScoreDeviationBadEvent_le
              hn e target fixed x a R W rho (hresidual e he) hW htarget hrho
    have hgram : Measurable (fun rows ↦
        outerFeatureMatrixFiberInitialHiddenKickPointScoreLinearizationRowGram
          e target fixed x a rows) := by
      simpa only [
        outerFeatureMatrixFiberInitialHiddenKickPointScoreLinearizationRowGramUncurry,
        Function.comp_def, id_eq] using
        (measurable_outerFeatureMatrixFiberInitialHiddenKickPointScoreLinearizationRowGramUncurry
          target fixed x a htarget).comp (measurable_const.prodMk measurable_id)
    rw [Measure.map_apply hgram hB]
    change (outerFeatureMatrixFiberRowMeasure n r) bad ≤ ENNReal.ofReal c
    have hfinite : (outerFeatureMatrixFiberRowMeasure n r) bad ≠ ∞ :=
      measure_ne_top _ _
    rw [← ENNReal.ofReal_toReal hfinite]
    exact ENNReal.ofReal_le_ofReal (by simpa only [Measure.real] using hreal)
  have hintegrated :=
    measure_initializationHiddenKickPointScoreLiteralRowGramEvent_le_of_fiber_on
      n r target fixed x a htarget E hE B hB hfiber
  change ((initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).map
      (nonAmplitudeEnvironmentTuple n r)) Dᶜ ≤ _
  rw [Measure.map_apply hEnvironment hD.compl]
  have hpre : (nonAmplitudeEnvironmentTuple n r) ⁻¹' Dᶜ =
      {z | (sourceInitialHiddenKickQuadraticLiteralLinearizationRowGram target
        (fun j ↦ innerKernel fixed (x j)) a (nonAmplitudeEnvironmentTuple n r z)).det < d} := by
    ext z
    change (¬ d ≤ (sourceInitialHiddenKickQuadraticLiteralLinearizationRowGram target
      (fun j ↦ innerKernel fixed (x j)) a (nonAmplitudeEnvironmentTuple n r z)).det) ↔ _
    exact not_le
  rw [hpre]
  simpa only [c, B, initializationHiddenKickPointScoreLiteralRowGramEvent,
    Set.mem_setOf_eq] using hintegrated

end

end MMNNTrain
