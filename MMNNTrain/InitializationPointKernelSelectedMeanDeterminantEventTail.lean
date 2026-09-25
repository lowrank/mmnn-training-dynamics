import MMNNTrain.InitializationPointKernelSelectedMeanMeasurability
import MMNNTrain.InitializationOutputBlockGoodEvent

/-!
# Selected point-kernel determinant tail with one open mean event

The measurable determinant event is intersected with the Gaussian output-bias
cap. The latter supplies the uniform residual envelope, leaving only the
selected truncated-mean determinant event as an unestimated probability.
-/

namespace MMNNTrain

open MeasureTheory ProbabilityTheory
open scoped ENNReal

noncomputable section

private def fiberOutputBiasTag (n r : ℕ) :
    (Finset.univ \ initializationOuterFeatureCoordinates n r :
      Finset (InitializationCoordinate n r)) :=
  ⟨.outputBias, by
    simp [initializationOuterFeatureCoordinates, initializationOuterBiasCoordinates,
      initializationOuterWeightCoordinates]⟩

/-- The strict output-bias cap on the common outer-feature environment. -/
def selectedPointScoreFiberOutputBiasCapEvent (n r : ℕ) (B : ℝ) :
    Set ((Finset.univ \ initializationOuterFeatureCoordinates n r :
      Finset (InitializationCoordinate n r)) → ℝ) :=
  {e | |e (fiberOutputBiasTag n r)| < B}

theorem measurableSet_selectedPointScoreFiberOutputBiasCapEvent
    (n r : ℕ) (B : ℝ) :
    MeasurableSet (selectedPointScoreFiberOutputBiasCapEvent n r B) := by
  unfold selectedPointScoreFiberOutputBiasCapEvent
  exact measurableSet_lt (continuous_abs.measurable.comp
    (measurable_pi_apply (fiberOutputBiasTag n r))) measurable_const

/-- The strict fiber-bias cap pulls back to the usual raw Gaussian-bias
tail event. -/
theorem selectedPointScoreFiberOutputBiasCapEvent_compl_preimage
    (n r : ℕ) (B : ℝ) :
    (outerFeatureMatrixEnvironmentTuple n r) ⁻¹'
        (selectedPointScoreFiberOutputBiasCapEvent n r B)ᶜ =
      outputBiasAbsTailEvent n r B := by
  ext z
  simp only [Set.mem_preimage, Set.mem_compl_iff,
    selectedPointScoreFiberOutputBiasCapEvent, Set.mem_ofPred_eq,
    outputBiasAbsTailEvent, not_lt]
  rfl

/-- A bounded target and the fiber output-bias cap imply the residual
envelope required by the retained-row concentration estimate. -/
theorem abs_outerFeatureMatrixFiberInitialResidualOffset_le_of_biasCap
    {n r : ℕ} (target : ℝ → ℝ) (T B : ℝ)
    (htarget : ∀ y, |target y| ≤ T)
    (e : (Finset.univ \ initializationOuterFeatureCoordinates n r :
      Finset (InitializationCoordinate n r)) → ℝ)
    (he : e ∈ selectedPointScoreFiberOutputBiasCapEvent n r B) (y : ℝ) :
    |outerFeatureMatrixFiberInitialResidualOffset e target y| ≤ B + T := by
  have hb : |e (fiberOutputBiasTag n r)| ≤ B := (show
    |e (fiberOutputBiasTag n r)| < B from he).le
  change |e (fiberOutputBiasTag n r) - target y| ≤ B + T
  calc
    |e (fiberOutputBiasTag n r) - target y| =
        |e (fiberOutputBiasTag n r) + -target y| := by ring_nf
    _ ≤ |e (fiberOutputBiasTag n r)| + |-target y| := abs_add_le _ _
    _ = |e (fiberOutputBiasTag n r)| + |target y| := by rw [abs_neg]
    _ ≤ B + T := add_le_add hb (htarget y)

/-- The selected row-Gram determinant tail is reduced to the failure of its
actual selected truncated-mean determinant event plus explicit Gaussian and
Hoeffding charges. No abstract stable-margin event is assumed. -/
theorem measure_initializationSelectedPointKernelRowGram_det_lt_le_meanEvent_compl
    {n r : ℕ} (hn : n ≠ 0) (target : ℝ → ℝ) (htarget : Measurable target)
    (x : Fin 5 → ℝ) (a : Fin 5 → Fin r) (T B W rho d : ℝ)
    (htargetBound : ∀ y, |target y| ≤ T)
    (hW : 0 ≤ W) (hB : 0 ≤ B) (hrho : 0 ≤ rho) :
    (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
      {z | (initializationSelectedPointKernelRowGram target x a z).det < d} ≤
      (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).map
        (outerFeatureMatrixEnvironmentTuple n r)
        (selectedPointScoreTruncatedMeanDeterminantEvent (n := n) (r := r) target x a W
          (d + 600 * rho *
            ((n : ℝ) * outerFeatureMatrixFiberPointScoreGramEntryEnvelope n (B + T) W +
              rho) ^ 4))ᶜ +
        ENNReal.ofReal (2 * Real.exp (-B ^ 2 / (2 * (trainableVariance n : ℝ)))) +
        ENNReal.ofReal
          ((∑ _k : Fin n, ∑ _i : Fin r,
            2 * Real.exp (-W ^ 2 / (2 * (outerWeightVariance r : ℝ)))) +
            50 * Real.exp (-rho ^ 2 /
              (2 * ∑ _k : Fin n, boundedIntervalSubgaussianVariance
                (-outerFeatureMatrixFiberPointScoreGramEntryEnvelope n (B + T) W)
                (outerFeatureMatrixFiberPointScoreGramEntryEnvelope n (B + T) W)))) := by
  let μ : Measure (InitializationCoordinate n r → ℝ) := initializationProbabilitySpace n r
  let X := outerFeatureMatrixEnvironmentTuple n r
  let D := selectedPointScoreTruncatedMeanDeterminantEvent (n := n) (r := r) target x a W
    (d + 600 * rho *
      ((n : ℝ) * outerFeatureMatrixFiberPointScoreGramEntryEnvelope n (B + T) W + rho) ^ 4)
  let F := selectedPointScoreFiberOutputBiasCapEvent n r B
  let E := F ∩ D
  let H : ENNReal := ENNReal.ofReal
    ((∑ _k : Fin n, ∑ _i : Fin r,
      2 * Real.exp (-W ^ 2 / (2 * (outerWeightVariance r : ℝ)))) +
      50 * Real.exp (-rho ^ 2 /
        (2 * ∑ _k : Fin n, boundedIntervalSubgaussianVariance
          (-outerFeatureMatrixFiberPointScoreGramEntryEnvelope n (B + T) W)
          (outerFeatureMatrixFiberPointScoreGramEntryEnvelope n (B + T) W))))
  have hD : MeasurableSet D :=
    measurableSet_selectedPointScoreTruncatedMeanDeterminantEvent
      target htarget x a W _
  have hF : MeasurableSet F := measurableSet_selectedPointScoreFiberOutputBiasCapEvent n r B
  have hE : MeasurableSet E := hF.inter hD
  have hresidual : ∀ e ∈ E, ∀ y,
      |outerFeatureMatrixFiberInitialResidualOffset e target y| ≤ B + T := by
    intro e he y
    exact abs_outerFeatureMatrixFiberInitialResidualOffset_le_of_biasCap
      target T B htargetBound e he.1 y
  have hdet : ∀ e ∈ E,
      d + 600 * rho *
        ((n : ℝ) * outerFeatureMatrixFiberPointScoreGramEntryEnvelope n (B + T) W +
          rho) ^ 4 ≤
        (outerFeatureMatrixFiberPointScoreTruncatedMeanMatrix e target
          (pointKernelExposedFixed e) x a W).det := by
    intro e he
    exact he.2
  have hbase : μ {z | (initializationSelectedPointKernelRowGram target x a z).det < d} ≤
      μ.map X Eᶜ + H := by
    simpa only [μ, X, H] using
      measure_initializationSelectedPointKernelRowGram_det_lt_le_of_meanDetOnly
        hn target htarget x a (B + T) W rho d E hE hW hrho hresidual hdet
  have hX : Measurable X := by
    unfold X outerFeatureMatrixEnvironmentTuple
    exact measurable_pi_lambda _ fun j ↦
      measurable_pi_apply (j : InitializationCoordinate n r)
  have hFtail : μ.map X Fᶜ ≤
      ENNReal.ofReal (2 * Real.exp (-B ^ 2 / (2 * (trainableVariance n : ℝ)))) := by
    rw [Measure.map_apply hX hF.compl,
      selectedPointScoreFiberOutputBiasCapEvent_compl_preimage]
    have hreal := initialization_outputBias_absTail_measure_le n r hB
    have hfinite : μ (outputBiasAbsTailEvent n r B) ≠ ∞ := measure_ne_top _ _
    rw [← ENNReal.ofReal_toReal hfinite]
    exact ENNReal.ofReal_le_ofReal (by simpa only [μ, Measure.real] using hreal)
  have hsplit : μ.map X Eᶜ ≤ μ.map X Dᶜ + μ.map X Fᶜ := by
    have hsubset : Eᶜ ⊆ Dᶜ ∪ Fᶜ := by
      intro e he
      by_cases hd : e ∈ D
      · exact Set.mem_union_right _ (by
          intro hf
          exact he ⟨hf, hd⟩)
      · exact Set.mem_union_left _ hd
    exact (measure_mono hsubset).trans (measure_union_le _ _)
  calc
    μ {z | (initializationSelectedPointKernelRowGram target x a z).det < d} ≤
        μ.map X Eᶜ + H := hbase
    _ ≤ (μ.map X Dᶜ + μ.map X Fᶜ) + H := add_le_add hsplit le_rfl
    _ ≤ (μ.map X Dᶜ +
        ENNReal.ofReal (2 * Real.exp (-B ^ 2 / (2 * (trainableVariance n : ℝ))))) + H := by
      gcongr
    _ = μ.map X Dᶜ +
        ENNReal.ofReal (2 * Real.exp (-B ^ 2 / (2 * (trainableVariance n : ℝ)))) + H := by
      ac_rfl

#print axioms measure_initializationSelectedPointKernelRowGram_det_lt_le_meanEvent_compl

end

end MMNNTrain
