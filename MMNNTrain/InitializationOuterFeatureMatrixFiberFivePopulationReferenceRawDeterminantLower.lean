import MMNNTrain.InitializationOuterFeatureMatrixFiberFivePopulationReferenceActualWitness
import MMNNTrain.FiniteFiveGramQuadraticMarginDeterminant

/-!
A quantitative population-reference margin from a measurable raw row-Gram
determinant event.  This keeps the genuinely analytic input as the probability
of that event; the expectation and finite-dimensional spectral loss are
handled here once and for all.
-/

namespace MMNNTrain

open MeasureTheory ProbabilityTheory Set

noncomputable section

/-- A raw five-mode row-Gram determinant threshold of probability at least
`p` supplies the explicit population-reference determinant lower bound
`(n * p * delta / 625)^5`.

The factor `625 = 5^4` is the sharp finite trace/determinant-to-quadratic
loss for one row Gram. -/
theorem
    initializationOuterFeatureMatrixFiberFivePopulationReference_det_lower_of_map_rowGramDetEvent
    {n r : ℕ} (hn : n ≠ 0) {delta p : ℝ} (hdelta : 0 ≤ delta) (hp : 0 ≤ p)
    (hprob : p ≤ ((initializationProbabilitySpace n r :
      Measure (InitializationCoordinate n r → ℝ)).map
        (nonAmplitudeEnvironmentTuple n r)).real
      (RealTrigPolynomial.sourceTrigonometricFiveOutputAnalysisRowGramDetEvent
        (n := n) (r := r) delta)) :
    ((n : ℝ) * p * delta / 625) ^ 5 ≤
      (initializationOuterFeatureMatrixFiberFivePopulationReference n r).det := by
  let mu : Measure (InitializationCoordinate n r → ℝ) := initializationProbabilitySpace n r
  let nu := mu.map (nonAmplitudeEnvironmentTuple n r)
  let event := RealTrigPolynomial.sourceTrigonometricFiveOutputAnalysisRowGramDetEvent
    (n := n) (r := r) delta
  let preimage := (nonAmplitudeEnvironmentTuple n r) ⁻¹' event
  have hEnvironment : Measurable (nonAmplitudeEnvironmentTuple n r) := by
    unfold nonAmplitudeEnvironmentTuple
    exact measurable_pi_lambda _ fun j ↦ measurable_pi_apply (j : InitializationCoordinate n r)
  have hevent : MeasurableSet event := by
    dsimp only [event]
    exact RealTrigPolynomial.measurableSet_sourceTrigonometricFiveOutputAnalysisRowGramDetEvent _
  let _ : IsProbabilityMeasure mu := by
    dsimp only [mu]
    infer_instance
  have hpreimage : MeasurableSet preimage := hEnvironment hevent
  have hmeasure : mu.real preimage = nu.real event := by
    change (mu preimage).toReal = (mu.map (nonAmplitudeEnvironmentTuple n r) event).toReal
    rw [Measure.map_apply hEnvironment hevent]
  have hp_preimage : p ≤ mu.real preimage := by
    rw [hmeasure]
    simpa only [nu, mu, event] using hprob
  have hn_nonneg : 0 ≤ (n : ℝ) := Nat.cast_nonneg _
  have hscale_nonneg : 0 ≤ (n : ℝ) * delta / 625 := by positivity
  have hmargin_nonneg : 0 ≤ (n : ℝ) * p * delta / 625 := by positivity
  apply finiteFiveGram_det_lower_of_quadratic_margin
    (initializationOuterFeatureMatrixFiberFivePopulationReference n r)
    (posSemidef_initializationOuterFeatureMatrixFiberFivePopulationReference hn)
    hmargin_nonneg
  intro x
  let quadratic := fun z : InitializationCoordinate n r → ℝ ↦
    dotProduct x (Matrix.mulVec
      (initializationOuterFeatureMatrixFiberFiveNormalizedRowGramMatrix z) x)
  have hintegrable : Integrable quadratic mu := by
    change Integrable (fun z ↦ ∑ i, x i * ∑ j,
      initializationOuterFeatureMatrixFiberFiveNormalizedRowGramMatrix z i j * x j) mu
    apply integrable_finsetSum Finset.univ
    intro i _
    exact (integrable_finsetSum Finset.univ fun j _ ↦
      (integrable_initializationOuterFeatureMatrixFiberFiveNormalizedRowGramMatrix_apply
        hn i j).mul_const (x j)).const_mul (x i)
  have hnonneg (z : InitializationCoordinate n r → ℝ) : 0 ≤ quadratic z := by
    dsimp only [quadratic]
    have hpsd := posSemidef_initializationOuterFeatureMatrixFiberFiveNormalizedRowGramMatrix z
    exact hpsd.dotProduct_mulVec_nonneg x
  have hgood (z : InitializationCoordinate n r → ℝ) (hz : z ∈ preimage) :
      ((n : ℝ) * delta / 625) * dotProduct x x ≤ quadratic z := by
    change delta ≤ (RealTrigPolynomial.sourceTrigonometricFiveOutputAnalysisRowGram
      (nonAmplitudeEnvironmentTuple n r z)).det at hz
    have hraw := Matrix.quadratic_lower_fin_five_of_posSemidef_det_lower_trace_upper
      (RealTrigPolynomial.sourceTrigonometricFiveOutputAnalysisRowGram
        (nonAmplitudeEnvironmentTuple n r z))
      (RealTrigPolynomial.posSemidef_sourceTrigonometricFiveOutputAnalysisRowGram _)
      hz
      (RealTrigPolynomial.trace_sourceTrigonometricFiveOutputAnalysisRowGram_le_five hn _)
      (by norm_num) x
    norm_num at hraw
    calc
      ((n : ℝ) * delta / 625) * dotProduct x x =
          (n : ℝ) * ((delta / 625) * dotProduct x x) := by ring
      _ ≤ (n : ℝ) * dotProduct x (Matrix.mulVec
          (RealTrigPolynomial.sourceTrigonometricFiveOutputAnalysisRowGram
            (nonAmplitudeEnvironmentTuple n r z)) x) :=
        mul_le_mul_of_nonneg_left hraw hn_nonneg
      _ = quadratic z := by
        dsimp only [quadratic]
        rw [initializationOuterFeatureMatrixFiberFiveNormalizedRowGramMatrix_eq_width_smul_rowGram,
          outerFeatureMatrixReassembly_environment_rows_eq]
        simp only [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
  let lower : ℝ := ((n : ℝ) * delta / 625) * dotProduct x x
  let indicator := preimage.indicator fun _ ↦ lower
  have hlower_nonneg : 0 ≤ lower := by
    dsimp only [lower]
    exact mul_nonneg hscale_nonneg (by
      simpa only [star_trivial] using dotProduct_star_self_nonneg x)
  have hindicator_integrable : Integrable indicator mu := by
    dsimp only [indicator]
    rw [integrable_indicator_iff hpreimage]
    exact integrableOn_const
  have hindicator_le (z : InitializationCoordinate n r → ℝ) : indicator z ≤ quadratic z := by
    by_cases hz : z ∈ preimage
    · simpa [indicator, hz] using hgood z hz
    · simpa [indicator, hz] using hnonneg z
  have hintegral : (∫ z, indicator z ∂mu) ≤ ∫ z, quadratic z ∂mu :=
    integral_mono_ae hindicator_integrable hintegrable
      (Filter.Eventually.of_forall hindicator_le)
  have hlower_integral : lower * mu.real preimage ≤ ∫ z, quadratic z ∂mu := by
    calc
      lower * mu.real preimage = ∫ z, indicator z ∂mu := by
        dsimp only [indicator]
        rw [integral_indicator_const lower hpreimage]
        simp only [smul_eq_mul, mul_comm]
      _ ≤ _ := hintegral
  rw [dotProduct_mulVec_populationReference_eq_integral_actualGram hn x]
  calc
    ((n : ℝ) * p * delta / 625) * dotProduct x x = p * lower := by
      dsimp only [lower]
      ring
    _ ≤ mu.real preimage * lower := mul_le_mul_of_nonneg_right hp_preimage hlower_nonneg
    _ = lower * mu.real preimage := by ring
    _ ≤ ∫ z, quadratic z ∂mu := hlower_integral

end

end MMNNTrain
