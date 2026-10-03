import MMNNTrain.Initialization.Covariance.InitializationOuterFeatureMatrixFiberFivePopulationReferencePSD
import MMNNTrain.Initialization.Covariance.InitializationOuterFeatureMatrixFiberFivePopulationReferenceMargin
import MMNNTrain.Initialization.Covariance.InitializationTrigonometricFiveGramMeasurability

/-!
Strict positivity of the unconditional five-mode reference from actual
complete-row Gram witnesses.

This is a finite measure-theoretic bridge: a positive-measure set on which
the actual normalized row Gram is nonsingular forces the deterministic
population reference to be positive definite.  It does not prove that the
explicit row-Gram event has positive probability.
-/

namespace MMNNTrain

open MeasureTheory ProbabilityTheory

noncomputable section

/-- Every actual complete-row normalized Gram entry is integrable under the
initialization law. -/
theorem integrable_initializationOuterFeatureMatrixFiberFiveNormalizedRowGramMatrix_apply
    {n r : ℕ} (hn : n ≠ 0) (i j : Fin 5) :
    Integrable (fun z ↦ initializationOuterFeatureMatrixFiberFiveNormalizedRowGramMatrix z i j)
      (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)) := by
  let E := outerFeatureMatrixEnvironmentTuple n r
  let R := initializationOuterFeatureMatrix n r
  let f : ((Finset.univ \ initializationOuterFeatureCoordinates n r :
      Finset (InitializationCoordinate n r)) → ℝ) × (Fin n → ℝ × (Fin r → ℝ)) → ℝ :=
    fun p ↦ outerFeatureMatrixFiberTrigonometricFiveNormalizedRowSum p.1 p.2 i j
  have hE : Measurable E := by
    dsimp [E, outerFeatureMatrixEnvironmentTuple]
    exact measurable_pi_lambda _
      (fun q ↦ measurable_pi_apply (q : InitializationCoordinate n r))
  have hR : Measurable R := by
    simpa only [R] using measurable_initializationOuterFeatureMatrix n r
  have hf : Measurable f := by
    simpa only [f] using
      measurable_uncurry_outerFeatureMatrixFiberTrigonometricFiveNormalizedRowSum
        (n := n) (r := r) i j
  have hER : Measurable (fun z : InitializationCoordinate n r → ℝ ↦ (E z, R z)) := hE.prodMk hR
  have hmeas : Measurable (fun z : InitializationCoordinate n r → ℝ ↦
      initializationOuterFeatureMatrixFiberFiveNormalizedRowGramMatrix z i j) := by
    change Measurable (fun z ↦ f (E z, R z))
    exact hf.comp hER
  refine Integrable.of_bound hmeas.aestronglyMeasurable (n : ℝ) ?_
  filter_upwards with z
  rw [Real.norm_eq_abs]
  change |outerFeatureMatrixFiberTrigonometricFiveNormalizedRowSum (E z) (R z) i j| ≤ _
  calc
    |outerFeatureMatrixFiberTrigonometricFiveNormalizedRowSum (E z) (R z) i j| ≤
        ∑ k, |outerFeatureMatrixFiberTrigonometricFiveNormalizedRowProduct
          (E z) i j k (R z k)| := by
      exact Finset.abs_sum_le_sum_abs _ Finset.univ
    _ ≤ ∑ _k : Fin n, (1 : ℝ) := by
      apply Finset.sum_le_sum
      intro k _
      exact abs_outerFeatureMatrixFiberTrigonometricFiveNormalizedRowProduct_le_one
        hn (E z) i j k (R z k)
    _ = (n : ℝ) := by simp

theorem dotProduct_mulVec_populationReference_eq_integral_actualGram
    {n r : ℕ} (hn : n ≠ 0) (x : Fin 5 → ℝ) :
    dotProduct x (Matrix.mulVec
      (initializationOuterFeatureMatrixFiberFivePopulationReference n r) x) =
      ∫ z, dotProduct x (Matrix.mulVec
        (initializationOuterFeatureMatrixFiberFiveNormalizedRowGramMatrix z) x)
          ∂(initializationProbabilitySpace n r :
            Measure (InitializationCoordinate n r → ℝ)) := by
  let μ : Measure (InitializationCoordinate n r → ℝ) := initializationProbabilitySpace n r
  have hintegrable (i j : Fin 5) :
      Integrable (fun z ↦ initializationOuterFeatureMatrixFiberFiveNormalizedRowGramMatrix z i j)
        μ := by
    simpa only [μ] using
      integrable_initializationOuterFeatureMatrixFiberFiveNormalizedRowGramMatrix_apply hn i j
  change (∑ i, x i * ∑ j,
      (initializationOuterFeatureMatrixFiberFivePopulationReference n r i j) * x j) = _
  simp_rw [initializationOuterFeatureMatrixFiberFivePopulationReference_apply_eq_integral_gram hn]
  calc
    ∑ i, x i * ∑ j,
        (∫ z, initializationOuterFeatureMatrixFiberFiveNormalizedRowGramMatrix z i j ∂μ) * x j =
        ∑ i, ∑ j, x i *
          ((∫ z,
            initializationOuterFeatureMatrixFiberFiveNormalizedRowGramMatrix z i j ∂μ) * x j) :=
        by
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.mul_sum]
    _ = ∑ i, ∑ j, ∫ z,
        x i * initializationOuterFeatureMatrixFiberFiveNormalizedRowGramMatrix z i j * x j ∂μ := by
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      simp only [← integral_mul_const, ← integral_const_mul, mul_assoc]
    _ = ∫ z, ∑ i, ∑ j,
        x i * initializationOuterFeatureMatrixFiberFiveNormalizedRowGramMatrix z i j * x j ∂μ := by
      symm
      calc
        ∫ z, ∑ i, ∑ j,
            x i * initializationOuterFeatureMatrixFiberFiveNormalizedRowGramMatrix z i j * x j ∂μ =
            ∑ i, ∫ z, ∑ j,
              x i * initializationOuterFeatureMatrixFiberFiveNormalizedRowGramMatrix z i j * x j
                ∂μ :=
          integral_finsetSum Finset.univ fun i _ ↦
            integrable_finsetSum Finset.univ fun j _ ↦
              ((hintegrable i j).const_mul (x i)).mul_const (x j)
        _ = ∑ i, ∑ j, ∫ z,
            x i * initializationOuterFeatureMatrixFiberFiveNormalizedRowGramMatrix z i j * x j
              ∂μ := by
          apply Finset.sum_congr rfl
          intro i _
          rw [integral_finsetSum Finset.univ fun j _ ↦
            ((hintegrable i j).const_mul (x i)).mul_const (x j)]
    _ = ∫ z, dotProduct x (Matrix.mulVec
        (initializationOuterFeatureMatrixFiberFiveNormalizedRowGramMatrix z) x) ∂μ := by
      apply integral_congr_ae
      filter_upwards with z
      simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      ring

/-- A positive-measure family of nonsingular actual complete-row Grams forces
the deterministic unconditional population reference to be positive definite. -/
theorem posDef_initializationOuterFeatureMatrixFiberFivePopulationReference_of_actual_det_pos
    {n r : ℕ} (hn : n ≠ 0) (E : Set (InitializationCoordinate n r → ℝ))
    (hE : 0 < (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)) E)
    (hdet : ∀ z ∈ E,
      0 < (initializationOuterFeatureMatrixFiberFiveNormalizedRowGramMatrix z).det) :
    (initializationOuterFeatureMatrixFiberFivePopulationReference n r).PosDef := by
  let μ : Measure (InitializationCoordinate n r → ℝ) := initializationProbabilitySpace n r
  have hintegrable_entry (i j : Fin 5) :
      Integrable (fun z ↦
        initializationOuterFeatureMatrixFiberFiveNormalizedRowGramMatrix z i j) μ := by
    simpa only [μ] using
      integrable_initializationOuterFeatureMatrixFiberFiveNormalizedRowGramMatrix_apply hn i j
  apply Matrix.PosDef.of_dotProduct_mulVec_pos
  · exact initializationOuterFeatureMatrixFiberFivePopulationReference_isHermitian hn
  · intro x hx
    simp only [star_trivial]
    have hintegrable : Integrable (fun z ↦ dotProduct x
        (Matrix.mulVec
          (initializationOuterFeatureMatrixFiberFiveNormalizedRowGramMatrix z) x)) μ := by
      change Integrable (fun z ↦ ∑ i, x i * ∑ j,
        initializationOuterFeatureMatrixFiberFiveNormalizedRowGramMatrix z i j * x j) μ
      apply integrable_finsetSum Finset.univ
      intro i _
      exact (integrable_finsetSum Finset.univ fun j _ ↦
        (hintegrable_entry i j).mul_const (x j)).const_mul (x i)
    have hnonneg (z : InitializationCoordinate n r → ℝ) :
        0 ≤ dotProduct x
          (Matrix.mulVec
            (initializationOuterFeatureMatrixFiberFiveNormalizedRowGramMatrix z) x) := by
      have hpos := posSemidef_initializationOuterFeatureMatrixFiberFiveNormalizedRowGramMatrix z
      exact hpos.dotProduct_mulVec_nonneg x
    rw [dotProduct_mulVec_populationReference_eq_integral_actualGram hn x]
    exact (MeasureTheory.integral_pos_iff_support_of_nonneg hnonneg hintegrable).mpr
      (by
        apply lt_of_lt_of_le hE
        apply measure_mono
        intro z hz
        rw [Function.mem_support]
        have hpos := posSemidef_initializationOuterFeatureMatrixFiberFiveNormalizedRowGramMatrix z
        have hgram : (initializationOuterFeatureMatrixFiberFiveNormalizedRowGramMatrix z).PosDef :=
          hpos.posDef_iff_det_ne_zero.mpr (ne_of_gt (hdet z hz))
        exact ne_of_gt (by simpa only [star_trivial] using hgram.dotProduct_mulVec_pos hx))

/-- A positive-measure actual Gram determinant event gives a strictly positive
determinant for the unconditional population reference. -/
theorem det_initializationOuterFeatureMatrixFiberFivePopulationReference_pos_of_actual_det_pos
    {n r : ℕ} (hn : n ≠ 0) (E : Set (InitializationCoordinate n r → ℝ))
    (hE : 0 < (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)) E)
    (hdet : ∀ z ∈ E,
      0 < (initializationOuterFeatureMatrixFiberFiveNormalizedRowGramMatrix z).det) :
    0 < (initializationOuterFeatureMatrixFiberFivePopulationReference n r).det :=
  (posDef_initializationOuterFeatureMatrixFiberFivePopulationReference_of_actual_det_pos
    hn E hE hdet).det_pos

/-- A positive-probability trigonometric row-Gram determinant event forces
strict positivity of the unconditional population reference determinant. -/
theorem det_initializationOuterFeatureMatrixFiberFivePopulationReference_pos_of_map_rowGramDetEvent
    {n r : ℕ} (hn : n ≠ 0) {delta : ℝ} (hdelta : 0 < delta)
    (hmeasure : 0 < ((initializationProbabilitySpace n r :
      Measure (InitializationCoordinate n r → ℝ)).map
        (nonAmplitudeEnvironmentTuple n r))
      (RealTrigPolynomial.sourceTrigonometricFiveOutputAnalysisRowGramDetEvent
        (n := n) (r := r) delta)) :
    0 < (initializationOuterFeatureMatrixFiberFivePopulationReference n r).det := by
  let μ : Measure (InitializationCoordinate n r → ℝ) := initializationProbabilitySpace n r
  let D := RealTrigPolynomial.sourceTrigonometricFiveOutputAnalysisRowGramDetEvent
    (n := n) (r := r) delta
  let E := (nonAmplitudeEnvironmentTuple n r) ⁻¹' D
  have hEnvironment : Measurable (nonAmplitudeEnvironmentTuple n r) := by
    unfold nonAmplitudeEnvironmentTuple
    exact measurable_pi_lambda _ fun j ↦ measurable_pi_apply (j : InitializationCoordinate n r)
  have hE : 0 < μ E := by
    change 0 < μ ((nonAmplitudeEnvironmentTuple n r) ⁻¹' D)
    rw [← Measure.map_apply hEnvironment]
    · simpa only [μ, D] using hmeasure
    · simpa only [D] using
        RealTrigPolynomial.measurableSet_sourceTrigonometricFiveOutputAnalysisRowGramDetEvent delta
  apply det_initializationOuterFeatureMatrixFiberFivePopulationReference_pos_of_actual_det_pos
    hn E hE
  intro z hz
  change delta ≤ (RealTrigPolynomial.sourceTrigonometricFiveOutputAnalysisRowGram
    (nonAmplitudeEnvironmentTuple n r z)).det at hz
  rw [initializationOuterFeatureMatrixFiberFiveNormalizedRowGramMatrix_eq_width_smul_rowGram,
    outerFeatureMatrixReassembly_environment_rows_eq]
  simpa only [Matrix.det_smul, Fintype.card_fin] using
    mul_pos (pow_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)) 5) (lt_of_lt_of_le hdelta hz)

/-- A subunit real tail for the mapped raw row-Gram determinant event makes
that event have positive probability. -/
theorem map_rowGramDetEvent_measure_pos_of_subunit_tail
    {n r : ℕ} {delta : ℝ}
    (htail : ((initializationProbabilitySpace n r :
      Measure (InitializationCoordinate n r → ℝ)).map
        (nonAmplitudeEnvironmentTuple n r)).real
      (RealTrigPolynomial.sourceTrigonometricFiveOutputAnalysisRowGramDetEvent
        (n := n) (r := r) delta)ᶜ < 1) :
    0 < ((initializationProbabilitySpace n r :
      Measure (InitializationCoordinate n r → ℝ)).map
        (nonAmplitudeEnvironmentTuple n r))
      (RealTrigPolynomial.sourceTrigonometricFiveOutputAnalysisRowGramDetEvent
        (n := n) (r := r) delta) := by
  let μ : Measure (InitializationCoordinate n r → ℝ) := initializationProbabilitySpace n r
  let D := RealTrigPolynomial.sourceTrigonometricFiveOutputAnalysisRowGramDetEvent
    (n := n) (r := r) delta
  let ν := μ.map (nonAmplitudeEnvironmentTuple n r)
  have hEnvironment : Measurable (nonAmplitudeEnvironmentTuple n r) := by
    unfold nonAmplitudeEnvironmentTuple
    exact measurable_pi_lambda _ fun j ↦ measurable_pi_apply (j : InitializationCoordinate n r)
  let _ : IsProbabilityMeasure μ := by
    dsimp only [μ]
    infer_instance
  let _ : IsProbabilityMeasure ν :=
    Measure.isProbabilityMeasure_map hEnvironment.aemeasurable
  have hcomplement : ν.real D + ν.real Dᶜ = 1 := by
    dsimp only [D]
    exact probReal_add_probReal_compl
      (RealTrigPolynomial.measurableSet_sourceTrigonometricFiveOutputAnalysisRowGramDetEvent delta)
  have htail' : ν.real Dᶜ < 1 := by
    simpa only [ν, μ, D] using htail
  have hmeasureReal : 0 < ν.real D := by
    linarith
  change 0 < ν D
  rw [← MeasureTheory.ofReal_measureReal]
  exact ENNReal.ofReal_pos.mpr hmeasureReal

/-- A subunit real tail for the mapped raw row-Gram determinant event forces
strict positivity of the unconditional population reference determinant. -/
theorem det_populationReference_pos_of_subunit_rowGramTail
    {n r : ℕ} (hn : n ≠ 0) {delta : ℝ} (hdelta : 0 < delta)
    (htail : ((initializationProbabilitySpace n r :
      Measure (InitializationCoordinate n r → ℝ)).map
        (nonAmplitudeEnvironmentTuple n r)).real
      (RealTrigPolynomial.sourceTrigonometricFiveOutputAnalysisRowGramDetEvent
        (n := n) (r := r) delta)ᶜ < 1) :
    0 < (initializationOuterFeatureMatrixFiberFivePopulationReference n r).det :=
  det_initializationOuterFeatureMatrixFiberFivePopulationReference_pos_of_map_rowGramDetEvent
    hn hdelta (map_rowGramDetEvent_measure_pos_of_subunit_tail htail)

/-- A positive-probability raw row-Gram determinant event supplies the
existing initialized five-Gram margin ledger around the canonical reference. -/
theorem exists_initializationOuterFeatureMatrixFiniteFiveMargin_of_map_rowGramDetEvent
    {n r : ℕ} (hn : n ≠ 0) {delta epsilon : ℝ} (hdelta : 0 < delta)
    (hmeasure : 0 < ((initializationProbabilitySpace n r :
      Measure (InitializationCoordinate n r → ℝ)).map
        (nonAmplitudeEnvironmentTuple n r))
      (RealTrigPolynomial.sourceTrigonometricFiveOutputAnalysisRowGramDetEvent
        (n := n) (r := r) delta))
    (hepsilon : 0 ≤ epsilon) :
    ∃ rho : Matrix (Fin 5) (Fin 5) ℝ, (∀ i j, 0 < rho i j) ∧
      (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
          (finiteFiveGramQuadraticMarginBadEvent
            (initializationOuterFeatureMatrixFiberFiveNormalizedRowGramMatrix
              (n := n) (r := r))
            (((initializationOuterFeatureMatrixFiberFivePopulationReference n r).det / 2) /
              (5 * (n : ℝ)) ^ 4) epsilon) ≤
        50 * ENNReal.ofReal (Real.exp (-epsilon ^ 2 /
          (2 * ∑ _k : Fin n, boundedIntervalSubgaussianVariance (-1) 1))) +
          (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
            (initializationOuterFeatureMatrixFiberFiveMeanReferenceEntrywiseEvent
              (n := n) (r := r)
              (initializationOuterFeatureMatrixFiberFivePopulationReference n r) rho)ᶜ := by
  exact exists_initializationOuterFeatureMatrixFiniteFiveMargin_measure_le_add_populationReference
    hn (det_initializationOuterFeatureMatrixFiberFivePopulationReference_pos_of_map_rowGramDetEvent
      hn hdelta hmeasure) hepsilon

end

end MMNNTrain
