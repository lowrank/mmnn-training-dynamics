import MMNNTrain.Initialization.Fields.FrozenResidual.InitializationFrozenResidualFiveRowGramWeightedCovariance
import MMNNTrain.Initialization.Covariance.InitializationOuterFeatureMatrixFiberRowSourceCoefficient

/-!
Deterministic perturbation bounds for section-weighted five-test covariances.

A source-uniform section error gives an explicit normalized-`L²` error for
each weighted trigonometric test.  Since the frozen sine covariance is a
contraction, this transfers to an entrywise covariance error without any
additional probabilistic input.
-/

namespace MMNNTrain

open MeasureTheory Set

noncomputable section

private instance : IsFiniteMeasure normalizedIntervalMeasure := ⟨by
  rw [normalizedIntervalMeasure_univ]
  norm_num⟩

private theorem ae_normalizedIntervalMeasure_mem_sourceIcc :
    ∀ᵐ x ∂normalizedIntervalMeasure, x ∈ Set.Icc (-1 : ℝ) 1 := by
  rw [normalizedIntervalMeasure]
  exact Measure.ae_smul_measure (ae_restrict_mem measurableSet_Icc) (1 / 2 : ENNReal)

private theorem measureUnivNNReal_normalizedIntervalMeasure :
    measureUnivNNReal normalizedIntervalMeasure = 1 := by
  change (normalizedIntervalMeasure Set.univ).toNNReal = 1
  rw [normalizedIntervalMeasure_univ]
  norm_num

/-- A unit-bounded section gives every weighted trigonometric test normalized-`L²`
norm at most two. -/
theorem norm_weightedTrigonometricFiveTestL2_le_two_of_abs_le_one
    (v : ℝ → ℝ) (hv : Continuous v)
    (hunit : ∀ x ∈ Set.Icc (-1 : ℝ) 1, |v x| ≤ 1) (j : Fin 5) :
    ‖weightedTrigonometricFiveTestL2 v hv j‖ ≤ 2 := by
  refine (Lp.norm_le_of_ae_bound (by norm_num : (0 : ℝ) ≤ 2) ?_).trans_eq ?_
  · filter_upwards [weightedTrigonometricFiveTestL2_coeFn_ae v hv j,
      ae_normalizedIntervalMeasure_mem_sourceIcc] with x hrep hx
    rw [hrep, Real.norm_eq_abs]
    unfold weightedTrigonometricFiveTest
    rw [abs_mul]
    calc
      |v x| * |trigonometricFiveTest j x| ≤ 1 * 2 := by
        gcongr
        · exact hunit x hx
        · exact abs_trigonometricFiveTest_le_two j x
      _ = 2 := by norm_num
  · simp [measureUnivNNReal_normalizedIntervalMeasure]

/-- Uniform section closeness on the normalized source interval gives the
corresponding weighted-test `L²` bound. -/
theorem norm_sub_weightedTrigonometricFiveTestL2_le_of_uniform
    (v w : ℝ → ℝ) (hv : Continuous v) (hw : Continuous w)
    {delta : ℝ} (hdelta : 0 ≤ delta)
    (hclose : ∀ x ∈ Set.Icc (-1 : ℝ) 1, |v x - w x| ≤ delta)
    (j : Fin 5) :
    ‖weightedTrigonometricFiveTestL2 v hv j -
        weightedTrigonometricFiveTestL2 w hw j‖ ≤ 2 * delta := by
  let hvLp := weightedTrigonometricFiveTest_memLpTwo v hv j
  let hwLp := weightedTrigonometricFiveTest_memLpTwo w hw j
  change ‖hvLp.toLp (weightedTrigonometricFiveTest v j) -
      hwLp.toLp (weightedTrigonometricFiveTest w j)‖ ≤ 2 * delta
  rw [← MemLp.toLp_sub hvLp hwLp]
  refine (Lp.norm_le_of_ae_bound
    (f := (hvLp.sub hwLp).toLp
      (weightedTrigonometricFiveTest v j - weightedTrigonometricFiveTest w j))
    (C := 2 * delta) (mul_nonneg (by norm_num) hdelta) ?_).trans_eq ?_
  · filter_upwards [(hvLp.sub hwLp).coeFn_toLp,
      ae_normalizedIntervalMeasure_mem_sourceIcc] with x hrep hx
    rw [hrep, Real.norm_eq_abs]
    simp only [Pi.sub_apply]
    unfold weightedTrigonometricFiveTest
    rw [← sub_mul, abs_mul]
    calc
      |v x - w x| * |trigonometricFiveTest j x| ≤ delta * 2 := by
        gcongr
        · exact hclose x hx
        · exact abs_trigonometricFiveTest_le_two j x
      _ = 2 * delta := by ring
  · simp [measureUnivNNReal_normalizedIntervalMeasure]

private theorem abs_inner_continuousLinearMap_sub_le_eight_mul
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (C : E →L[ℝ] E) (hC : ‖C‖ ≤ 1)
    (f₁ f₀ g₁ g₀ : E) {delta : ℝ} (hdelta : 0 ≤ delta)
    (hf₁ : ‖f₁‖ ≤ 2) (hg₀ : ‖g₀‖ ≤ 2)
    (hf : ‖f₁ - f₀‖ ≤ 2 * delta) (hg : ‖g₁ - g₀‖ ≤ 2 * delta) :
    |inner ℝ (C f₁) g₁ - inner ℝ (C f₀) g₀| ≤ 8 * delta := by
  have hfirst : |inner ℝ (C f₁) (g₁ - g₀)| ≤ 4 * delta := by
    calc
      |inner ℝ (C f₁) (g₁ - g₀)| ≤ ‖C f₁‖ * ‖g₁ - g₀‖ :=
        abs_real_inner_le_norm _ _
      _ ≤ (‖C‖ * ‖f₁‖) * ‖g₁ - g₀‖ := by
        gcongr
        exact C.le_opNorm f₁
      _ ≤ (1 * 2) * (2 * delta) := by gcongr
      _ = 4 * delta := by ring
  have hsecond : |inner ℝ (C (f₁ - f₀)) g₀| ≤ 4 * delta := by
    calc
      |inner ℝ (C (f₁ - f₀)) g₀| ≤ ‖C (f₁ - f₀)‖ * ‖g₀‖ :=
        abs_real_inner_le_norm _ _
      _ ≤ (‖C‖ * ‖f₁ - f₀‖) * ‖g₀‖ := by
        gcongr
        exact C.le_opNorm (f₁ - f₀)
      _ ≤ (1 * (2 * delta)) * 2 := by gcongr
      _ = 4 * delta := by ring
  calc
    |inner ℝ (C f₁) g₁ - inner ℝ (C f₀) g₀| =
        |inner ℝ (C f₁) (g₁ - g₀) + inner ℝ (C (f₁ - f₀)) g₀| := by
      rw [map_sub, inner_sub_left, inner_sub_right]
      ring
    _ ≤ |inner ℝ (C f₁) (g₁ - g₀)| +
        |inner ℝ (C (f₁ - f₀)) g₀| := abs_add_le _ _
    _ ≤ 4 * delta + 4 * delta := add_le_add hfirst hsecond
    _ = 8 * delta := by ring

/-- Replacing a unit-bounded section by a uniformly close unit-bounded section
changes every frozen sine-covariance five-test entry by at most `8 * delta`. -/
theorem abs_frozenHiddenTaylorConditionalSineCovariance_weightedTest_sub_le
    {n r M : ℕ} (hn : n ≠ 0) (e : NonAmplitudeEnvironment n r)
    (v w : ℝ → ℝ) (hv : Continuous v) (hw : Continuous w)
    (hvunit : ∀ x ∈ Set.Icc (-1 : ℝ) 1, |v x| ≤ 1)
    (hwunit : ∀ x ∈ Set.Icc (-1 : ℝ) 1, |w x| ≤ 1)
    {delta : ℝ} (hdelta : 0 ≤ delta)
    (hclose : ∀ x ∈ Set.Icc (-1 : ℝ) 1, |v x - w x| ≤ delta)
    (i j : Fin 5) :
    |inner ℝ
        (frozenHiddenTaylorConditionalSineCovariance n r M e
          (weightedTrigonometricFiveTestL2 v hv i))
        (weightedTrigonometricFiveTestL2 v hv j) -
      inner ℝ
        (frozenHiddenTaylorConditionalSineCovariance n r M e
          (weightedTrigonometricFiveTestL2 w hw i))
        (weightedTrigonometricFiveTestL2 w hw j)| ≤ 8 * delta := by
  apply abs_inner_continuousLinearMap_sub_le_eight_mul
    (frozenHiddenTaylorConditionalSineCovariance n r M e)
    (norm_frozenHiddenTaylorConditionalSineCovariance_le_one hn r M e)
    (weightedTrigonometricFiveTestL2 v hv i)
    (weightedTrigonometricFiveTestL2 w hw i)
    (weightedTrigonometricFiveTestL2 v hv j)
    (weightedTrigonometricFiveTestL2 w hw j) hdelta
  · exact norm_weightedTrigonometricFiveTestL2_le_two_of_abs_le_one v hv hvunit i
  · exact norm_weightedTrigonometricFiveTestL2_le_two_of_abs_le_one w hw hwunit j
  · exact norm_sub_weightedTrigonometricFiveTestL2_le_of_uniform
      v w hv hw hdelta hclose i
  · exact norm_sub_weightedTrigonometricFiveTestL2_le_of_uniform
      v w hv hw hdelta hclose j

end

end MMNNTrain
