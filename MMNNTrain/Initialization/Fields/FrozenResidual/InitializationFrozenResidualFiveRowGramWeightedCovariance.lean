import MMNNTrain.Initialization.Fields.FrozenTaylor.InitializationFrozenHiddenTaylorConditionalResidualSectionFiveGram
import MMNNTrain.Initialization.Fields.FrozenTaylor.InitializationFrozenHiddenTaylorConditionalSineCovariance

/-!
The frozen residual five-row Gram as a weighted sine-covariance matrix.

Multiplication of each trigonometric test by the fixed residual section moves
that section from the frozen sine row to the test.  This gives the exact
deterministic algebraic bridge to the existing unweighted sine covariance.
-/

namespace MMNNTrain

open MeasureTheory

noncomputable section

/-- A continuous section times one of the five fixed trigonometric tests. -/
def weightedTrigonometricFiveTest (v : ℝ → ℝ) (j : Fin 5) : ℝ → ℝ :=
  fun x ↦ v x * trigonometricFiveTest j x

/-- A continuous weighted trigonometric test belongs to normalized-source `L²`. -/
theorem weightedTrigonometricFiveTest_memLpTwo
    (v : ℝ → ℝ) (hv : Continuous v) (j : Fin 5) :
    MemLp (weightedTrigonometricFiveTest v j) 2 normalizedIntervalMeasure := by
  have hcontinuous : Continuous (weightedTrigonometricFiveTest v j) :=
    hv.mul (continuous_trigonometricFiveTest j)
  rw [memLp_two_iff_integrable_sq hcontinuous.aestronglyMeasurable]
  rw [normalizedIntervalMeasure]
  exact (hcontinuous.pow 2).integrableOn_Icc.smul_measure (by norm_num)

/-- The normalized-`L²` realization of a section-weighted trigonometric test. -/
def weightedTrigonometricFiveTestL2
    (v : ℝ → ℝ) (hv : Continuous v) (j : Fin 5) :
    Lp ℝ 2 normalizedIntervalMeasure :=
  (weightedTrigonometricFiveTest_memLpTwo v hv j).toLp
    (weightedTrigonometricFiveTest v j)

/-- The weighted `L²` representative has its defining value almost everywhere. -/
theorem weightedTrigonometricFiveTestL2_coeFn_ae
    (v : ℝ → ℝ) (hv : Continuous v) (j : Fin 5) :
    weightedTrigonometricFiveTestL2 v hv j =ᵐ[normalizedIntervalMeasure]
      weightedTrigonometricFiveTest v j :=
  (weightedTrigonometricFiveTest_memLpTwo v hv j).coeFn_toLp

/-- Moving the section multiplier from a frozen sine row to a trigonometric
test preserves their real `L²` pairing. -/
theorem inner_trigonometricFiveTestL2_frozenSineSection_eq_weighted
    {n r M : ℕ} (e : NonAmplitudeEnvironment n r)
    (v : ℝ → ℝ) (hv : Continuous v) (j : Fin 5) (k : Fin n) :
    inner ℝ (trigonometricFiveTestL2 j)
        (frozenHiddenTaylorConditionalSineSectionL2 n r M e v hv k) =
      inner ℝ (frozenHiddenTaylorConditionalSineFeatureL2 n r M e k)
        (weightedTrigonometricFiveTestL2 v hv j) := by
  rw [L2.inner_def, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [trigonometricFiveTestL2_coeFn_ae j,
    frozenHiddenTaylorConditionalSineSectionL2_coeFn_ae n r M e v hv k,
    frozenHiddenTaylorConditionalSineFeatureL2_coeFn_ae n r M e k,
    weightedTrigonometricFiveTestL2_coeFn_ae v hv j] with x htest hsection hfeature hweighted
  rw [htest, hsection, hfeature, hweighted]
  simp only [RCLike.inner_apply, conj_trivial]
  unfold frozenHiddenTaylorConditionalSineSection weightedTrigonometricFiveTest
  ring

/-- Each analysis-matrix entry is the normalized covariance coordinate of
the corresponding weighted test. -/
theorem frozenResidualFiveAnalysisMatrix_apply_eq_weightedSineCoordinate
    {n r M : ℕ} (e : NonAmplitudeEnvironment n r)
    (v : ℝ → ℝ) (hv : Continuous v) (j : Fin 5) (k : Fin n) :
    frozenResidualFiveAnalysisMatrix (M := M) e v hv j k =
      (Real.sqrt (n : ℝ))⁻¹ *
        inner ℝ (frozenHiddenTaylorConditionalSineFeatureL2 n r M e k)
          (weightedTrigonometricFiveTestL2 v hv j) := by
  unfold frozenResidualFiveAnalysisMatrix
  rw [RealTrigPolynomial.sourceInitialAmplitudeOutputFiniteTestPostcompose_apply,
    frozenResidualAmplitudeMap_basisFun]
  rw [inner_smul_right]
  change (Real.sqrt (n : ℝ))⁻¹ *
      inner ℝ (trigonometricFiveTestL2 j)
        (frozenHiddenTaylorConditionalSineSectionL2 n r M e v hv k) = _
  rw [inner_trigonometricFiveTestL2_frozenSineSection_eq_weighted]

/-- Entrywise, the literal frozen residual five-row Gram is exactly the
unweighted frozen sine covariance tested against the five section-weighted
trigonometric functions. -/
theorem frozenResidualFiveRowGram_apply_eq_weightedSineCovariance
    {n r M : ℕ} (hn : n ≠ 0) (e : NonAmplitudeEnvironment n r)
    (v : ℝ → ℝ) (hv : Continuous v) (i j : Fin 5) :
    frozenResidualFiveRowGram (M := M) e v hv i j =
      inner ℝ
        (frozenHiddenTaylorConditionalSineCovariance n r M e
          (weightedTrigonometricFiveTestL2 v hv i))
        (weightedTrigonometricFiveTestL2 v hv j) := by
  rw [inner_frozenHiddenTaylorConditionalSineCovariance_apply_bilinear]
  unfold frozenResidualFiveRowGram
  simp only [Matrix.mul_apply, Matrix.transpose_apply]
  simp_rw [frozenResidualFiveAnalysisMatrix_apply_eq_weightedSineCoordinate (M := M)]
  have hnpos : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
  have hsqrt : (Real.sqrt (n : ℝ))⁻¹ * (Real.sqrt (n : ℝ))⁻¹ = (n : ℝ)⁻¹ := by
    rw [← mul_inv, Real.mul_self_sqrt hnpos.le]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  calc
    (Real.sqrt (n : ℝ))⁻¹ *
          inner ℝ (frozenHiddenTaylorConditionalSineFeatureL2 n r M e k)
            (weightedTrigonometricFiveTestL2 v hv i) *
        ((Real.sqrt (n : ℝ))⁻¹ *
          inner ℝ (frozenHiddenTaylorConditionalSineFeatureL2 n r M e k)
            (weightedTrigonometricFiveTestL2 v hv j)) =
        ((Real.sqrt (n : ℝ))⁻¹ * (Real.sqrt (n : ℝ))⁻¹) *
          (inner ℝ (frozenHiddenTaylorConditionalSineFeatureL2 n r M e k)
              (weightedTrigonometricFiveTestL2 v hv i) *
            inner ℝ (frozenHiddenTaylorConditionalSineFeatureL2 n r M e k)
              (weightedTrigonometricFiveTestL2 v hv j)) := by ring
    _ = (n : ℝ)⁻¹ *
          (inner ℝ (frozenHiddenTaylorConditionalSineFeatureL2 n r M e k)
              (weightedTrigonometricFiveTestL2 v hv i) *
            inner ℝ (frozenHiddenTaylorConditionalSineFeatureL2 n r M e k)
              (weightedTrigonometricFiveTestL2 v hv j)) := by rw [hsqrt]

end

end MMNNTrain
