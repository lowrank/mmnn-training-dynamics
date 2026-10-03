import MMNNTrain.Model.Initialization.InitializationCompactDensityL2Multiplication
import MMNNTrain.Initialization.Fields.FrozenTaylor.InitializationFrozenHiddenTaylorConditionalCosineKernelAdaptedGram

/-!
# Operator form of the cosine-kernel-adapted Gram

This rewrites the finite adapted row Gram as the literal three-operator
composition `K_c M_v K_s M_v K_c`.  It also records the deterministic
strong-image perturbation estimate used after Hilbert-valued concentration.
-/

namespace MMNNTrain

open MeasureTheory
open scoped ENNReal

noncomputable section

/-- The section-weighted empirical cosine-covariance image of one source test. -/
def frozenHiddenTaylorConditionalCosineKernelAdaptedWeightedImage
    {n r M : ℕ} (e : NonAmplitudeEnvironment n r)
    (v : C(Set.Icc (-1 : ℝ) 1, ℝ))
    (f : Lp ℝ 2 normalizedIntervalMeasure) :
    Lp ℝ 2 normalizedIntervalMeasure :=
  sourceL2Multiplication (uniformSineFeatureCompactDensityLInf v)
    (frozenHiddenTaylorConditionalCosineCovariance n r M e f)

/-- Moving the compact section from a frozen sine row to an arbitrary
empirical cosine-covariance image preserves the `L²` pairing. -/
theorem inner_cosineKernelImage_sineSection_eq_weightedImage
    {n r M : ℕ} (e : NonAmplitudeEnvironment n r)
    (v : C(Set.Icc (-1 : ℝ) 1, ℝ))
    (f : Lp ℝ 2 normalizedIntervalMeasure) (k : Fin n) :
    inner ℝ (frozenHiddenTaylorConditionalCosineCovariance n r M e f)
        (frozenHiddenTaylorConditionalSineSectionL2 n r M e
          (uniformSineFeatureCompactDensityExtension v)
          (continuous_uniformSineFeatureCompactDensityExtension v) k) =
      inner ℝ (frozenHiddenTaylorConditionalSineFeatureL2 n r M e k)
        (frozenHiddenTaylorConditionalCosineKernelAdaptedWeightedImage
          (M := M) e v f) := by
  rw [L2.inner_def, L2.inner_def]
  apply integral_congr_ae
  filter_upwards
    [frozenHiddenTaylorConditionalSineSectionL2_coeFn_ae n r M e
      (uniformSineFeatureCompactDensityExtension v)
      (continuous_uniformSineFeatureCompactDensityExtension v) k,
    frozenHiddenTaylorConditionalSineFeatureL2_coeFn_ae n r M e k,
    uniformSineFeatureCompactDensityLInf_coeFn_ae v,
    Lp.coeFn_lpSMul (r := (2 : ℝ≥0∞)) (uniformSineFeatureCompactDensityLInf v)
      (frozenHiddenTaylorConditionalCosineCovariance n r M e f)] with
      x hsection hfeature hv hmul
  rw [hsection, hfeature]
  change _ = inner ℝ _
    ((uniformSineFeatureCompactDensityLInf v •
      frozenHiddenTaylorConditionalCosineCovariance n r M e f :
        Lp ℝ 2 normalizedIntervalMeasure) x)
  rw [hmul, Pi.smul_apply', smul_eq_mul, hv, Real.inner_apply, Real.inner_apply]
  unfold frozenHiddenTaylorConditionalSineSection
  ring

/-- Exact finite operator form of the adapted Gram. -/
theorem frozenHiddenTaylorConditionalCosineKernelAdaptedAnalysisGram_apply_operator
    {n r M : ℕ} (e : NonAmplitudeEnvironment n r)
    (v : C(Set.Icc (-1 : ℝ) 1, ℝ))
    (phi : Fin 5 → Lp ℝ 2 normalizedIntervalMeasure) (i j : Fin 5) :
    frozenHiddenTaylorConditionalCosineKernelAdaptedAnalysisGram
        (n := n) (r := r) (M := M) e
        (uniformSineFeatureCompactDensityExtension v)
        (continuous_uniformSineFeatureCompactDensityExtension v) phi i j =
      (1 / 3 : ℝ) * inner ℝ
        (frozenHiddenTaylorConditionalSineCovariance n r M e
          (frozenHiddenTaylorConditionalCosineKernelAdaptedWeightedImage
            (M := M) e v (phi i)))
        (frozenHiddenTaylorConditionalCosineKernelAdaptedWeightedImage
          (M := M) e v (phi j)) := by
  rw [frozenHiddenTaylorConditionalCosineKernelAdaptedAnalysisGram_apply,
    inner_frozenHiddenTaylorConditionalSineCovariance_apply_bilinear]
  simp_rw [inner_cosineKernelImage_sineSection_eq_weightedImage e v]
  ring

/-- A contraction changes its bilinear form by at most twice a simultaneous
unit-ball perturbation. -/
theorem abs_inner_contraction_sub_le_two_mul
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (K : E →L[ℝ] E) (hK : ‖K‖ ≤ 1)
    (a a' b b' : E) {delta : ℝ} (hdelta : 0 ≤ delta)
    (ha : ‖a‖ ≤ 1) (hb' : ‖b'‖ ≤ 1)
    (haa' : ‖a - a'‖ ≤ delta) (hbb' : ‖b - b'‖ ≤ delta) :
    |inner ℝ (K a) b - inner ℝ (K a') b'| ≤ 2 * delta := by
  have hfirst : |inner ℝ (K a) (b - b')| ≤ delta := by
    calc
      |inner ℝ (K a) (b - b')| ≤ ‖K a‖ * ‖b - b'‖ := abs_real_inner_le_norm _ _
      _ ≤ (‖K‖ * ‖a‖) * ‖b - b'‖ := by
        gcongr
        exact K.le_opNorm a
      _ ≤ (1 * 1) * delta := by gcongr
      _ = delta := by ring
  have hsecond : |inner ℝ (K (a - a')) b'| ≤ delta := by
    calc
      |inner ℝ (K (a - a')) b'| ≤ ‖K (a - a')‖ * ‖b'‖ :=
        abs_real_inner_le_norm _ _
      _ ≤ (‖K‖ * ‖a - a'‖) * ‖b'‖ := by
        gcongr
        exact K.le_opNorm (a - a')
      _ ≤ (1 * delta) * 1 := by gcongr
      _ = delta := by ring
  calc
    |inner ℝ (K a) b - inner ℝ (K a') b'| =
        |inner ℝ (K a) (b - b') + inner ℝ (K (a - a')) b'| := by
      rw [map_sub, inner_sub_left, inner_sub_right]
      ring
    _ ≤ |inner ℝ (K a) (b - b')| + |inner ℝ (K (a - a')) b'| := abs_add_le _ _
    _ ≤ delta + delta := add_le_add hfirst hsecond
    _ = 2 * delta := by ring

/-- The initialized-amplitude factor scales the preceding perturbation to
`2 * delta / 3`. -/
theorem abs_third_inner_contraction_sub_le_two_mul_div_three
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (K : E →L[ℝ] E) (hK : ‖K‖ ≤ 1)
    (a a' b b' : E) {delta : ℝ} (hdelta : 0 ≤ delta)
    (ha : ‖a‖ ≤ 1) (hb' : ‖b'‖ ≤ 1)
    (haa' : ‖a - a'‖ ≤ delta) (hbb' : ‖b - b'‖ ≤ delta) :
    |(1 / 3 : ℝ) * inner ℝ (K a) b - (1 / 3 : ℝ) * inner ℝ (K a') b'| ≤
      2 * delta / 3 := by
  rw [← mul_sub, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 3)]
  have h := abs_inner_contraction_sub_le_two_mul K hK a a' b b' hdelta ha hb' haa' hbb'
  nlinarith

/-- Combining strong perturbations of the two outer vectors with an
entrywise perturbation of the middle operator changes the initialized
triple-product entry by at most `(2 * delta + eta) / 3`.  No operator-norm
comparison with `K'` is needed: only its bilinear entry on the deterministic
reference vectors appears. -/
theorem abs_third_inner_two_contractions_sub_le
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (K K' : E →L[ℝ] E) (hK : ‖K‖ ≤ 1)
    (a a' b b' : E) {delta eta : ℝ} (hdelta : 0 ≤ delta)
    (ha : ‖a‖ ≤ 1) (hb' : ‖b'‖ ≤ 1)
    (haa' : ‖a - a'‖ ≤ delta) (hbb' : ‖b - b'‖ ≤ delta)
    (hmiddle : |inner ℝ (K a') b' - inner ℝ (K' a') b'| ≤ eta) :
    |(1 / 3 : ℝ) * inner ℝ (K a) b - (1 / 3 : ℝ) * inner ℝ (K' a') b'| ≤
      (2 * delta + eta) / 3 := by
  have houter := abs_third_inner_contraction_sub_le_two_mul_div_three
    K hK a a' b b' hdelta ha hb' haa' hbb'
  have hmiddle' :
      |(1 / 3 : ℝ) * inner ℝ (K a') b' -
        (1 / 3 : ℝ) * inner ℝ (K' a') b'| ≤ eta / 3 := by
    rw [← mul_sub, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 3)]
    nlinarith
  calc
    |(1 / 3 : ℝ) * inner ℝ (K a) b - (1 / 3 : ℝ) * inner ℝ (K' a') b'| ≤
        |(1 / 3 : ℝ) * inner ℝ (K a) b - (1 / 3 : ℝ) * inner ℝ (K a') b'| +
        |(1 / 3 : ℝ) * inner ℝ (K a') b' -
          (1 / 3 : ℝ) * inner ℝ (K' a') b'| := abs_sub_le _ _ _
    _ ≤ 2 * delta / 3 + eta / 3 := add_le_add houter hmiddle'
    _ = (2 * delta + eta) / 3 := by ring

/-- Family form of `abs_third_inner_two_contractions_sub_le`, ready for the
five-by-five adapted Gram matrix. -/
theorem abs_third_inner_two_contractions_family_sub_le
    {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (K K' : E →L[ℝ] E) (hK : ‖K‖ ≤ 1)
    (a a' : ι → E) {delta eta : ℝ} (hdelta : 0 ≤ delta)
    (ha : ∀ i, ‖a i‖ ≤ 1) (ha' : ∀ i, ‖a' i‖ ≤ 1)
    (haa' : ∀ i, ‖a i - a' i‖ ≤ delta)
    (hmiddle : ∀ i j,
      |inner ℝ (K (a' i)) (a' j) - inner ℝ (K' (a' i)) (a' j)| ≤ eta)
    (i j : ι) :
    |(1 / 3 : ℝ) * inner ℝ (K (a i)) (a j) -
        (1 / 3 : ℝ) * inner ℝ (K' (a' i)) (a' j)| ≤
      (2 * delta + eta) / 3 :=
  abs_third_inner_two_contractions_sub_le K K' hK
    (a i) (a' i) (a j) (a' j) hdelta (ha i) (ha' j)
    (haa' i) (haa' j) (hmiddle i j)

end

end MMNNTrain
