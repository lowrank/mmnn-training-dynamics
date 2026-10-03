import MMNNTrain.Initialization.Fields.Uniform.InitializationUniformSineFeatureLimitFiveMatrixUniformMargin
import MMNNTrain.Initialization.Fields.Uniform.InitializationUniformSineFeatureTrigonometricFiveDensity
import MMNNTrain.Model.Analysis.ParametricNormalizedIntervalIntegral

/-!
# The limiting triple-kernel five-test matrix

This file applies the limiting Gaussian-chord reference kernel to the five fixed
trigonometric tests before inserting the compactified section.  Strict positivity
of the kernel quadratic form makes this action injective, so the five transformed
tests remain linearly independent.  No infinite-dimensional norm coercivity is used.
-/

namespace MMNNTrain

open MeasureTheory Set

noncomputable section

private theorem continuous_diagonalGaussianChordReferenceLimitKernel_pair :
    Continuous (fun p : ℝ × ℝ ↦
      diagonalGaussianChordReferenceLimitKernel p.1 p.2) := by
  rw [show (fun p : ℝ × ℝ ↦ diagonalGaussianChordReferenceLimitKernel p.1 p.2) =
      fun p ↦ uniformSineFeatureGaussianWeight p.1 *
        uniformSineFeatureGaussianWeight p.2 *
        Real.exp (uniformSineFeatureInner p.1 p.2 / 9) / 2 by
    funext p
    exact diagonalGaussianChordReferenceLimitKernel_eq_radial_inner p.1 p.2]
  exact (((continuous_uniformSineFeatureGaussianWeight.comp continuous_fst).mul
    (continuous_uniformSineFeatureGaussianWeight.comp continuous_snd)).mul
      (Real.continuous_exp.comp (continuous_uniformSineFeatureInner.div_const 9))).div_const 2

private theorem integrable_diagonalGaussianChordReferenceLimitKernel_mul_extension
    (x : ℝ) (h : C(Set.Icc (-1 : ℝ) 1, ℝ)) :
    Integrable (fun y ↦ diagonalGaussianChordReferenceLimitKernel x y *
      uniformSineFeatureCompactDensityExtension h y) normalizedIntervalMeasure := by
  rw [normalizedIntervalMeasure]
  exact ((continuous_diagonalGaussianChordReferenceLimitKernel_pair.comp
      (continuous_const.prodMk continuous_id)).mul
        (continuous_uniformSineFeatureCompactDensityExtension h)).integrableOn_Icc.smul_measure
          (by norm_num)

/-- Integral action of the limiting reference kernel on compact continuous source data. -/
def diagonalGaussianChordReferenceLimitKernelAction
    (h : C(Set.Icc (-1 : ℝ) 1, ℝ)) : C(Set.Icc (-1 : ℝ) 1, ℝ) :=
  ⟨fun x ↦ ∫ y, diagonalGaussianChordReferenceLimitKernel x y *
      uniformSineFeatureCompactDensityExtension h y ∂normalizedIntervalMeasure,
    continuous_parametric_normalizedInterval_integral_of_continuous _
      ((continuous_diagonalGaussianChordReferenceLimitKernel_pair.comp
        (continuous_subtype_val.comp continuous_fst |>.prodMk continuous_snd)).mul
          ((continuous_uniformSineFeatureCompactDensityExtension h).comp continuous_snd))⟩

/-- The limiting kernel action is linear on compact source data. -/
def diagonalGaussianChordReferenceLimitKernelActionLinearMap :
    C(Set.Icc (-1 : ℝ) 1, ℝ) →ₗ[ℝ] C(Set.Icc (-1 : ℝ) 1, ℝ) where
  toFun := diagonalGaussianChordReferenceLimitKernelAction
  map_add' h g := by
    ext x
    change (∫ y, diagonalGaussianChordReferenceLimitKernel (x : ℝ) y *
      ((h + g) (Set.projIcc (-1 : ℝ) 1 (by norm_num) y))
      ∂normalizedIntervalMeasure) = _
    rw [show (fun y ↦ diagonalGaussianChordReferenceLimitKernel (x : ℝ) y *
        ((h + g) (Set.projIcc (-1 : ℝ) 1 (by norm_num) y))) =
      fun y ↦ diagonalGaussianChordReferenceLimitKernel (x : ℝ) y *
          h (Set.projIcc (-1 : ℝ) 1 (by norm_num) y) +
        diagonalGaussianChordReferenceLimitKernel (x : ℝ) y *
          g (Set.projIcc (-1 : ℝ) 1 (by norm_num) y) by
      funext y
      simp only [ContinuousMap.add_apply]
      ring]
    exact integral_add
      (integrable_diagonalGaussianChordReferenceLimitKernel_mul_extension x h)
      (integrable_diagonalGaussianChordReferenceLimitKernel_mul_extension x g)
  map_smul' c h := by
    ext x
    change (∫ y, diagonalGaussianChordReferenceLimitKernel (x : ℝ) y *
      ((c • h) (Set.projIcc (-1 : ℝ) 1 (by norm_num) y))
      ∂normalizedIntervalMeasure) = _
    rw [show (fun y ↦ diagonalGaussianChordReferenceLimitKernel (x : ℝ) y *
        ((c • h) (Set.projIcc (-1 : ℝ) 1 (by norm_num) y))) =
      fun y ↦ c * (diagonalGaussianChordReferenceLimitKernel (x : ℝ) y *
        h (Set.projIcc (-1 : ℝ) 1 (by norm_num) y)) by
      funext y
      simp only [ContinuousMap.smul_apply, smul_eq_mul]
      ring, integral_const_mul]
    rfl

private theorem integrable_limitKernel_compactQuadratic
    (h : C(Set.Icc (-1 : ℝ) 1, ℝ)) :
    Integrable (fun p : ℝ × ℝ ↦
      diagonalGaussianChordReferenceLimitKernel p.1 p.2 *
        uniformSineFeatureCompactDensityExtension h p.1 *
          uniformSineFeatureCompactDensityExtension h p.2)
      (normalizedIntervalMeasure.prod normalizedIntervalMeasure) := by
  let _ : IsFiniteMeasure normalizedIntervalMeasure := ⟨by
    rw [normalizedIntervalMeasure_univ]
    norm_num⟩
  have hc : Continuous (fun p : ℝ × ℝ ↦
      diagonalGaussianChordReferenceLimitKernel p.1 p.2 *
        uniformSineFeatureCompactDensityExtension h p.1 *
          uniformSineFeatureCompactDensityExtension h p.2) :=
    (continuous_diagonalGaussianChordReferenceLimitKernel_pair.mul
      ((continuous_uniformSineFeatureCompactDensityExtension h).comp continuous_fst)).mul
        ((continuous_uniformSineFeatureCompactDensityExtension h).comp continuous_snd)
  refine Integrable.of_bound hc.aestronglyMeasurable (2 * ‖h‖ ^ 2) ?_
  filter_upwards with p
  rw [Real.norm_eq_abs, abs_mul, abs_mul]
  have hk : |diagonalGaussianChordReferenceLimitKernel p.1 p.2| ≤ 1 / 2 := by
    unfold diagonalGaussianChordReferenceLimitKernel
    rw [abs_of_nonneg (div_nonneg (Real.exp_pos _).le (by norm_num))]
    apply (div_le_div_iff_of_pos_right (by norm_num : (0 : ℝ) < 2)).mpr
    exact Real.exp_le_one_iff.mpr (by
      have := uniformSineChordSqMean_nonneg p.1 p.2
      linarith)
  calc
    |diagonalGaussianChordReferenceLimitKernel p.1 p.2| *
          |uniformSineFeatureCompactDensityExtension h p.1| *
          |uniformSineFeatureCompactDensityExtension h p.2| ≤
        (1 / 2 : ℝ) * ‖h‖ * ‖h‖ := by
      gcongr
      · exact abs_uniformSineFeatureCompactDensityExtension_le_norm h p.1
      · exact abs_uniformSineFeatureCompactDensityExtension_le_norm h p.2
    _ ≤ 2 * ‖h‖ ^ 2 := by nlinarith [norm_nonneg h]

/-- Strict positivity of the limiting quadratic form makes its integral action injective. -/
theorem diagonalGaussianChordReferenceLimitKernelActionLinearMap_injective :
    Function.Injective diagonalGaussianChordReferenceLimitKernelActionLinearMap := by
  intro h g heq
  have hzero : diagonalGaussianChordReferenceLimitKernelActionLinearMap (h - g) = 0 := by
    rw [map_sub, heq, sub_self]
  have hsub : h - g = 0 := by
    by_contra hne
    have hpos := integral_diagonalGaussianChordReferenceLimitKernel_mul_compactDensity_pos
      (h - g) hne
    have hint := integrable_limitKernel_compactQuadratic (h - g)
    have heqzero : (∫ p : ℝ × ℝ,
        diagonalGaussianChordReferenceLimitKernel p.1 p.2 *
          uniformSineFeatureCompactDensityExtension (h - g) p.1 *
            uniformSineFeatureCompactDensityExtension (h - g) p.2
        ∂(normalizedIntervalMeasure.prod normalizedIntervalMeasure)) = 0 := by
      rw [MeasureTheory.integral_prod _ hint]
      apply integral_eq_zero_of_ae
      have hsource : ∀ᵐ x ∂normalizedIntervalMeasure, x ∈ Set.Icc (-1 : ℝ) 1 := by
        rw [normalizedIntervalMeasure]
        exact Measure.ae_smul_measure (ae_restrict_mem measurableSet_Icc) (1 / 2 : ENNReal)
      filter_upwards [hsource] with x hx
      have hxzero := DFunLike.congr_fun hzero ⟨x, hx⟩
      change (∫ y, diagonalGaussianChordReferenceLimitKernel x y *
        uniformSineFeatureCompactDensityExtension (h - g) y
        ∂normalizedIntervalMeasure) = 0 at hxzero
      calc
        (∫ y, diagonalGaussianChordReferenceLimitKernel x y *
            uniformSineFeatureCompactDensityExtension (h - g) x *
              uniformSineFeatureCompactDensityExtension (h - g) y
            ∂normalizedIntervalMeasure) =
            uniformSineFeatureCompactDensityExtension (h - g) x *
              ∫ y, diagonalGaussianChordReferenceLimitKernel x y *
                uniformSineFeatureCompactDensityExtension (h - g) y
                ∂normalizedIntervalMeasure := by
          rw [← integral_const_mul]
          apply integral_congr_ae
          filter_upwards with y
          ring
        _ = 0 := by rw [hxzero, mul_zero]
    rw [heqzero] at hpos
    exact lt_irrefl 0 hpos
  exact sub_eq_zero.mp hsub

/-- A nonzero compact source cannot have limiting-kernel image zero almost everywhere. -/
theorem not_ae_zero_diagonalGaussianChordReferenceLimitKernelAction_of_ne_zero
    (h : C(Set.Icc (-1 : ℝ) 1, ℝ)) (hne : h ≠ 0) :
    ¬(∀ᵐ x ∂normalizedIntervalMeasure,
      uniformSineFeatureCompactDensityExtension
        (diagonalGaussianChordReferenceLimitKernelAction h) x = 0) := by
  intro hae
  have hpos := integral_diagonalGaussianChordReferenceLimitKernel_mul_compactDensity_pos h hne
  have hint := integrable_limitKernel_compactQuadratic h
  have heqzero : (∫ p : ℝ × ℝ,
      diagonalGaussianChordReferenceLimitKernel p.1 p.2 *
        uniformSineFeatureCompactDensityExtension h p.1 *
          uniformSineFeatureCompactDensityExtension h p.2
      ∂(normalizedIntervalMeasure.prod normalizedIntervalMeasure)) = 0 := by
    rw [MeasureTheory.integral_prod _ hint]
    apply integral_eq_zero_of_ae
    have hsource : ∀ᵐ x ∂normalizedIntervalMeasure, x ∈ Set.Icc (-1 : ℝ) 1 := by
      rw [normalizedIntervalMeasure]
      exact Measure.ae_smul_measure (ae_restrict_mem measurableSet_Icc) (1 / 2 : ENNReal)
    filter_upwards [hsource, hae] with x hx hxzero
    rw [uniformSineFeatureCompactDensityExtension_of_mem _ x hx] at hxzero
    change (∫ y, diagonalGaussianChordReferenceLimitKernel x y *
      uniformSineFeatureCompactDensityExtension h y ∂normalizedIntervalMeasure) = 0 at hxzero
    calc
      (∫ y, diagonalGaussianChordReferenceLimitKernel x y *
          uniformSineFeatureCompactDensityExtension h x *
            uniformSineFeatureCompactDensityExtension h y
          ∂normalizedIntervalMeasure) =
          uniformSineFeatureCompactDensityExtension h x *
            ∫ y, diagonalGaussianChordReferenceLimitKernel x y *
              uniformSineFeatureCompactDensityExtension h y
              ∂normalizedIntervalMeasure := by
        rw [← integral_const_mul]
        apply integral_congr_ae
        filter_upwards with y
        ring
      _ = 0 := by rw [hxzero, mul_zero]
  rw [heqzero] at hpos
  exact lt_irrefl 0 hpos

/-- The fixed trigonometric tests as compact continuous source functions. -/
def trigonometricFiveCompactTest (i : Fin 5) : C(Set.Icc (-1 : ℝ) 1, ℝ) :=
  ⟨fun x ↦ trigonometricFiveTest i x,
    (continuous_trigonometricFiveTest i).comp continuous_subtype_val⟩

private theorem linearIndependent_trigonometricFiveCompactTest :
    LinearIndependent ℝ trigonometricFiveCompactTest := by
  rw [Fintype.linearIndependent_iff]
  intro a hsum i
  have hdensity : uniformSineFeatureCompactTrigonometricFiveDensity a = 0 := by
    ext x
    have hx := DFunLike.congr_fun hsum x
    change (∑ i, a i * trigonometricFiveTest i x) = 0 at hx
    change uniformSineFeatureGaussianWeight x *
      (∑ i, a i * trigonometricFiveTest i x) = 0
    rw [hx, mul_zero]
  by_contra hai
  have ha : a ≠ 0 := by
    intro ha0
    exact hai (congrFun ha0 i)
  exact uniformSineFeatureCompactTrigonometricFiveDensity_ne_zero a ha hdensity

/-- Applying the strictly positive limiting kernel preserves independence of the five tests. -/
theorem linearIndependent_diagonalGaussianChordReferenceLimitKernelAction_fiveTests :
    LinearIndependent ℝ (fun i : Fin 5 ↦
      diagonalGaussianChordReferenceLimitKernelActionLinearMap
        (trigonometricFiveCompactTest i)) :=
  linearIndependent_trigonometricFiveCompactTest.map'
    diagonalGaussianChordReferenceLimitKernelActionLinearMap
    (LinearMap.ker_eq_bot.mpr
      diagonalGaussianChordReferenceLimitKernelActionLinearMap_injective)

/-- The section-weighted linear combination of kernel-applied tests. -/
def tripleKernelWeightedFiveCompactDensity
    (v : C(Set.Icc (-1 : ℝ) 1, ℝ)) (a : Fin 5 → ℝ) :
    C(Set.Icc (-1 : ℝ) 1, ℝ) :=
  v * diagonalGaussianChordReferenceLimitKernelActionLinearMap
    (∑ i, a i • trigonometricFiveCompactTest i)

/-- An a.e.-nonvanishing section cannot annihilate a nonzero combination of the five
kernel-applied tests. -/
theorem tripleKernelWeightedFiveCompactDensity_ne_zero_of_ae_ne_zero
    (v : C(Set.Icc (-1 : ℝ) 1, ℝ))
    (hv : ∀ᵐ x ∂normalizedIntervalMeasure,
      uniformSineFeatureCompactDensityExtension v x ≠ 0)
    (a : Fin 5 → ℝ) (ha : a ≠ 0) :
    tripleKernelWeightedFiveCompactDensity v a ≠ 0 := by
  let f : C(Set.Icc (-1 : ℝ) 1, ℝ) := ∑ i, a i • trigonometricFiveCompactTest i
  have hfne : f ≠ 0 := by
    intro hfzero
    apply ha
    funext i
    exact Fintype.linearIndependent_iff.mp linearIndependent_trigonometricFiveCompactTest
      a hfzero i
  intro hdensity
  apply not_ae_zero_diagonalGaussianChordReferenceLimitKernelAction_of_ne_zero f hfne
  have hsource : ∀ᵐ x ∂normalizedIntervalMeasure, x ∈ Set.Icc (-1 : ℝ) 1 := by
    rw [normalizedIntervalMeasure]
    exact Measure.ae_smul_measure (ae_restrict_mem measurableSet_Icc) (1 / 2 : ENNReal)
  filter_upwards [hv, hsource] with x hvx hx
  have hz := DFunLike.congr_fun hdensity ⟨x, hx⟩
  change v ⟨x, hx⟩ * diagonalGaussianChordReferenceLimitKernelAction f ⟨x, hx⟩ = 0 at hz
  have hvx' : v ⟨x, hx⟩ ≠ 0 := by
    rw [← uniformSineFeatureCompactDensityExtension_of_mem v x hx]
    exact hvx
  have haction : diagonalGaussianChordReferenceLimitKernelAction f ⟨x, hx⟩ = 0 :=
    (mul_eq_zero.mp hz).resolve_left hvx'
  rw [uniformSineFeatureCompactDensityExtension_of_mem _ x hx]
  exact haction

/-- One section-weighted kernel-applied test. -/
def tripleKernelWeightedFiveTest
    (v : C(Set.Icc (-1 : ℝ) 1, ℝ)) (i : Fin 5) : C(Set.Icc (-1 : ℝ) 1, ℝ) :=
  v * diagonalGaussianChordReferenceLimitKernelActionLinearMap
    (trigonometricFiveCompactTest i)

/-- The five matrix of the limiting triple product `K M_v K M_v K`. -/
def diagonalGaussianChordReferenceTripleKernelFiveTestMatrixLimit
    (v : C(Set.Icc (-1 : ℝ) 1, ℝ)) : Matrix (Fin 5) (Fin 5) ℝ :=
  fun i j ↦ ∫ p : ℝ × ℝ,
    diagonalGaussianChordReferenceLimitKernel p.1 p.2 *
      uniformSineFeatureCompactDensityExtension (tripleKernelWeightedFiveTest v i) p.1 *
        uniformSineFeatureCompactDensityExtension (tripleKernelWeightedFiveTest v j) p.2
    ∂(normalizedIntervalMeasure.prod normalizedIntervalMeasure)

private theorem integrable_limitKernel_compactBilinear
    (h g : C(Set.Icc (-1 : ℝ) 1, ℝ)) :
    Integrable (fun p : ℝ × ℝ ↦
      diagonalGaussianChordReferenceLimitKernel p.1 p.2 *
        uniformSineFeatureCompactDensityExtension h p.1 *
          uniformSineFeatureCompactDensityExtension g p.2)
      (normalizedIntervalMeasure.prod normalizedIntervalMeasure) := by
  let _ : IsFiniteMeasure normalizedIntervalMeasure := ⟨by
    rw [normalizedIntervalMeasure_univ]
    norm_num⟩
  have hc : Continuous (fun p : ℝ × ℝ ↦
      diagonalGaussianChordReferenceLimitKernel p.1 p.2 *
        uniformSineFeatureCompactDensityExtension h p.1 *
          uniformSineFeatureCompactDensityExtension g p.2) :=
    (continuous_diagonalGaussianChordReferenceLimitKernel_pair.mul
      ((continuous_uniformSineFeatureCompactDensityExtension h).comp continuous_fst)).mul
        ((continuous_uniformSineFeatureCompactDensityExtension g).comp continuous_snd)
  refine Integrable.of_bound hc.aestronglyMeasurable
    (2 * (‖h‖ + ‖g‖) ^ 2) ?_
  filter_upwards with p
  rw [Real.norm_eq_abs, abs_mul, abs_mul]
  have hk : |diagonalGaussianChordReferenceLimitKernel p.1 p.2| ≤ 1 / 2 := by
    unfold diagonalGaussianChordReferenceLimitKernel
    rw [abs_of_nonneg (div_nonneg (Real.exp_pos _).le (by norm_num))]
    apply (div_le_div_iff_of_pos_right (by norm_num : (0 : ℝ) < 2)).mpr
    exact Real.exp_le_one_iff.mpr (by
      have := uniformSineChordSqMean_nonneg p.1 p.2
      linarith)
  calc
    |diagonalGaussianChordReferenceLimitKernel p.1 p.2| *
          |uniformSineFeatureCompactDensityExtension h p.1| *
          |uniformSineFeatureCompactDensityExtension g p.2| ≤
        (1 / 2 : ℝ) * ‖h‖ * ‖g‖ := by
      gcongr
      · exact abs_uniformSineFeatureCompactDensityExtension_le_norm h p.1
      · exact abs_uniformSineFeatureCompactDensityExtension_le_norm g p.2
    _ ≤ 2 * (‖h‖ + ‖g‖) ^ 2 := by
      nlinarith [norm_nonneg h, norm_nonneg g, sq_nonneg (‖h‖ - ‖g‖)]

private theorem sum_tripleKernelWeightedFiveTest
    (v : C(Set.Icc (-1 : ℝ) 1, ℝ)) (a : Fin 5 → ℝ) :
    ∑ i, a i • tripleKernelWeightedFiveTest v i =
      tripleKernelWeightedFiveCompactDensity v a := by
  unfold tripleKernelWeightedFiveTest tripleKernelWeightedFiveCompactDensity
  rw [map_sum]
  simp only [map_smul]
  ext x
  change (∑ i, a i * (v x *
    diagonalGaussianChordReferenceLimitKernelActionLinearMap
      (trigonometricFiveCompactTest i) x)) =
    v x * (∑ i, a i *
      diagonalGaussianChordReferenceLimitKernelActionLinearMap
        (trigonometricFiveCompactTest i) x)
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  ring

/-- The triple-kernel matrix quadratic form is the strict kernel quadratic form of the
section-weighted transformed five-test density. -/
theorem dotProduct_mulVec_diagonalGaussianChordReferenceTripleKernelFiveTestMatrixLimit
    (v : C(Set.Icc (-1 : ℝ) 1, ℝ)) (a : Fin 5 → ℝ) :
    dotProduct a
        (Matrix.mulVec (diagonalGaussianChordReferenceTripleKernelFiveTestMatrixLimit v) a) =
      ∫ p : ℝ × ℝ,
        diagonalGaussianChordReferenceLimitKernel p.1 p.2 *
          uniformSineFeatureCompactDensityExtension
            (tripleKernelWeightedFiveCompactDensity v a) p.1 *
          uniformSineFeatureCompactDensityExtension
            (tripleKernelWeightedFiveCompactDensity v a) p.2
        ∂(normalizedIntervalMeasure.prod normalizedIntervalMeasure) := by
  let d := fun i ↦ tripleKernelWeightedFiveTest v i
  have hint (i j : Fin 5) := integrable_limitKernel_compactBilinear (d i) (d j)
  unfold diagonalGaussianChordReferenceTripleKernelFiveTestMatrixLimit
  change (∑ i, a i * ∑ j, (∫ p : ℝ × ℝ,
    diagonalGaussianChordReferenceLimitKernel p.1 p.2 *
      uniformSineFeatureCompactDensityExtension (d i) p.1 *
        uniformSineFeatureCompactDensityExtension (d j) p.2
      ∂(normalizedIntervalMeasure.prod normalizedIntervalMeasure)) * a j) = _
  calc
    _ = ∑ i, ∑ j, ∫ p : ℝ × ℝ,
        a i * (diagonalGaussianChordReferenceLimitKernel p.1 p.2 *
          uniformSineFeatureCompactDensityExtension (d i) p.1 *
            uniformSineFeatureCompactDensityExtension (d j) p.2) * a j
        ∂(normalizedIntervalMeasure.prod normalizedIntervalMeasure) := by
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      simp only [← integral_mul_const, ← integral_const_mul, mul_assoc]
    _ = ∫ p : ℝ × ℝ, ∑ i, ∑ j,
        a i * (diagonalGaussianChordReferenceLimitKernel p.1 p.2 *
          uniformSineFeatureCompactDensityExtension (d i) p.1 *
            uniformSineFeatureCompactDensityExtension (d j) p.2) * a j
        ∂(normalizedIntervalMeasure.prod normalizedIntervalMeasure) := by
      symm
      rw [integral_finsetSum Finset.univ]
      · apply Finset.sum_congr rfl
        intro i _
        exact integral_finsetSum Finset.univ fun j _ ↦
          ((hint i j).const_mul (a i)).mul_const (a j)
      · intro i _
        exact integrable_finsetSum Finset.univ fun j _ ↦
          ((hint i j).const_mul (a i)).mul_const (a j)
    _ = _ := by
      apply integral_congr_ae
      have hsource : ∀ᵐ x ∂normalizedIntervalMeasure, x ∈ Set.Icc (-1 : ℝ) 1 := by
        rw [normalizedIntervalMeasure]
        exact Measure.ae_smul_measure (ae_restrict_mem measurableSet_Icc) (1 / 2 : ENNReal)
      have hprod : ∀ᵐ p ∂normalizedIntervalMeasure.prod normalizedIntervalMeasure,
          p.1 ∈ Set.Icc (-1 : ℝ) 1 ∧ p.2 ∈ Set.Icc (-1 : ℝ) 1 := by
        apply (Measure.ae_prod_iff_ae_ae
          ((measurableSet_Icc.preimage measurable_fst).inter
            (measurableSet_Icc.preimage measurable_snd))).2
        filter_upwards [hsource] with x hx
        filter_upwards [hsource] with y hy
        exact ⟨hx, hy⟩
      filter_upwards [hprod] with p hp
      rw [← sum_tripleKernelWeightedFiveTest v a]
      simp only [uniformSineFeatureCompactDensityExtension_of_mem _ p.1 hp.1,
        uniformSineFeatureCompactDensityExtension_of_mem _ p.2 hp.2]
      rw [show (∑ i, a i • tripleKernelWeightedFiveTest v i) ⟨p.1, hp.1⟩ =
          ∑ i, a i * (d i) ⟨p.1, hp.1⟩ by
            have he := congrFun (ContinuousMap.coe_sum Finset.univ
              (fun i ↦ a i • tripleKernelWeightedFiveTest v i)) ⟨p.1, hp.1⟩
            rw [Finset.sum_apply] at he
            calc
              _ = ∑ i, (a i • tripleKernelWeightedFiveTest v i) ⟨p.1, hp.1⟩ := by
                simpa only [Finset.sum_filter, Finset.mem_univ, ↓reduceIte] using he
              _ = _ := by
                apply Finset.sum_congr rfl
                intro i _
                rfl,
        show (∑ i, a i • tripleKernelWeightedFiveTest v i) ⟨p.2, hp.2⟩ =
          ∑ i, a i * (d i) ⟨p.2, hp.2⟩ by
            have he := congrFun (ContinuousMap.coe_sum Finset.univ
              (fun i ↦ a i • tripleKernelWeightedFiveTest v i)) ⟨p.2, hp.2⟩
            rw [Finset.sum_apply] at he
            calc
              _ = ∑ i, (a i • tripleKernelWeightedFiveTest v i) ⟨p.2, hp.2⟩ := by
                simpa only [Finset.sum_filter, Finset.mem_univ, ↓reduceIte] using he
              _ = _ := by
                apply Finset.sum_congr rfl
                intro i _
                rfl]
      simp only [Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      ring

private theorem tripleKernelFiveTestMatrixLimit_isHermitian
    (v : C(Set.Icc (-1 : ℝ) 1, ℝ)) :
    (diagonalGaussianChordReferenceTripleKernelFiveTestMatrixLimit v).IsHermitian := by
  apply Matrix.IsHermitian.ext
  intro i j
  simp only [star_trivial]
  unfold diagonalGaussianChordReferenceTripleKernelFiveTestMatrixLimit
  rw [← integral_prod_swap (fun p : ℝ × ℝ ↦
    diagonalGaussianChordReferenceLimitKernel p.1 p.2 *
      uniformSineFeatureCompactDensityExtension (tripleKernelWeightedFiveTest v j) p.1 *
        uniformSineFeatureCompactDensityExtension (tripleKernelWeightedFiveTest v i) p.2)]
  apply integral_congr_ae
  filter_upwards with p
  change diagonalGaussianChordReferenceLimitKernel p.2 p.1 *
      uniformSineFeatureCompactDensityExtension (tripleKernelWeightedFiveTest v j) p.2 *
        uniformSineFeatureCompactDensityExtension (tripleKernelWeightedFiveTest v i) p.1 =
    diagonalGaussianChordReferenceLimitKernel p.1 p.2 *
      uniformSineFeatureCompactDensityExtension (tripleKernelWeightedFiveTest v i) p.1 *
        uniformSineFeatureCompactDensityExtension (tripleKernelWeightedFiveTest v j) p.2
  unfold diagonalGaussianChordReferenceLimitKernel
  rw [uniformSineChordSqMean_comm]
  ring

/-- Every a.e.-nonvanishing section gives a positive-definite triple-kernel five matrix. -/
theorem posDef_diagonalGaussianChordReferenceTripleKernelFiveTestMatrixLimit
    (v : C(Set.Icc (-1 : ℝ) 1, ℝ))
    (hv : ∀ᵐ x ∂normalizedIntervalMeasure,
      uniformSineFeatureCompactDensityExtension v x ≠ 0) :
    Matrix.PosDef (diagonalGaussianChordReferenceTripleKernelFiveTestMatrixLimit v) := by
  apply Matrix.PosDef.of_dotProduct_mulVec_pos (tripleKernelFiveTestMatrixLimit_isHermitian v)
  intro a ha
  simp only [star_trivial]
  rw [dotProduct_mulVec_diagonalGaussianChordReferenceTripleKernelFiveTestMatrixLimit]
  exact integral_diagonalGaussianChordReferenceLimitKernel_mul_compactDensity_pos _
    (tripleKernelWeightedFiveCompactDensity_ne_zero_of_ae_ne_zero v hv a ha)

/-- The limiting triple-kernel five determinant is strictly positive. -/
theorem det_diagonalGaussianChordReferenceTripleKernelFiveTestMatrixLimit_pos
    (v : C(Set.Icc (-1 : ℝ) 1, ℝ))
    (hv : ∀ᵐ x ∂normalizedIntervalMeasure,
      uniformSineFeatureCompactDensityExtension v x ≠ 0) :
    0 < (diagonalGaussianChordReferenceTripleKernelFiveTestMatrixLimit v).det :=
  (posDef_diagonalGaussianChordReferenceTripleKernelFiveTestMatrixLimit v hv).det_pos

/-- Every limiting compactified chord section has positive triple-kernel determinant. -/
theorem
    det_diagonalGaussianChordReferenceTripleKernelFiveTestMatrixLimit_compactified_pos
    {x y : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) (hy : y ∈ Set.Icc (-1 : ℝ) 1) :
    0 < (diagonalGaussianChordReferenceTripleKernelFiveTestMatrixLimit
      (uniformSineFeatureLimitCompactifiedChordCompactSection x y)).det :=
  det_diagonalGaussianChordReferenceTripleKernelFiveTestMatrixLimit_pos _
    (ae_ne_zero_uniformSineFeatureLimitCompactifiedChordCompactSection hx hy)

end

end MMNNTrain
