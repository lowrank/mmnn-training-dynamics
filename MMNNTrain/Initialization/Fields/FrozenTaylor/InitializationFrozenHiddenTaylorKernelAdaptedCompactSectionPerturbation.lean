import MMNNTrain.Initialization.Fields.FrozenTaylor.InitializationFrozenHiddenTaylorCosineKernelAdaptedOperatorForm

/-!
# Compact-section perturbations for the kernel-adapted Gram

The compact-section multiplier is Lipschitz with constant one.  Combining
this with the empirical cosine- and sine-covariance contractions gives a
short deterministic comparison of kernel-adapted weighted images and Gram
entries for two compact sections.
-/

namespace MMNNTrain

open MeasureTheory Set
open scoped ENNReal

noncomputable section

private theorem uniformSineFeatureCompactDensityLInf_sub
    (v w : C(Set.Icc (-1 : ℝ) 1, ℝ)) :
    uniformSineFeatureCompactDensityLInf v - uniformSineFeatureCompactDensityLInf w =
      uniformSineFeatureCompactDensityLInf (v - w) := by
  apply Lp.ext
  filter_upwards
    [Lp.coeFn_sub (uniformSineFeatureCompactDensityLInf v)
      (uniformSineFeatureCompactDensityLInf w),
    uniformSineFeatureCompactDensityLInf_coeFn_ae v,
    uniformSineFeatureCompactDensityLInf_coeFn_ae w,
    uniformSineFeatureCompactDensityLInf_coeFn_ae (v - w)] with x hsub hv hw hvw
  rw [hsub, Pi.sub_apply, hv, hw, hvw]
  unfold uniformSineFeatureCompactDensityExtension
  rw [Set.IccExtend_apply, Set.IccExtend_apply, Set.IccExtend_apply]
  rfl

/-- The source `L∞` representatives of two compact sections differ by at
most their uniform distance. -/
theorem norm_uniformSineFeatureCompactDensityLInf_sub_le
    (v w : C(Set.Icc (-1 : ℝ) 1, ℝ)) :
    ‖uniformSineFeatureCompactDensityLInf v -
        uniformSineFeatureCompactDensityLInf w‖ ≤ ‖v - w‖ := by
  rw [uniformSineFeatureCompactDensityLInf_sub]
  exact norm_uniformSineFeatureCompactDensityLInf_le (v - w)

private theorem sourceL2Multiplication_sub
    (v w : Lp ℝ ∞ normalizedIntervalMeasure) :
    sourceL2Multiplication v - sourceL2Multiplication w =
      sourceL2Multiplication (v - w) := by
  ext f
  simp only [sub_apply, sourceL2Multiplication_apply]
  filter_upwards
    [Lp.coeFn_sub (v • f) (w • f),
    Lp.coeFn_lpSMul (r := (2 : ℝ≥0∞)) v f,
    Lp.coeFn_lpSMul (r := (2 : ℝ≥0∞)) w f,
    Lp.coeFn_lpSMul (r := (2 : ℝ≥0∞)) (v - w) f,
    Lp.coeFn_sub v w] with x hleft hv hw hvw hsub
  rw [hleft, Pi.sub_apply, hv, hw, hvw]
  change v x * f x - w x * f x = (v - w) x * f x
  rw [hsub, Pi.sub_apply]
  ring

/-- Multiplication on source `L²` is Lipschitz in the compact section. -/
theorem norm_sourceL2Multiplication_compactDensity_sub_le
    (v w : C(Set.Icc (-1 : ℝ) 1, ℝ)) :
    ‖sourceL2Multiplication (uniformSineFeatureCompactDensityLInf v) -
        sourceL2Multiplication (uniformSineFeatureCompactDensityLInf w)‖ ≤ ‖v - w‖ := by
  rw [sourceL2Multiplication_sub]
  exact (sourceL2Multiplication_norm_le _).trans
    (norm_uniformSineFeatureCompactDensityLInf_sub_le v w)

/-- Each adapted weighted image is Lipschitz in its compact section, with
the norm of the source test as the only additional factor. -/
theorem norm_frozenHiddenTaylorConditionalCosineKernelAdaptedWeightedImage_sub_le
    {n r M : ℕ} (hn : n ≠ 0) (e : NonAmplitudeEnvironment n r)
    (v w : C(Set.Icc (-1 : ℝ) 1, ℝ))
    (f : Lp ℝ 2 normalizedIntervalMeasure) :
    ‖frozenHiddenTaylorConditionalCosineKernelAdaptedWeightedImage (M := M) e v f -
        frozenHiddenTaylorConditionalCosineKernelAdaptedWeightedImage (M := M) e w f‖ ≤
      ‖v - w‖ * ‖f‖ := by
  let Kf := frozenHiddenTaylorConditionalCosineCovariance n r M e f
  let D := sourceL2Multiplication (uniformSineFeatureCompactDensityLInf v) -
    sourceL2Multiplication (uniformSineFeatureCompactDensityLInf w)
  have hrewrite :
      frozenHiddenTaylorConditionalCosineKernelAdaptedWeightedImage (M := M) e v f -
          frozenHiddenTaylorConditionalCosineKernelAdaptedWeightedImage (M := M) e w f =
        D Kf := by
    unfold frozenHiddenTaylorConditionalCosineKernelAdaptedWeightedImage D Kf
    rw [sub_apply]
  rw [hrewrite]
  calc
    ‖D Kf‖ ≤ ‖D‖ * ‖Kf‖ := D.le_opNorm Kf
    _ ≤ ‖v - w‖ * (1 * ‖f‖) := by
      gcongr
      · exact norm_sourceL2Multiplication_compactDensity_sub_le v w
      · dsimp only [Kf]
        calc
          ‖frozenHiddenTaylorConditionalCosineCovariance n r M e f‖ ≤
              ‖frozenHiddenTaylorConditionalCosineCovariance n r M e‖ * ‖f‖ :=
            (frozenHiddenTaylorConditionalCosineCovariance n r M e).le_opNorm f
          _ ≤ 1 * ‖f‖ := by
            gcongr
            exact norm_frozenHiddenTaylorConditionalCosineCovariance_le_one hn r M e
    _ = ‖v - w‖ * ‖f‖ := by ring

/-- Unit source tests give the section distance itself as the adapted-image
perturbation bound. -/
theorem norm_frozenHiddenTaylorConditionalCosineKernelAdaptedWeightedImage_sub_le_of_norm_le_one
    {n r M : ℕ} (hn : n ≠ 0) (e : NonAmplitudeEnvironment n r)
    (v w : C(Set.Icc (-1 : ℝ) 1, ℝ))
    (f : Lp ℝ 2 normalizedIntervalMeasure) (hf : ‖f‖ ≤ 1) :
    ‖frozenHiddenTaylorConditionalCosineKernelAdaptedWeightedImage (M := M) e v f -
        frozenHiddenTaylorConditionalCosineKernelAdaptedWeightedImage (M := M) e w f‖ ≤
      ‖v - w‖ := by
  exact
    (norm_frozenHiddenTaylorConditionalCosineKernelAdaptedWeightedImage_sub_le
      hn e v w f).trans (by
        nlinarith [norm_nonneg (v - w)])

/-- Two unit compact sections change every adapted Gram entry by at most
`2 / 3` times their uniform distance. -/
theorem abs_frozenHiddenTaylorConditionalCosineKernelAdaptedAnalysisGram_sub_le_section
    {n r M : ℕ} (hn : n ≠ 0) (e : NonAmplitudeEnvironment n r)
    (v w : C(Set.Icc (-1 : ℝ) 1, ℝ)) (hv : ‖v‖ ≤ 1) (hw : ‖w‖ ≤ 1)
    (phi : Fin 5 → Lp ℝ 2 normalizedIntervalMeasure)
    (hphi : ∀ q, ‖phi q‖ ≤ 1) (i j : Fin 5) :
    |frozenHiddenTaylorConditionalCosineKernelAdaptedAnalysisGram
          (n := n) (r := r) (M := M) e
          (uniformSineFeatureCompactDensityExtension v)
          (continuous_uniformSineFeatureCompactDensityExtension v) phi i j -
        frozenHiddenTaylorConditionalCosineKernelAdaptedAnalysisGram
          (n := n) (r := r) (M := M) e
          (uniformSineFeatureCompactDensityExtension w)
          (continuous_uniformSineFeatureCompactDensityExtension w) phi i j| ≤
      2 * ‖v - w‖ / 3 := by
  let K := frozenHiddenTaylorConditionalSineCovariance n r M e
  let a (q : Fin 5) :=
    frozenHiddenTaylorConditionalCosineKernelAdaptedWeightedImage (M := M) e v (phi q)
  let b (q : Fin 5) :=
    frozenHiddenTaylorConditionalCosineKernelAdaptedWeightedImage (M := M) e w (phi q)
  have hmultiplier (u : C(Set.Icc (-1 : ℝ) 1, ℝ)) (hu : ‖u‖ ≤ 1) :
      ‖sourceL2Multiplication (uniformSineFeatureCompactDensityLInf u)‖ ≤ 1 :=
    (sourceL2Multiplication_norm_le _).trans
      ((norm_uniformSineFeatureCompactDensityLInf_le u).trans hu)
  have himage (u : C(Set.Icc (-1 : ℝ) 1, ℝ)) (hu : ‖u‖ ≤ 1) (q : Fin 5) :
      ‖frozenHiddenTaylorConditionalCosineKernelAdaptedWeightedImage
        (M := M) e u (phi q)‖ ≤ 1 := by
    unfold frozenHiddenTaylorConditionalCosineKernelAdaptedWeightedImage
    calc
      ‖sourceL2Multiplication (uniformSineFeatureCompactDensityLInf u)
          (frozenHiddenTaylorConditionalCosineCovariance n r M e (phi q))‖ ≤
          ‖sourceL2Multiplication (uniformSineFeatureCompactDensityLInf u)‖ *
            ‖frozenHiddenTaylorConditionalCosineCovariance n r M e (phi q)‖ :=
        (sourceL2Multiplication (uniformSineFeatureCompactDensityLInf u)).le_opNorm _
      _ ≤ 1 * (1 * 1) := by
        gcongr
        · exact hmultiplier u hu
        · calc
            ‖frozenHiddenTaylorConditionalCosineCovariance n r M e (phi q)‖ ≤
                ‖frozenHiddenTaylorConditionalCosineCovariance n r M e‖ * ‖phi q‖ :=
              (frozenHiddenTaylorConditionalCosineCovariance n r M e).le_opNorm _
            _ ≤ 1 * 1 := by
              gcongr
              · exact norm_frozenHiddenTaylorConditionalCosineCovariance_le_one hn r M e
              · exact hphi q
      _ = 1 := by ring
  rw [frozenHiddenTaylorConditionalCosineKernelAdaptedAnalysisGram_apply_operator,
    frozenHiddenTaylorConditionalCosineKernelAdaptedAnalysisGram_apply_operator]
  exact abs_third_inner_contraction_sub_le_two_mul_div_three K
    (norm_frozenHiddenTaylorConditionalSineCovariance_le_one hn r M e)
    (a i) (b i) (a j) (b j) (norm_nonneg (v - w))
    (himage v hv i) (himage w hw j)
    (norm_frozenHiddenTaylorConditionalCosineKernelAdaptedWeightedImage_sub_le_of_norm_le_one
      hn e v w (phi i) (hphi i))
    (norm_frozenHiddenTaylorConditionalCosineKernelAdaptedWeightedImage_sub_le_of_norm_le_one
      hn e v w (phi j) (hphi j))

end

end MMNNTrain
