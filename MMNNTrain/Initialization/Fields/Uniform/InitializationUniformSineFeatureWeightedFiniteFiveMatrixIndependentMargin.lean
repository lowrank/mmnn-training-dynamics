import MMNNTrain.Initialization.Fields.Uniform.InitializationUniformSineFeatureWeightedFiniteFiveMatrixUniformMargin
import MMNNTrain.Initialization.Covariance.InitializationOuterFeatureMatrixFiberGaussianChordReferenceFiveTestLimitStrict

/-!
Independent-width positive determinant margins for the finite weighted
Gaussian-chord references.

The earlier uniform margin was packaged on the diagonal `n = r`.  The kernel
limit is in fact unchanged along every pair of cofinal width and rank
schedules.  Passing that limit through one `L¹` kernel error makes the
comparison uniform over the unit ball of source sections.  A diagonal
contradiction then upgrades sequential cofinality to one rectangular tail:
all independently sufficiently large `n` and `r` share the same determinant
floor.
-/

namespace MMNNTrain

open Filter MeasureTheory Set Topology
open scoped NNReal

noncomputable section

/-- The `L¹` distance from an arbitrary finite width/rank reference kernel to
the Gaussian-chord limiting kernel. -/
def gaussianChordReferenceKernelL1Error (n r : ℕ) : ℝ :=
  ∫ p : ℝ × ℝ,
    |initializationOuterFeatureMatrixFiberGaussianChordReferenceKernel n r p.1 p.2 -
      diagonalGaussianChordReferenceLimitKernel p.1 p.2|
    ∂(normalizedIntervalMeasure.prod normalizedIntervalMeasure)

private theorem measurable_diagonalGaussianChordReferenceLimitKernel_pair_independent :
    Measurable (fun p : ℝ × ℝ ↦ diagonalGaussianChordReferenceLimitKernel p.1 p.2) := by
  rw [show (fun p : ℝ × ℝ ↦ diagonalGaussianChordReferenceLimitKernel p.1 p.2) =
      fun p ↦ uniformSineFeatureGaussianWeight p.1 *
        uniformSineFeatureGaussianWeight p.2 *
        Real.exp (uniformSineFeatureInner p.1 p.2 / 9) / 2 by
    funext p
    exact diagonalGaussianChordReferenceLimitKernel_eq_radial_inner p.1 p.2]
  exact (((continuous_uniformSineFeatureGaussianWeight.comp continuous_fst).mul
    (continuous_uniformSineFeatureGaussianWeight.comp continuous_snd)).mul
      (Real.continuous_exp.comp (continuous_uniformSineFeatureInner.div_const 9))).div_const 2
    |>.measurable

private theorem diagonalGaussianChordReferenceLimitKernel_nonneg_independent
    (x y : ℝ) : 0 ≤ diagonalGaussianChordReferenceLimitKernel x y := by
  unfold diagonalGaussianChordReferenceLimitKernel
  positivity

private theorem diagonalGaussianChordReferenceLimitKernel_le_half_independent
    (x y : ℝ) : diagonalGaussianChordReferenceLimitKernel x y ≤ 1 / 2 := by
  unfold diagonalGaussianChordReferenceLimitKernel
  apply (div_le_div_iff_of_pos_right (by norm_num : (0 : ℝ) < 2)).mpr
  exact Real.exp_le_one_iff.mpr (by
    have := uniformSineChordSqMean_nonneg x y
    linarith)

private theorem gaussianChordProfileFactor_profileMean_eq_independent
    {n r : ℕ} (hn : n ≠ 0) (hr : r ≠ 0) (x y : ℝ) :
    initializationUniformFixedBlockGaussianChordProfileFactor n r
      (initializationUniformFixedBlockHiddenChordProfileMean n r x y) =
        (Real.sqrt (1 + uniformSineChordSqMean x y / (9 * (r : ℝ))))⁻¹ ^ r / 2 := by
  let q : ℝ := uniformSineChordSqMean x y
  have hq : 0 ≤ q := uniformSineChordSqMean_nonneg x y
  have hnReal : (n : ℝ) ≠ 0 := by exact_mod_cast hn
  have hrReal : (r : ℝ) ≠ 0 := by exact_mod_cast hr
  have hvariance : (Real.toNNReal ((trainableVariance n : ℝ) *
      initializationUniformFixedBlockHiddenChordProfileMean n r x y) : ℝ) = q / 3 := by
    rw [initializationUniformFixedBlockHiddenChordProfileMean_eq_width_mul,
      trainableVariance_coe]
    have hscaled : 1 / (3 * (n : ℝ)) * ((n : ℝ) * q) = q / 3 := by
      field_simp [hnReal]
    rw [hscaled, Real.coe_toNNReal]
    exact div_nonneg hq (by norm_num)
  unfold initializationUniformFixedBlockGaussianChordProfileFactor
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, hvariance,
    outerWeightVariance_coe]
  congr 4
  field_simp [hrReal]
  dsimp only [q]
  ring

private theorem tendsto_gaussianChordProfileFactor_profileMean_of_cofinal_independent
    (width rank : ℕ → ℕ) (hwidth : Tendsto width atTop atTop)
    (hrank : Tendsto rank atTop atTop) (x y : ℝ) :
    Tendsto (fun t ↦
      initializationUniformFixedBlockGaussianChordProfileFactor (width t) (rank t)
        (initializationUniformFixedBlockHiddenChordProfileMean (width t) (rank t) x y))
      atTop (𝓝 (diagonalGaussianChordReferenceLimitKernel x y)) := by
  have hq : 0 ≤ uniformSineChordSqMean x y := uniformSineChordSqMean_nonneg x y
  have hfactor : (fun t ↦
      initializationUniformFixedBlockGaussianChordProfileFactor (width t) (rank t)
        (initializationUniformFixedBlockHiddenChordProfileMean (width t) (rank t) x y)) =ᶠ[atTop]
      fun t ↦
        (Real.sqrt (1 + uniformSineChordSqMean x y / (9 * (rank t : ℝ))))⁻¹ ^
          rank t / 2 := by
    filter_upwards [hwidth.eventually (eventually_ne_atTop 0),
      hrank.eventually (eventually_ne_atTop 0)] with t htWidth htRank
    exact gaussianChordProfileFactor_profileMean_eq_independent htWidth htRank x y
  have hbase := (tendsto_diagonalGaussianChordSqrtInverseProduct hq).comp hrank
  simpa only [diagonalGaussianChordReferenceLimitKernel] using
    hbase.congr' hfactor.symm

private theorem tendsto_gaussianChordReference_sub_profileMean_of_cofinal_independent
    (width rank : ℕ → ℕ) (hwidth : Tendsto width atTop atTop)
    (hrank : Tendsto rank atTop atTop) (x y : ℝ) :
    Tendsto (fun t ↦
      initializationOuterFeatureMatrixFiberGaussianChordReferenceKernel (width t) (rank t) x y -
        initializationUniformFixedBlockGaussianChordProfileFactor (width t) (rank t)
          (initializationUniformFixedBlockHiddenChordProfileMean (width t) (rank t) x y))
      atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro epsilon hepsilon
  let c : ℝ := 81 * epsilon ^ 2 / 8
  have hc : 0 < c := by
    dsimp only [c]
    positivity
  have hwidthReal : Tendsto (fun t ↦ (width t : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hwidth
  have hexp : Tendsto (fun t ↦ Real.exp (-(c * (width t : ℝ)))) atTop (𝓝 0) :=
    Real.tendsto_exp_neg_atTop_nhds_zero.comp (hwidthReal.const_mul_atTop hc)
  have hsmall : ∀ᶠ t : ℕ in atTop,
      Real.exp (-(c * (width t : ℝ))) < epsilon / 2 :=
    hexp.eventually (Iio_mem_nhds (half_pos hepsilon))
  have hall : ∀ᶠ t : ℕ in atTop,
      0 < width t ∧ 0 < rank t ∧
        Real.exp (-(c * (width t : ℝ))) < epsilon / 2 := by
    filter_upwards [hwidth.eventually (eventually_gt_atTop 0),
      hrank.eventually (eventually_gt_atTop 0), hsmall] with t htWidth htRank ht
    exact ⟨htWidth, htRank, ht⟩
  rcases eventually_atTop.1 hall with ⟨N, hN⟩
  refine ⟨N, fun t ht ↦ ?_⟩
  rcases hN t ht with ⟨htWidth, htRank, hsmall'⟩
  let n := width t
  let r := rank t
  let eta : ℝ := 9 * epsilon * (n : ℝ)
  have hn : n ≠ 0 := Nat.ne_of_gt htWidth
  have hr : 0 < r := htRank
  have heta : 0 ≤ eta := by
    dsimp only [eta]
    positivity
  have hsum : (∑ _j : Fin n, boundedIntervalSubgaussianVariance 0 4) = (4 * n : ℝ≥0) := by
    norm_num [boundedIntervalSubgaussianVariance, Finset.sum_const, nsmul_eq_mul]
    ring
  have hlinear : eta / (18 * (n : ℝ)) = epsilon / 2 := by
    dsimp only [eta]
    have hnReal : (n : ℝ) ≠ 0 := by exact_mod_cast hn
    field_simp
    ring
  have hquadratic : eta ^ 2 /
      (2 * (↑(∑ _j : Fin n, boundedIntervalSubgaussianVariance 0 4) : ℝ)) =
        c * (n : ℝ) := by
    rw [hsum]
    dsimp only [eta, c]
    push_cast
    have hnReal : (n : ℝ) ≠ 0 := by exact_mod_cast hn
    field_simp
    ring
  have hquadratic_neg : -eta ^ 2 /
      (2 * (↑(∑ _j : Fin n, boundedIntervalSubgaussianVariance 0 4) : ℝ)) =
        -(c * (n : ℝ)) := by
    rw [show -eta ^ 2 /
        (2 * (↑(∑ _j : Fin n, boundedIntervalSubgaussianVariance 0 4) : ℝ)) =
        -(eta ^ 2 /
          (2 * (↑(∑ _j : Fin n, boundedIntervalSubgaussianVariance 0 4) : ℝ))) by ring]
    rw [hquadratic]
  let k : Fin n := ⟨0, htWidth⟩
  have hradius :=
    abs_initializationOuterFeatureMatrixFiberGaussianChordReferenceKernel_sub_profileMean_le
      (r := r) k x y eta heta
  have hradius' :=
    initializationUniformFixedBlockGaussianChordProfileReferenceTailRadius_le_eta_div
      hn hr x y eta heta
  rw [hlinear, hquadratic_neg] at hradius'
  change dist
    (initializationOuterFeatureMatrixFiberGaussianChordReferenceKernel n r x y -
      initializationUniformFixedBlockGaussianChordProfileFactor n r
        (initializationUniformFixedBlockHiddenChordProfileMean n r x y)) 0 < epsilon
  rw [Real.dist_eq, sub_zero]
  calc
    |initializationOuterFeatureMatrixFiberGaussianChordReferenceKernel n r x y -
        initializationUniformFixedBlockGaussianChordProfileFactor n r
          (initializationUniformFixedBlockHiddenChordProfileMean n r x y)| ≤
        initializationUniformFixedBlockGaussianChordProfileReferenceTailRadius n r x y eta :=
      hradius
    _ ≤ epsilon / 2 + Real.exp (-(c * (n : ℝ))) := hradius'
    _ < epsilon / 2 + epsilon / 2 := by gcongr
    _ = epsilon := by ring

private theorem tendsto_gaussianChordReferenceKernel_of_cofinal_independent
    (width rank : ℕ → ℕ) (hwidth : Tendsto width atTop atTop)
    (hrank : Tendsto rank atTop atTop) (x y : ℝ) :
    Tendsto (fun t ↦
      initializationOuterFeatureMatrixFiberGaussianChordReferenceKernel (width t) (rank t) x y)
      atTop (𝓝 (diagonalGaussianChordReferenceLimitKernel x y)) := by
  have hfactor := tendsto_gaussianChordProfileFactor_profileMean_of_cofinal_independent
    width rank hwidth hrank x y
  have herror := tendsto_gaussianChordReference_sub_profileMean_of_cofinal_independent
    width rank hwidth hrank x y
  rw [show (fun t ↦
      initializationOuterFeatureMatrixFiberGaussianChordReferenceKernel (width t) (rank t) x y) =
      fun t ↦
        initializationUniformFixedBlockGaussianChordProfileFactor (width t) (rank t)
            (initializationUniformFixedBlockHiddenChordProfileMean
              (width t) (rank t) x y) +
          (initializationOuterFeatureMatrixFiberGaussianChordReferenceKernel
              (width t) (rank t) x y -
            initializationUniformFixedBlockGaussianChordProfileFactor (width t) (rank t)
              (initializationUniformFixedBlockHiddenChordProfileMean
                (width t) (rank t) x y)) by
    funext t
    ring]
  simpa only [add_zero] using hfactor.add herror

/-- The generic kernel `L¹` error vanishes along every pair of cofinal width
and rank schedules. -/
theorem tendsto_gaussianChordReferenceKernelL1Error_of_cofinal
    (width rank : ℕ → ℕ) (hwidth : Tendsto width atTop atTop)
    (hrank : Tendsto rank atTop atTop) :
    Tendsto (fun t ↦ gaussianChordReferenceKernelL1Error (width t) (rank t))
      atTop (𝓝 0) := by
  let ν : Measure ℝ := normalizedIntervalMeasure
  let F : ℕ → ℝ × ℝ → ℝ := fun t p ↦
    |initializationOuterFeatureMatrixFiberGaussianChordReferenceKernel
        (width t) (rank t) p.1 p.2 - diagonalGaussianChordReferenceLimitKernel p.1 p.2|
  let _ : IsFiniteMeasure ν := ⟨by
    dsimp only [ν]
    rw [normalizedIntervalMeasure_univ]
    norm_num⟩
  have hDint : Integrable (fun _ : ℝ × ℝ ↦ (1 : ℝ)) (ν.prod ν) :=
    integrable_const _
  have hmeas (t : ℕ) : AEStronglyMeasurable (F t) (ν.prod ν) := by
    dsimp only [F, ν]
    have hsub :=
      (measurable_initializationOuterFeatureMatrixFiberGaussianChordReferenceKernel
        (width t) (rank t)).sub
          measurable_diagonalGaussianChordReferenceLimitKernel_pair_independent
    simpa only [Pi.sub_apply, Real.norm_eq_abs] using hsub.norm.aestronglyMeasurable
  have hbound (t : ℕ) (p : ℝ × ℝ) : ‖F t p‖ ≤ 1 := by
    dsimp only [F]
    rw [Real.norm_eq_abs, abs_abs]
    apply (abs_le).2
    constructor <;> linarith
      [initializationOuterFeatureMatrixFiberGaussianChordReferenceKernel_nonneg
        (width t) (rank t) p.1 p.2,
       initializationOuterFeatureMatrixFiberGaussianChordReferenceKernel_le_half
        (width t) (rank t) p.1 p.2,
       diagonalGaussianChordReferenceLimitKernel_nonneg_independent p.1 p.2,
       diagonalGaussianChordReferenceLimitKernel_le_half_independent p.1 p.2]
  have hlim (p : ℝ × ℝ) : Tendsto (fun t ↦ F t p) atTop (𝓝 0) := by
    have hsub := (tendsto_gaussianChordReferenceKernel_of_cofinal_independent
      width rank hwidth hrank p.1 p.2).sub_const
        (diagonalGaussianChordReferenceLimitKernel p.1 p.2)
    have habs := hsub.abs
    simpa only [F, sub_self, abs_zero] using habs
  have hintegral : Tendsto (fun t ↦ ∫ p, F t p ∂ν.prod ν) atTop
      (𝓝 (∫ _p : ℝ × ℝ, (0 : ℝ) ∂ν.prod ν)) := by
    apply tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ)) hmeas hDint
    · intro t
      exact Eventually.of_forall fun p ↦ hbound t p
    · exact Eventually.of_forall hlim
  simpa only [gaussianChordReferenceKernelL1Error, F, ν, integral_zero] using hintegral

private theorem integrable_weightedFiveTestEntry_independent
    (n r : ℕ) (v : C(Set.Icc (-1 : ℝ) 1, ℝ)) (i j : Fin 5) :
    Integrable (fun p : ℝ × ℝ ↦
      initializationOuterFeatureMatrixFiberGaussianChordReferenceKernel n r p.1 p.2 *
        (uniformSineFeatureCompactDensityExtension v p.1 * trigonometricFiveTest i p.1) *
          (uniformSineFeatureCompactDensityExtension v p.2 * trigonometricFiveTest j p.2))
      (normalizedIntervalMeasure.prod normalizedIntervalMeasure) := by
  let _ : IsFiniteMeasure normalizedIntervalMeasure :=
    ⟨by rw [normalizedIntervalMeasure_univ]; norm_num⟩
  have hmeas : Measurable (fun p : ℝ × ℝ ↦
      initializationOuterFeatureMatrixFiberGaussianChordReferenceKernel n r p.1 p.2 *
        (uniformSineFeatureCompactDensityExtension v p.1 * trigonometricFiveTest i p.1) *
          (uniformSineFeatureCompactDensityExtension v p.2 * trigonometricFiveTest j p.2)) :=
    ((measurable_initializationOuterFeatureMatrixFiberGaussianChordReferenceKernel n r).mul
      ((continuous_uniformSineFeatureCompactDensityExtension v).measurable.comp measurable_fst
        |>.mul ((continuous_trigonometricFiveTest i).measurable.comp measurable_fst))).mul
      ((continuous_uniformSineFeatureCompactDensityExtension v).measurable.comp measurable_snd
        |>.mul ((continuous_trigonometricFiveTest j).measurable.comp measurable_snd))
  apply Integrable.of_bound hmeas.aestronglyMeasurable (2 * ‖v‖ ^ 2)
  filter_upwards with p
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_mul,
    abs_of_nonneg
      (initializationOuterFeatureMatrixFiberGaussianChordReferenceKernel_nonneg n r p.1 p.2)]
  calc
    initializationOuterFeatureMatrixFiberGaussianChordReferenceKernel n r p.1 p.2 *
          (|uniformSineFeatureCompactDensityExtension v p.1| *
            |trigonometricFiveTest i p.1|) *
          (|uniformSineFeatureCompactDensityExtension v p.2| *
            |trigonometricFiveTest j p.2|) ≤
        (1 / 2 : ℝ) * (‖v‖ * 2) * (‖v‖ * 2) := by
      gcongr
      · exact initializationOuterFeatureMatrixFiberGaussianChordReferenceKernel_le_half
          n r p.1 p.2
      · exact abs_uniformSineFeatureCompactDensityExtension_le_norm v p.1
      · exact abs_trigonometricFiveTest_le_two i p.1
      · exact abs_uniformSineFeatureCompactDensityExtension_le_norm v p.2
      · exact abs_trigonometricFiveTest_le_two j p.2
    _ = 2 * ‖v‖ ^ 2 := by ring

/-- One generic kernel `L¹` error controls every weighted five-test entry,
uniformly over all continuous source sections in the unit ball. -/
theorem abs_gaussianChordReferenceWeightedFiveTestMatrix_sub_limit_le
    (n r : ℕ) (v : C(Set.Icc (-1 : ℝ) 1, ℝ)) (hv : ‖v‖ ≤ 1) (i j : Fin 5) :
    |initializationGaussianChordReferenceWeightedFiveTestMatrix n r v i j -
        diagonalGaussianChordReferenceWeightedFiveTestMatrixLimit v i j| ≤
      4 * gaussianChordReferenceKernelL1Error n r := by
  let ν : Measure ℝ := normalizedIntervalMeasure
  let Kf : ℝ × ℝ → ℝ := fun p ↦
    initializationOuterFeatureMatrixFiberGaussianChordReferenceKernel n r p.1 p.2
  let K : ℝ × ℝ → ℝ := fun p ↦
    diagonalGaussianChordReferenceLimitKernel p.1 p.2
  let w : ℝ × ℝ → ℝ := fun p ↦
    (uniformSineFeatureCompactDensityExtension v p.1 * trigonometricFiveTest i p.1) *
      (uniformSineFeatureCompactDensityExtension v p.2 * trigonometricFiveTest j p.2)
  let _ : IsFiniteMeasure ν := ⟨by
    dsimp only [ν]
    rw [normalizedIntervalMeasure_univ]
    norm_num⟩
  have hfinite : Integrable (fun p ↦ Kf p * w p) (ν.prod ν) := by
    simpa only [Kf, w, ν, mul_assoc] using
      integrable_weightedFiveTestEntry_independent n r v i j
  have hlimit_meas : Measurable (fun p ↦ K p * w p) := by
    dsimp only [K, w]
    exact measurable_diagonalGaussianChordReferenceLimitKernel_pair_independent.mul
      ((((continuous_uniformSineFeatureCompactDensityExtension v).measurable.comp measurable_fst)
        |>.mul ((continuous_trigonometricFiveTest i).measurable.comp measurable_fst)).mul
      (((continuous_uniformSineFeatureCompactDensityExtension v).measurable.comp measurable_snd)
        |>.mul ((continuous_trigonometricFiveTest j).measurable.comp measurable_snd)))
  have hlimit : Integrable (fun p ↦ K p * w p) (ν.prod ν) := by
    apply Integrable.of_bound hlimit_meas.aestronglyMeasurable 2
    filter_upwards with p
    dsimp only [K, w]
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_mul,
      abs_of_nonneg (diagonalGaussianChordReferenceLimitKernel_nonneg_independent p.1 p.2)]
    calc
      diagonalGaussianChordReferenceLimitKernel p.1 p.2 *
            ((|uniformSineFeatureCompactDensityExtension v p.1| *
              |trigonometricFiveTest i p.1|) *
            (|uniformSineFeatureCompactDensityExtension v p.2| *
              |trigonometricFiveTest j p.2|)) ≤
          (1 / 2 : ℝ) * ((1 * 2) * (1 * 2)) := by
        gcongr
        · exact diagonalGaussianChordReferenceLimitKernel_le_half_independent p.1 p.2
        · exact (abs_uniformSineFeatureCompactDensityExtension_le_norm v p.1).trans hv
        · exact abs_trigonometricFiveTest_le_two i p.1
        · exact (abs_uniformSineFeatureCompactDensityExtension_le_norm v p.2).trans hv
        · exact abs_trigonometricFiveTest_le_two j p.2
      _ = 2 := by norm_num
  have herr_meas : Measurable (fun p ↦ |Kf p - K p|) := by
    have hsub :=
      (measurable_initializationOuterFeatureMatrixFiberGaussianChordReferenceKernel n r).sub
        measurable_diagonalGaussianChordReferenceLimitKernel_pair_independent
    simpa only [Kf, K, Pi.sub_apply, Real.norm_eq_abs] using hsub.norm
  have herr : Integrable (fun p ↦ |Kf p - K p|) (ν.prod ν) := by
    apply Integrable.of_bound herr_meas.aestronglyMeasurable 1
    filter_upwards with p
    rw [Real.norm_eq_abs, abs_abs]
    apply (abs_le).2
    constructor <;> dsimp only [Kf, K] <;> linarith
      [initializationOuterFeatureMatrixFiberGaussianChordReferenceKernel_nonneg n r p.1 p.2,
       initializationOuterFeatureMatrixFiberGaussianChordReferenceKernel_le_half n r p.1 p.2,
       diagonalGaussianChordReferenceLimitKernel_nonneg_independent p.1 p.2,
       diagonalGaussianChordReferenceLimitKernel_le_half_independent p.1 p.2]
  have hmain : |(∫ p, Kf p * w p ∂ν.prod ν) -
      (∫ p, K p * w p ∂ν.prod ν)| ≤
      4 * gaussianChordReferenceKernelL1Error n r := by
    rw [← integral_sub hfinite hlimit]
    calc
      |∫ p, Kf p * w p - K p * w p ∂ν.prod ν| ≤
        ∫ p, |Kf p * w p - K p * w p| ∂ν.prod ν :=
        abs_integral_le_integral_abs
      _ ≤ ∫ p, 4 * |Kf p - K p| ∂ν.prod ν := by
        apply integral_mono_ae (hfinite.sub hlimit).abs (herr.const_mul 4)
        filter_upwards with p
        have hwleft :
            |uniformSineFeatureCompactDensityExtension v p.1 *
              trigonometricFiveTest i p.1| ≤ 2 := by
          rw [abs_mul]
          calc
            |uniformSineFeatureCompactDensityExtension v p.1| *
                |trigonometricFiveTest i p.1| ≤ 1 * 2 := by
              gcongr
              exact (abs_uniformSineFeatureCompactDensityExtension_le_norm v p.1).trans hv
              exact abs_trigonometricFiveTest_le_two i p.1
            _ = 2 := by norm_num
        have hwright :
            |uniformSineFeatureCompactDensityExtension v p.2 *
              trigonometricFiveTest j p.2| ≤ 2 := by
          rw [abs_mul]
          calc
            |uniformSineFeatureCompactDensityExtension v p.2| *
                |trigonometricFiveTest j p.2| ≤ 1 * 2 := by
              gcongr
              exact (abs_uniformSineFeatureCompactDensityExtension_le_norm v p.2).trans hv
              exact abs_trigonometricFiveTest_le_two j p.2
            _ = 2 := by norm_num
        change |Kf p * w p - K p * w p| ≤ 4 * |Kf p - K p|
        rw [← sub_mul, abs_mul]
        have hw : |w p| ≤ 4 := by
          dsimp only [w]
          rw [abs_mul]
          nlinarith [abs_nonneg
            (uniformSineFeatureCompactDensityExtension v p.1 *
              trigonometricFiveTest i p.1),
            abs_nonneg
              (uniformSineFeatureCompactDensityExtension v p.2 *
                trigonometricFiveTest j p.2)]
        calc
          |Kf p - K p| * |w p| ≤ |Kf p - K p| * 4 := by gcongr
          _ = 4 * |Kf p - K p| := by ring
      _ = 4 * gaussianChordReferenceKernelL1Error n r := by
        rw [integral_const_mul]
        rfl
  simpa only [initializationGaussianChordReferenceWeightedFiveTestMatrix,
    diagonalGaussianChordReferenceWeightedFiveTestMatrixLimit, Kf, K, w, ν, mul_assoc]
    using hmain

/-- Along arbitrary cofinal width/rank schedules, every unit section whose
limiting determinant is at least `d` eventually has finite determinant at
least `d / 2`, uniformly in the section. -/
theorem eventually_forall_unitSection_weightedFiveTestMatrix_det_lower_of_cofinal
    (width rank : ℕ → ℕ) (hwidth : Tendsto width atTop atTop)
    (hrank : Tendsto rank atTop atTop) {d : ℝ} (hd : 0 < d) :
    ∀ᶠ t : ℕ in atTop, ∀ v : C(Set.Icc (-1 : ℝ) 1, ℝ), ‖v‖ ≤ 1 →
      d ≤ (diagonalGaussianChordReferenceWeightedFiveTestMatrixLimit v).det →
      d / 2 ≤
        (initializationGaussianChordReferenceWeightedFiveTestMatrix
          (width t) (rank t) v).det := by
  let rho : ℝ := d / 19200
  have hrho : 0 < rho := by
    dsimp only [rho]
    positivity
  have hfour : Tendsto
      (fun t ↦ 4 * gaussianChordReferenceKernelL1Error (width t) (rank t))
      atTop (𝓝 0) := by
    simpa only [mul_zero] using
      (tendsto_const_nhds : Tendsto (fun _ : ℕ ↦ (4 : ℝ)) atTop (𝓝 4)).mul
        (tendsto_gaussianChordReferenceKernelL1Error_of_cofinal
          width rank hwidth hrank)
  filter_upwards [hfour.eventually (Iio_mem_nhds hrho)] with t ht
  intro v hv hdet
  let A := diagonalGaussianChordReferenceWeightedFiveTestMatrixLimit v
  let B := initializationGaussianChordReferenceWeightedFiveTestMatrix
    (width t) (rank t) v
  have hentry (i j : Fin 5) : |B i j - A i j| ≤ rho := by
    exact (abs_gaussianChordReferenceWeightedFiveTestMatrix_sub_limit_le
      (width t) (rank t) v hv i j).trans ht.le
  have hstable := det_lower_of_entrywise_abs_le A B
    (C := 2) (rho := rho) (d := d) (by norm_num) hrho.le
    (fun i j ↦ abs_diagonalGaussianChordReferenceWeightedFiveTestMatrixLimit_le_two
      v hv i j)
    (fun i j ↦ abs_initializationGaussianChordReferenceWeightedFiveTestMatrix_le_two
      (width t) (rank t) v hv i j)
    hentry hdet
  dsimp only [A, B] at hstable ⊢
  have hloss : 600 * rho * (2 : ℝ) ^ 4 = d / 2 := by
    dsimp only [rho]
    ring
  rw [hloss] at hstable
  linarith

/-- A positive limiting floor is inherited on one rectangular tail of
independent finite widths and ranks, uniformly over every unit section. -/
theorem exists_threshold_forall_unitSection_weightedFiveTestMatrix_det_lower
    {d : ℝ} (hd : 0 < d) :
    ∃ N : ℕ, ∀ n r : ℕ, N ≤ n → N ≤ r →
      ∀ v : C(Set.Icc (-1 : ℝ) 1, ℝ), ‖v‖ ≤ 1 →
        d ≤ (diagonalGaussianChordReferenceWeightedFiveTestMatrixLimit v).det →
        d / 2 ≤ (initializationGaussianChordReferenceWeightedFiveTestMatrix n r v).det := by
  by_contra htail
  push Not at htail
  choose n r hn hr v hv hlimit hbad using htail
  have hn_cofinal : Tendsto n atTop atTop := by
    rw [tendsto_atTop]
    intro b
    filter_upwards [eventually_ge_atTop b] with t ht
    exact ht.trans (hn t)
  have hr_cofinal : Tendsto r atTop atTop := by
    rw [tendsto_atTop]
    intro b
    filter_upwards [eventually_ge_atTop b] with t ht
    exact ht.trans (hr t)
  rcases eventually_atTop.1
      (eventually_forall_unitSection_weightedFiveTestMatrix_det_lower_of_cofinal
        n r hn_cofinal hr_cofinal hd) with ⟨T, hT⟩
  exact (not_lt_of_ge (hT T le_rfl (v T) (hv T) (hlimit T))) (hbad T)

/-- The compactified chord chart consequently has one positive determinant
floor for all independently sufficiently large width/rank pairs. -/
theorem exists_pos_threshold_uniform_compactifiedWeightedFiveTestMatrix_det_lower :
    ∃ d : ℝ, 0 < d ∧ ∃ N : ℕ, ∀ n r : ℕ, N ≤ n → N ≤ r →
      ∀ xy : Set.Icc (-1 : ℝ) 1 × Set.Icc (-1 : ℝ) 1,
        d ≤ (initializationGaussianChordReferenceWeightedFiveTestMatrix n r
          (uniformSineFeatureLimitCompactifiedChordCompactSection xy.1 xy.2)).det := by
  obtain ⟨D, hD, hlimit⟩ :=
    exists_pos_uniform_compactifiedWeightedFiveTestMatrixLimit_det_lower
  obtain ⟨N, hN⟩ :=
    exists_threshold_forall_unitSection_weightedFiveTestMatrix_det_lower hD
  refine ⟨D / 2, half_pos hD, N, ?_⟩
  intro n r hn hr xy
  exact hN n r hn hr
    (uniformSineFeatureLimitCompactifiedChordCompactSection xy.1 xy.2)
    (norm_uniformSineFeatureLimitCompactifiedChordCompactSection_le_one xy.1 xy.2)
    (hlimit xy)

end

end MMNNTrain
