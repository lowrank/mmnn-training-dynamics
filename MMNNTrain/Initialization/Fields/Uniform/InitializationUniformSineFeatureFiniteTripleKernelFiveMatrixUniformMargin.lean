import MMNNTrain.Initialization.Fields.Uniform.InitializationUniformSineFeatureFiniteTripleKernelFiveMatrix
import MMNNTrain.Initialization.Fields.Uniform.InitializationUniformSineFeatureTripleKernelFiveMatrixUniformMargin
import MMNNTrain.Initialization.Fields.Uniform.InitializationUniformSineFeatureLimitSectionNorm
import MMNNTrain.Scaffold.LinearAlgebra.FiniteFiveMatrixDeterminantLipschitz

/-!
# Uniform finite-width margin for the triple-kernel five matrix

The four-variable limit used by the finite-width comparison is the Fubini
expansion of the nested limiting triple-kernel matrix.  Consequently the
uniform positive limiting determinant floor persists at all sufficiently
large diagonal widths.
-/

namespace MMNNTrain

open Filter MeasureTheory Set Topology

noncomputable section

private instance : IsFiniteMeasure normalizedIntervalMeasure := ⟨by
  rw [normalizedIntervalMeasure_univ]
  norm_num⟩

private theorem expandedLimit_eq_tripleKernelFiveTestMatrixLimit
    (v : C(Set.Icc (-1 : ℝ) 1, ℝ)) :
    diagonalGaussianChordReferenceTripleKernelFiveTestMatrixExpandedLimit v =
      diagonalGaussianChordReferenceTripleKernelFiveTestMatrixLimit v := by
  ext i j
  let ν : Measure ℝ := normalizedIntervalMeasure
  let K : ℝ × ℝ → ℝ := fun p ↦
    diagonalGaussianChordReferenceLimitKernel p.1 p.2
  let F : ((ℝ × ℝ) × (ℝ × ℝ)) → ℝ := fun q ↦
    K q.1 * (K (q.1.1, q.2.1) * K (q.1.2, q.2.2)) *
      (uniformSineFeatureCompactDensityExtension v q.1.1 *
        uniformSineFeatureCompactDensityExtension v q.1.2 *
        trigonometricFiveTest i q.2.1 * trigonometricFiveTest j q.2.2)
  have hK : Measurable K := by
    dsimp only [K]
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
  have hFmeas : Measurable F := by
    dsimp only [F]
    exact ((hK.comp measurable_fst).mul
      ((hK.comp ((measurable_fst.comp measurable_fst).prodMk
        (measurable_fst.comp measurable_snd))).mul
      (hK.comp ((measurable_snd.comp measurable_fst).prodMk
        (measurable_snd.comp measurable_snd))))).mul
      (((((continuous_uniformSineFeatureCompactDensityExtension v).measurable.comp
        (measurable_fst.comp measurable_fst)).mul
        ((continuous_uniformSineFeatureCompactDensityExtension v).measurable.comp
          (measurable_snd.comp measurable_fst))).mul
        ((continuous_trigonometricFiveTest i).measurable.comp
          (measurable_fst.comp measurable_snd))).mul
        ((continuous_trigonometricFiveTest j).measurable.comp
          (measurable_snd.comp measurable_snd)))
  have hFint : Integrable F ((ν.prod ν).prod (ν.prod ν)) := by
    apply Integrable.of_bound hFmeas.aestronglyMeasurable (4 * ‖v‖ ^ 2)
    filter_upwards with q
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_mul, abs_mul, abs_mul]
    have hKhalf (p : ℝ × ℝ) : |K p| ≤ 1 / 2 := by
      dsimp only [K]
      rw [abs_of_nonneg (by
        unfold diagonalGaussianChordReferenceLimitKernel
        positivity)]
      unfold diagonalGaussianChordReferenceLimitKernel
      apply (div_le_div_iff_of_pos_right (by norm_num : (0 : ℝ) < 2)).mpr
      exact Real.exp_le_one_iff.mpr (by
        have := uniformSineChordSqMean_nonneg p.1 p.2
        linarith)
    calc
      |K q.1| * (|K (q.1.1, q.2.1)| * |K (q.1.2, q.2.2)|) *
          (|uniformSineFeatureCompactDensityExtension v q.1.1| *
            |uniformSineFeatureCompactDensityExtension v q.1.2| *
            |trigonometricFiveTest i q.2.1| * |trigonometricFiveTest j q.2.2|) ≤
          (1 / 2 : ℝ) * ((1 / 2) * (1 / 2)) *
            (‖v‖ * ‖v‖ * 2 * 2) := by
        gcongr
        · exact hKhalf q.1
        · exact hKhalf (q.1.1, q.2.1)
        · exact hKhalf (q.1.2, q.2.2)
        · exact abs_uniformSineFeatureCompactDensityExtension_le_norm v q.1.1
        · exact abs_uniformSineFeatureCompactDensityExtension_le_norm v q.1.2
        · exact abs_trigonometricFiveTest_le_two i q.2.1
        · exact abs_trigonometricFiveTest_le_two j q.2.2
      _ ≤ 4 * ‖v‖ ^ 2 := by nlinarith [sq_nonneg ‖v‖]
  have hsource : ∀ᵐ x ∂ν, x ∈ Set.Icc (-1 : ℝ) 1 := by
    dsimp only [ν]
    rw [normalizedIntervalMeasure]
    exact Measure.ae_smul_measure (ae_restrict_mem measurableSet_Icc) (1 / 2 : ENNReal)
  have hsourcePair : ∀ᵐ p ∂ν.prod ν,
      p.1 ∈ Set.Icc (-1 : ℝ) 1 ∧ p.2 ∈ Set.Icc (-1 : ℝ) 1 := by
    apply (Measure.ae_prod_iff_ae_ae
      ((measurableSet_Icc.preimage measurable_fst).inter
        (measurableSet_Icc.preimage measurable_snd))).2
    filter_upwards [hsource] with x hx
    filter_upwards [hsource] with y hy
    exact ⟨hx, hy⟩
  rw [diagonalGaussianChordReferenceTripleKernelFiveTestMatrixExpandedLimit,
    diagonalGaussianChordReferenceTripleKernelFiveTestMatrixLimit]
  change (∫ q, F q ∂(ν.prod ν).prod (ν.prod ν)) = _
  rw [integral_prod _ hFint]
  apply integral_congr_ae
  filter_upwards [hsourcePair] with p hp
  obtain ⟨hx, hy⟩ := hp
  have haction (k : Fin 5) (x : ℝ) :
      (∫ y, diagonalGaussianChordReferenceLimitKernel x y *
          uniformSineFeatureCompactDensityExtension (trigonometricFiveCompactTest k) y
          ∂ν) =
        ∫ y, diagonalGaussianChordReferenceLimitKernel x y *
          trigonometricFiveTest k y ∂ν := by
    apply integral_congr_ae
    filter_upwards [hsource] with y hy'
    rw [uniformSineFeatureCompactDensityExtension_of_mem _ y hy']
    rfl
  rw [show (fun y : ℝ × ℝ ↦ F (p, y)) = fun y ↦
      (K p * (uniformSineFeatureCompactDensityExtension v p.1 *
        uniformSineFeatureCompactDensityExtension v p.2)) *
      ((K (p.1, y.1) * trigonometricFiveTest i y.1) *
        (K (p.2, y.2) * trigonometricFiveTest j y.2)) by
    funext y
    dsimp only [F]
    ring, integral_const_mul,
    integral_prod_mul (μ := ν) (ν := ν)
      (fun a ↦ K (p.1, a) * trigonometricFiveTest i a)
      (fun b ↦ K (p.2, b) * trigonometricFiveTest j b)]
  simp only [F, K, uniformSineFeatureCompactDensityExtension_of_mem v p.1 hx,
    uniformSineFeatureCompactDensityExtension_of_mem v p.2 hy,
    tripleKernelWeightedFiveTest, ContinuousMap.mul_apply]
  rw [uniformSineFeatureCompactDensityExtension_of_mem _ p.1 hx,
    uniformSineFeatureCompactDensityExtension_of_mem _ p.2 hy]
  change _ = diagonalGaussianChordReferenceLimitKernel p.1 p.2 *
      (v ⟨p.1, hx⟩ * (∫ a, diagonalGaussianChordReferenceLimitKernel p.1 a *
        uniformSineFeatureCompactDensityExtension (trigonometricFiveCompactTest i) a ∂ν)) *
      (v ⟨p.2, hy⟩ * (∫ b, diagonalGaussianChordReferenceLimitKernel p.2 b *
        uniformSineFeatureCompactDensityExtension (trigonometricFiveCompactTest j) b ∂ν))
  rw [haction i p.1, haction j p.2]
  ring

private theorem norm_limitKernelAction_fiveTest_le_one (k : Fin 5) :
    ‖diagonalGaussianChordReferenceLimitKernelActionLinearMap
      (trigonometricFiveCompactTest k)‖ ≤ 1 := by
  rw [ContinuousMap.norm_le]
  · intro x
    rw [Real.norm_eq_abs]
    change |∫ y, diagonalGaussianChordReferenceLimitKernel (x : ℝ) y *
      uniformSineFeatureCompactDensityExtension (trigonometricFiveCompactTest k) y
      ∂normalizedIntervalMeasure| ≤ 1
    apply abs_integral_normalizedIntervalMeasure_le_of_ae_abs_le
    filter_upwards with y
    rw [abs_mul, abs_of_nonneg (by
      unfold diagonalGaussianChordReferenceLimitKernel
      positivity)]
    have hkhalf : diagonalGaussianChordReferenceLimitKernel (x : ℝ) y ≤ 1 / 2 := by
      unfold diagonalGaussianChordReferenceLimitKernel
      apply (div_le_div_iff_of_pos_right (by norm_num : (0 : ℝ) < 2)).mpr
      exact Real.exp_le_one_iff.mpr (by
        have := uniformSineChordSqMean_nonneg (x : ℝ) y
        linarith)
    have htest : |uniformSineFeatureCompactDensityExtension
        (trigonometricFiveCompactTest k) y| ≤ 2 := by
      refine (abs_uniformSineFeatureCompactDensityExtension_le_norm _ y).trans ?_
      rw [ContinuousMap.norm_le]
      · intro z
        exact abs_trigonometricFiveTest_le_two k z
      · norm_num
    calc
      diagonalGaussianChordReferenceLimitKernel (x : ℝ) y *
          |uniformSineFeatureCompactDensityExtension (trigonometricFiveCompactTest k) y| ≤
          (1 / 2 : ℝ) * 2 := mul_le_mul hkhalf htest (abs_nonneg _) (by norm_num)
      _ = 1 := by norm_num
  · norm_num

private theorem abs_expandedLimit_entry_le_half
    (v : C(Set.Icc (-1 : ℝ) 1, ℝ)) (hv : ‖v‖ ≤ 1) (i j : Fin 5) :
    |diagonalGaussianChordReferenceTripleKernelFiveTestMatrixExpandedLimit v i j| ≤ 1 / 2 := by
  rw [expandedLimit_eq_tripleKernelFiveTestMatrixLimit]
  rw [diagonalGaussianChordReferenceTripleKernelFiveTestMatrixLimit, ← Real.norm_eq_abs]
  calc
    ‖∫ p : ℝ × ℝ,
        diagonalGaussianChordReferenceLimitKernel p.1 p.2 *
          uniformSineFeatureCompactDensityExtension (tripleKernelWeightedFiveTest v i) p.1 *
          uniformSineFeatureCompactDensityExtension (tripleKernelWeightedFiveTest v j) p.2
        ∂(normalizedIntervalMeasure.prod normalizedIntervalMeasure)‖ ≤
        (1 / 2 : ℝ) *
          (normalizedIntervalMeasure.prod normalizedIntervalMeasure).real Set.univ :=
      norm_integral_le_of_norm_le_const (by
        filter_upwards with p
        rw [Real.norm_eq_abs, abs_mul, abs_mul]
        have hk : |diagonalGaussianChordReferenceLimitKernel p.1 p.2| ≤ 1 / 2 := by
          rw [abs_of_nonneg (by
            unfold diagonalGaussianChordReferenceLimitKernel
            positivity)]
          unfold diagonalGaussianChordReferenceLimitKernel
          apply (div_le_div_iff_of_pos_right (by norm_num : (0 : ℝ) < 2)).mpr
          exact Real.exp_le_one_iff.mpr (by
            have := uniformSineChordSqMean_nonneg p.1 p.2
            linarith)
        have ha (k : Fin 5) (x : ℝ) :
            |uniformSineFeatureCompactDensityExtension
              (tripleKernelWeightedFiveTest v k) x| ≤ 1 := by
          rw [tripleKernelWeightedFiveTest]
          refine (abs_uniformSineFeatureCompactDensityExtension_le_norm _ x).trans ?_
          calc
            ‖v * diagonalGaussianChordReferenceLimitKernelActionLinearMap
                (trigonometricFiveCompactTest k)‖ ≤
                ‖v‖ * ‖diagonalGaussianChordReferenceLimitKernelActionLinearMap
                  (trigonometricFiveCompactTest k)‖ := norm_mul_le _ _
            _ ≤ 1 := by
              nlinarith [norm_nonneg v,
                norm_limitKernelAction_fiveTest_le_one k]
        calc
          |diagonalGaussianChordReferenceLimitKernel p.1 p.2| *
              |uniformSineFeatureCompactDensityExtension
                (tripleKernelWeightedFiveTest v i) p.1| *
              |uniformSineFeatureCompactDensityExtension
                (tripleKernelWeightedFiveTest v j) p.2| ≤ (1 / 2 : ℝ) * 1 * 1 := by
            gcongr
            · exact ha i p.1
            · exact ha j p.2
          _ = 1 / 2 := by norm_num)
    _ = 1 / 2 := by
      simp [Measure.real, normalizedIntervalMeasure_univ]

/-- Public form of the Fubini identification, for independent-width
extensions of the finite triple-kernel matrix. -/
theorem diagonalGaussianChordReferenceTripleKernelFiveTestMatrixExpandedLimit_eq_limit
    (v : C(Set.Icc (-1 : ℝ) 1, ℝ)) :
    diagonalGaussianChordReferenceTripleKernelFiveTestMatrixExpandedLimit v =
      diagonalGaussianChordReferenceTripleKernelFiveTestMatrixLimit v :=
  expandedLimit_eq_tripleKernelFiveTestMatrixLimit v

/-- Public uniform entry bound for the expanded limiting triple matrix. -/
theorem abs_diagonalGaussianChordReferenceTripleKernelFiveTestMatrixExpandedLimit_le_half
    (v : C(Set.Icc (-1 : ℝ) 1, ℝ)) (hv : ‖v‖ ≤ 1) (i j : Fin 5) :
    |diagonalGaussianChordReferenceTripleKernelFiveTestMatrixExpandedLimit v i j| ≤ 1 / 2 :=
  abs_expandedLimit_entry_le_half v hv i j

/-- A positive determinant floor for the limiting triple-kernel matrices is
eventually inherited uniformly by the finite diagonal-width matrices. -/
theorem exists_pos_eventually_uniform_compactifiedTripleKernelFiveTestMatrix_det_lower :
    ∃ d : ℝ, 0 < d ∧ ∀ᶠ t : ℕ in atTop,
      ∀ xy : Set.Icc (-1 : ℝ) 1 × Set.Icc (-1 : ℝ) 1,
        d ≤ (initializationGaussianChordReferenceTripleKernelFiveTestMatrix t
          (uniformSineFeatureLimitCompactifiedChordCompactSection xy.1 xy.2)).det := by
  obtain ⟨d, hd, hlimit⟩ :=
    exists_pos_uniform_compactifiedTripleKernelFiveTestMatrixLimit_det_lower
  let rho : ℝ := min (d / 19200) 1
  have hrho : 0 < rho := lt_min (div_pos hd (by norm_num)) zero_lt_one
  have hfour : Tendsto (fun t ↦ 4 * diagonalGaussianChordReferenceTripleKernelL1Error t)
      atTop (nhds 0) := by
    simpa only [mul_zero] using
      (tendsto_const_nhds : Tendsto (fun _ : ℕ ↦ (4 : ℝ)) atTop (nhds 4)).mul
        tendsto_diagonalGaussianChordReferenceTripleKernelL1Error_zero
  refine ⟨d / 2, half_pos hd, ?_⟩
  filter_upwards [hfour.eventually (Iio_mem_nhds hrho)] with t ht
  intro xy
  let v := uniformSineFeatureLimitCompactifiedChordCompactSection xy.1 xy.2
  have hv : ‖v‖ ≤ 1 :=
    norm_uniformSineFeatureLimitCompactifiedChordCompactSection_le_one xy.1 xy.2
  let A := diagonalGaussianChordReferenceTripleKernelFiveTestMatrixLimit v
  let B := initializationGaussianChordReferenceTripleKernelFiveTestMatrix t v
  have hclose (i j : Fin 5) : |B i j - A i j| ≤ rho := by
    dsimp only [A, B]
    rw [← expandedLimit_eq_tripleKernelFiveTestMatrixLimit]
    exact (abs_initializationGaussianChordReferenceTripleKernelFiveTestMatrix_sub_expandedLimit_le
      t v hv i j).trans ht.le
  have hA (i j : Fin 5) : |A i j| ≤ 2 := by
    dsimp only [A]
    rw [← expandedLimit_eq_tripleKernelFiveTestMatrixLimit]
    exact (abs_expandedLimit_entry_le_half v hv i j).trans (by norm_num)
  have hB (i j : Fin 5) : |B i j| ≤ 2 := by
    calc
      |B i j| = |A i j + (B i j - A i j)| := by ring_nf
      _ ≤ |A i j| + |B i j - A i j| := abs_add_le _ _
      _ ≤ 2 := by
        have hrho_one : rho ≤ 1 := min_le_right _ _
        have hc := hclose i j
        have hAhalf : |A i j| ≤ 1 / 2 := by
          dsimp only [A]
          rw [← expandedLimit_eq_tripleKernelFiveTestMatrixLimit]
          exact abs_expandedLimit_entry_le_half v hv i j
        linarith
  have hstable := det_lower_of_entrywise_abs_le A B
    (C := 2) (rho := rho) (d := d) (by norm_num) hrho.le hA hB hclose (hlimit xy)
  have hloss : 600 * rho * (2 : ℝ) ^ 4 ≤ d / 2 := by
    have hrho_d : rho ≤ d / 19200 := min_le_left _ _
    nlinarith
  dsimp only [A, B] at hstable ⊢
  linarith

end

end MMNNTrain
