import MMNNTrain.Initialization.Fields.FrozenTaylor.InitializationFrozenHiddenTaylorFiberGaussianChordFiveMean
import MMNNTrain.Initialization.Fields.FrozenResidual.InitializationFrozenResidualWeightedTestPerturbation
import MMNNTrain.Initialization.Fields.Uniform.InitializationUniformSineFeatureWeightedFiniteFiveMatrix

/-!
The frozen-Taylor Gaussian-chord mean formula for section-weighted five tests.

This is the weighted analogue of
`InitializationFrozenHiddenTaylorFiberGaussianChordFiveMean`.  The section is
the continuous compact-source function already used by the finite Gaussian-
chord reference matrix, extended continuously to the real source line.
-/

namespace MMNNTrain

open MeasureTheory ProbabilityTheory Set

noncomputable section

private instance : IsFiniteMeasure normalizedIntervalMeasure := ⟨by
  rw [normalizedIntervalMeasure_univ]
  norm_num⟩

private theorem ae_normalizedIntervalMeasure_prod_mem_sourceIcc :
    ∀ᵐ p ∂normalizedIntervalMeasure.prod normalizedIntervalMeasure,
      p.1 ∈ Set.Icc (-1 : ℝ) 1 ∧ p.2 ∈ Set.Icc (-1 : ℝ) 1 := by
  have hIcc : ∀ᵐ x ∂normalizedIntervalMeasure, x ∈ Set.Icc (-1 : ℝ) 1 := by
    rw [normalizedIntervalMeasure]
    exact Measure.ae_smul_measure (ae_restrict_mem measurableSet_Icc) (1 / 2 : ENNReal)
  refine (Measure.ae_prod_iff_ae_ae
    (p := fun p : ℝ × ℝ ↦
      p.1 ∈ Set.Icc (-1 : ℝ) 1 ∧ p.2 ∈ Set.Icc (-1 : ℝ) 1) ?_).2 ?_
  · exact (measurableSet_Icc.preimage measurable_fst).inter
      (measurableSet_Icc.preimage measurable_snd)
  · filter_upwards [hIcc] with x hx
    filter_upwards [hIcc] with y hy
    exact ⟨hx, hy⟩

private theorem measurable_frozenHiddenTaylorSinePhase_on_row_source_weighted
    {n r M : ℕ}
    (e : (Finset.univ \ initializationOuterFeatureCoordinates n r :
      Finset (InitializationCoordinate n r)) → ℝ)
    (k : Fin n) :
    Measurable (fun q : (ℝ × (Fin r → ℝ)) × ℝ ↦
      Real.sin (outerFeatureMatrixFiberFrozenHiddenTaylorPhase M e k q.1 ((q.2 + 1) / 2))) := by
  have hpoly (i : Fin r) :
      Continuous (fun q : (ℝ × (Fin r → ℝ)) × ℝ ↦
        outerFeatureMatrixFiberFrozenHiddenTaylorPolynomial M e i ((q.2 + 1) / 2)) := by
    unfold outerFeatureMatrixFiberFrozenHiddenTaylorPolynomial
    apply (continuous_outerWeightMatrixEnvironmentHiddenTaylorPolynomial n r M
      (outerWeightMatrixEnvironmentTuple n r
        (nonAmplitudeEnvironmentLift n r
          (nonAmplitudeEnvironmentTuple n r
            (outerFeatureMatrixReassembly n r e
              (outerFeatureMatrixConstantRows (0, fun _ ↦ 0)))))) i).comp
    fun_prop
  have hphase : Continuous (fun q : (ℝ × (Fin r → ℝ)) × ℝ ↦
      outerFeatureMatrixFiberFrozenHiddenTaylorPhase M e k q.1 ((q.2 + 1) / 2)) := by
    unfold outerFeatureMatrixFiberFrozenHiddenTaylorPhase
    apply Continuous.add
    · exact continuous_fst.comp continuous_fst
    · apply continuous_finsetSum
      intro i _
      exact ((continuous_apply i).comp (continuous_snd.comp continuous_fst)).mul (hpoly i)
  exact (Real.continuous_sin.comp hphase).measurable

private theorem integral_rowSourceWeightedFiveTestCoefficient_mul_eq_kernel
    {α : Type*} [MeasurableSpace α] (ν : Measure α) [IsFiniteMeasure ν]
    (u : α → ℝ → ℝ) (K : ℝ → ℝ → ℝ)
    (hu : Measurable (fun q : α × ℝ ↦ u q.1 q.2))
    (hubound : ∀ p x, |u p x| ≤ 1)
    (hcov : ∀ x y, (∫ p, u p x * u p y ∂ν) = K x y)
    (v : ℝ → ℝ) (hv : Continuous v)
    (hunit : ∀ x ∈ Set.Icc (-1 : ℝ) 1, |v x| ≤ 1) (i j : Fin 5) :
    (∫ p, (∫ x, u p x * (v x * trigonometricFiveTest i x)
          ∂normalizedIntervalMeasure) *
        (∫ y, u p y * (v y * trigonometricFiveTest j y)
          ∂normalizedIntervalMeasure) ∂ν) =
      ∫ x, ∫ y, K x y * (v x * trigonometricFiveTest i x) *
        (v y * trigonometricFiveTest j y) ∂normalizedIntervalMeasure
      ∂normalizedIntervalMeasure := by
  let T : α × (ℝ × ℝ) → ℝ := fun q ↦
    (u q.1 q.2.1 * (v q.2.1 * trigonometricFiveTest i q.2.1)) *
      (u q.1 q.2.2 * (v q.2.2 * trigonometricFiveTest j q.2.2))
  have hleft : Measurable (fun q : α × (ℝ × ℝ) ↦ u q.1 q.2.1) :=
    hu.comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd))
  have hright : Measurable (fun q : α × (ℝ × ℝ) ↦ u q.1 q.2.2) :=
    hu.comp (measurable_fst.prodMk (measurable_snd.comp measurable_snd))
  have hvmeas : Measurable v := hv.measurable
  have hTmeas : Measurable T := by
    exact (hleft.mul ((hvmeas.comp (measurable_fst.comp measurable_snd)).mul
      ((continuous_trigonometricFiveTest i).measurable.comp
        (measurable_fst.comp measurable_snd)))).mul
      (hright.mul ((hvmeas.comp (measurable_snd.comp measurable_snd)).mul
        ((continuous_trigonometricFiveTest j).measurable.comp
          (measurable_snd.comp measurable_snd))))
  have hIcc : ∀ᵐ x ∂normalizedIntervalMeasure, x ∈ Set.Icc (-1 : ℝ) 1 := by
    rw [normalizedIntervalMeasure]
    exact Measure.ae_smul_measure (ae_restrict_mem measurableSet_Icc) (1 / 2 : ENNReal)
  have hpair := ae_normalizedIntervalMeasure_prod_mem_sourceIcc
  have hfull : ∀ᵐ q ∂ν.prod (normalizedIntervalMeasure.prod normalizedIntervalMeasure),
      q.2.1 ∈ Set.Icc (-1 : ℝ) 1 ∧ q.2.2 ∈ Set.Icc (-1 : ℝ) 1 := by
    refine (Measure.ae_prod_iff_ae_ae
      (p := fun q : α × (ℝ × ℝ) ↦
        q.2.1 ∈ Set.Icc (-1 : ℝ) 1 ∧ q.2.2 ∈ Set.Icc (-1 : ℝ) 1) ?_).2 ?_
    · exact ((measurableSet_Icc.preimage measurable_fst).inter
        (measurableSet_Icc.preimage measurable_snd)).preimage measurable_snd
    · filter_upwards with p
      exact hpair
  have hT : Integrable T (ν.prod (normalizedIntervalMeasure.prod normalizedIntervalMeasure)) := by
    refine Integrable.of_bound hTmeas.aestronglyMeasurable 4 ?_
    filter_upwards [hfull] with q hq
    dsimp only [T]
    simp only [Real.norm_eq_abs, abs_mul]
    calc
      |u q.1 q.2.1| * (|v q.2.1| * |trigonometricFiveTest i q.2.1|) *
          (|u q.1 q.2.2| * (|v q.2.2| * |trigonometricFiveTest j q.2.2|)) ≤
          1 * (1 * 2) * (1 * (1 * 2)) := by
            gcongr
            · exact hubound q.1 q.2.1
            · exact hunit q.2.1 hq.1
            · exact abs_trigonometricFiveTest_le_two i q.2.1
            · exact hubound q.1 q.2.2
            · exact hunit q.2.2 hq.2
            · exact abs_trigonometricFiveTest_le_two j q.2.2
      _ = 4 := by norm_num
  calc
    (∫ p, (∫ x, u p x * (v x * trigonometricFiveTest i x)
          ∂normalizedIntervalMeasure) *
        (∫ y, u p y * (v y * trigonometricFiveTest j y)
          ∂normalizedIntervalMeasure) ∂ν) =
        ∫ p, ∫ q, T (p, q)
          ∂normalizedIntervalMeasure.prod normalizedIntervalMeasure ∂ν := by
            apply integral_congr_ae
            filter_upwards with p
            dsimp [T]
            rw [← integral_prod_mul]
    _ = ∫ q, ∫ p, T (p, q) ∂ν
          ∂normalizedIntervalMeasure.prod normalizedIntervalMeasure := integral_integral_swap hT
    _ = ∫ x, ∫ y, ∫ p, T (p, (x, y)) ∂ν
          ∂normalizedIntervalMeasure ∂normalizedIntervalMeasure :=
      integral_prod (fun q ↦ ∫ p, T (p, q) ∂ν) hT.integral_prod_right
    _ = ∫ x, ∫ y, K x y * (v x * trigonometricFiveTest i x) *
          (v y * trigonometricFiveTest j y) ∂normalizedIntervalMeasure
        ∂normalizedIntervalMeasure := by
          apply integral_congr_ae
          filter_upwards with x
          apply integral_congr_ae
          filter_upwards with y
          rw [show (fun p ↦ T (p, (x, y))) = fun p ↦
              u p x * u p y * ((v x * trigonometricFiveTest i x) *
                (v y * trigonometricFiveTest j y)) by
                funext p
                dsimp [T]
                ring]
          rw [integral_mul_const, hcov]
          ring

private theorem inner_weightedFiveTest_frozenHiddenTaylorSineFeature_eq_integral
    {n r M : ℕ}
    (e : (Finset.univ \ initializationOuterFeatureCoordinates n r :
      Finset (InitializationCoordinate n r)) → ℝ)
    (v : ℝ → ℝ) (hv : Continuous v) (k : Fin n)
    (p : ℝ × (Fin r → ℝ)) (i : Fin 5) :
    inner ℝ (weightedTrigonometricFiveTestL2 v hv i)
        (outerFeatureMatrixFiberFrozenHiddenTaylorSineFeatureL2 M e k p) =
      ∫ x, Real.sin
          (outerFeatureMatrixFiberFrozenHiddenTaylorPhase M e k p ((x + 1) / 2)) *
        (v x * trigonometricFiveTest i x) ∂normalizedIntervalMeasure := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [weightedTrigonometricFiveTestL2_coeFn_ae v hv i,
    outerFeatureMatrixFiberFrozenHiddenTaylorSineFeatureL2_coeFn_ae_eq_phase e k p] with
      x htest hfeature
  rw [htest, hfeature]
  simp only [RCLike.inner_apply, conj_trivial]
  unfold weightedTrigonometricFiveTest
  ring

private theorem integral_outerFeatureRowPair_inner_weightedFiveTest_mul_eq_kernel
    {n r : ℕ} (M : ℕ)
    (e : (Finset.univ \ initializationOuterFeatureCoordinates n r :
      Finset (InitializationCoordinate n r)) → ℝ)
    (v : ℝ → ℝ) (hv : Continuous v)
    (hunit : ∀ x ∈ Set.Icc (-1 : ℝ) 1, |v x| ≤ 1)
    (k : Fin n) (i j : Fin 5) :
    (∫ p, inner ℝ (weightedTrigonometricFiveTestL2 v hv i)
          (outerFeatureMatrixFiberFrozenHiddenTaylorSineFeatureL2 M e k p) *
        inner ℝ (weightedTrigonometricFiveTestL2 v hv j)
          (outerFeatureMatrixFiberFrozenHiddenTaylorSineFeatureL2 M e k p)
      ∂((initializationProbabilitySpace n r :
        Measure (InitializationCoordinate n r → ℝ)).map
          (initializationOuterFeatureRowPair n r k))) =
      ∫ x, ∫ y, outerFeatureMatrixFiberFrozenHiddenTaylorGaussianChordKernel M e x y *
        (v x * trigonometricFiveTest i x) * (v y * trigonometricFiveTest j y)
        ∂normalizedIntervalMeasure ∂normalizedIntervalMeasure := by
  let ν : Measure (ℝ × (Fin r → ℝ)) :=
    (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).map
      (initializationOuterFeatureRowPair n r k)
  let _ : IsProbabilityMeasure ν := by
    dsimp [ν]
    exact Measure.isProbabilityMeasure_map
      ((measurable_pi_apply _).prodMk
        (measurable_pi_lambda _ fun _ ↦ measurable_pi_apply _)).aemeasurable
  simp_rw [inner_weightedFiveTest_frozenHiddenTaylorSineFeature_eq_integral e v hv k]
  exact integral_rowSourceWeightedFiveTestCoefficient_mul_eq_kernel ν
    (fun p x ↦ Real.sin
      (outerFeatureMatrixFiberFrozenHiddenTaylorPhase M e k p ((x + 1) / 2)))
    (outerFeatureMatrixFiberFrozenHiddenTaylorGaussianChordKernel M e)
    (measurable_frozenHiddenTaylorSinePhase_on_row_source_weighted e k)
    (fun p x ↦ Real.abs_sin_le_one _)
    (fun x y ↦ by simpa only using
      integral_outerFeatureRowPair_frozenHiddenTaylorSine_covariance_eq_gaussianChord M e k x y)
    v hv hunit i j

theorem integrable_sineQuadraticRowSum_of_norm_le
    {n r M : ℕ}
    (e : (Finset.univ \ initializationOuterFeatureCoordinates n r :
      Finset (InitializationCoordinate n r)) → ℝ)
    (f : Lp ℝ 2 normalizedIntervalMeasure) {B : ℝ} (hB : 0 ≤ B) (hf : ‖f‖ ≤ B) :
    Integrable (fun rows ↦
      outerFeatureMatrixFiberFrozenHiddenTaylorSineQuadraticRowSum M e f rows)
      (outerFeatureMatrixFiberRowMeasure n r) := by
  let _ : ∀ k : Fin n, IsProbabilityMeasure
      ((initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).map
        (initializationOuterFeatureRowPair n r k)) := fun k ↦
    Measure.isProbabilityMeasure_map
      ((measurable_pi_apply _).prodMk
        (measurable_pi_lambda _ fun _ ↦ measurable_pi_apply _)).aemeasurable
  let _ : IsFiniteMeasure (outerFeatureMatrixFiberRowMeasure n r) := by
    unfold outerFeatureMatrixFiberRowMeasure
    infer_instance
  have hterm (k : Fin n) : Integrable (fun rows ↦
      outerFeatureMatrixFiberFrozenHiddenTaylorSineQuadraticSummand M e f k (rows k))
      (outerFeatureMatrixFiberRowMeasure n r) := by
    refine Integrable.of_bound
      ((measurable_outerFeatureMatrixFiberFrozenHiddenTaylorSineQuadraticSummand e f k).comp
        (measurable_pi_apply k)).aestronglyMeasurable
      (|0| + |(n : ℝ)⁻¹ * B ^ 2|) ?_
    filter_upwards with rows
    rw [Real.norm_eq_abs]
    apply abs_le.2
    have hmem := outerFeatureMatrixFiberFrozenHiddenTaylorSineQuadraticSummand_mem_Icc
      (M := M) e f hB hf k (rows k)
    constructor <;> linarith [neg_abs_le (0 : ℝ), le_abs_self ((n : ℝ)⁻¹ * B ^ 2),
      abs_nonneg ((n : ℝ)⁻¹ * B ^ 2), hmem.1, hmem.2]
  unfold outerFeatureMatrixFiberFrozenHiddenTaylorSineQuadraticRowSum
  exact integrable_finsetSum Finset.univ fun k _ ↦ hterm k

/-- The weighted-test frozen sine fibre mean is the corresponding weighted
Gaussian-chord double integral. -/
theorem outerFeatureMatrixFiberFrozenHiddenTaylorSineBilinearMean_eq_weightedKernel
    {n r : ℕ} (hn : n ≠ 0) (M : ℕ)
    (e : (Finset.univ \ initializationOuterFeatureCoordinates n r :
      Finset (InitializationCoordinate n r)) → ℝ)
    (v : ℝ → ℝ) (hv : Continuous v)
    (hunit : ∀ x ∈ Set.Icc (-1 : ℝ) 1, |v x| ≤ 1) (i j : Fin 5) :
    outerFeatureMatrixFiberFrozenHiddenTaylorSineBilinearMean M e
        (weightedTrigonometricFiveTestL2 v hv i)
        (weightedTrigonometricFiveTestL2 v hv j) =
      ∫ x, ∫ y, outerFeatureMatrixFiberFrozenHiddenTaylorGaussianChordKernel M e x y *
        (v x * trigonometricFiveTest i x) * (v y * trigonometricFiveTest j y)
        ∂normalizedIntervalMeasure ∂normalizedIntervalMeasure := by
  let fi := weightedTrigonometricFiveTestL2 v hv i
  let fj := weightedTrigonometricFiveTestL2 v hv j
  have hfi : ‖fi‖ ≤ 2 := norm_weightedTrigonometricFiveTestL2_le_two_of_abs_le_one v hv hunit i
  have hfj : ‖fj‖ ≤ 2 := norm_weightedTrigonometricFiveTestL2_le_two_of_abs_le_one v hv hunit j
  have hplus : ‖fi + fj‖ ≤ 4 := (norm_add_le fi fj).trans (by linarith)
  have hminus : ‖fi - fj‖ ≤ 4 := (norm_sub_le fi fj).trans (by linarith)
  have hsumplus := integrable_sineQuadraticRowSum_of_norm_le
    (M := M) e (fi + fj) (by norm_num) hplus
  have hsumminus := integrable_sineQuadraticRowSum_of_norm_le
    (M := M) e (fi - fj) (by norm_num) hminus
  have hpolarized :
      outerFeatureMatrixFiberFrozenHiddenTaylorSineBilinearMean M e fi fj =
        ∫ rows, ∑ k, (n : ℝ)⁻¹ *
          inner ℝ fi (outerFeatureMatrixFiberFrozenHiddenTaylorSineFeatureL2 M e k (rows k)) *
          inner ℝ fj (outerFeatureMatrixFiberFrozenHiddenTaylorSineFeatureL2 M e k (rows k))
        ∂outerFeatureMatrixFiberRowMeasure n r := by
    unfold outerFeatureMatrixFiberFrozenHiddenTaylorSineBilinearMean
      outerFeatureMatrixFiberFrozenHiddenTaylorSineQuadraticMean
    rw [← integral_sub hsumplus hsumminus, ← integral_div]
    apply integral_congr_ae
    filter_upwards with rows
    unfold outerFeatureMatrixFiberFrozenHiddenTaylorSineQuadraticRowSum
      outerFeatureMatrixFiberFrozenHiddenTaylorSineQuadraticSummand
    rw [← Finset.sum_sub_distrib, Finset.sum_div]
    apply Finset.sum_congr rfl
    intro k _
    rw [inner_add_left, inner_sub_left]
    ring
  rw [hpolarized]
  exact integral_normalizedFiveRowProduct_eq_rowMean hn
    (fun k p q ↦ inner ℝ
      (weightedTrigonometricFiveTestL2 v hv q)
      (outerFeatureMatrixFiberFrozenHiddenTaylorSineFeatureL2 M e k p))
    (fun q s ↦ ∫ x, ∫ y,
      outerFeatureMatrixFiberFrozenHiddenTaylorGaussianChordKernel M e x y *
        (v x * trigonometricFiveTest q x) * (v y * trigonometricFiveTest s y)
      ∂normalizedIntervalMeasure ∂normalizedIntervalMeasure)
    (fun k q ↦ (continuous_const.inner
      (continuous_outerFeatureMatrixFiberFrozenHiddenTaylorSineFeatureL2 e k)).measurable)
    (B := 2) (by norm_num)
    (fun k p q ↦ by
      calc
        |inner ℝ (weightedTrigonometricFiveTestL2 v hv q)
            (outerFeatureMatrixFiberFrozenHiddenTaylorSineFeatureL2 M e k p)| ≤
            ‖weightedTrigonometricFiveTestL2 v hv q‖ *
              ‖outerFeatureMatrixFiberFrozenHiddenTaylorSineFeatureL2 M e k p‖ :=
          abs_real_inner_le_norm _ _
        _ ≤ 2 * 1 := by
          gcongr
          · exact norm_weightedTrigonometricFiveTestL2_le_two_of_abs_le_one v hv hunit q
          · exact outerFeatureMatrixFiberFrozenHiddenTaylorSineFeatureL2_norm_le_one e k p
        _ = 2 := by norm_num)
    (fun k q s ↦
      integral_outerFeatureRowPair_inner_weightedFiveTest_mul_eq_kernel
        M e v hv hunit k q s) i j

private theorem integrable_weightedKernel
    (K : ℝ → ℝ → ℝ) (hK : Measurable (fun p : ℝ × ℝ ↦ K p.1 p.2))
    {C : ℝ} (hC : 0 ≤ C) (hbound : ∀ x y, |K x y| ≤ C)
    (v : ℝ → ℝ) (hv : Continuous v)
    (hunit : ∀ x ∈ Set.Icc (-1 : ℝ) 1, |v x| ≤ 1) (i j : Fin 5) :
    Integrable (fun p : ℝ × ℝ ↦
      K p.1 p.2 * (v p.1 * trigonometricFiveTest i p.1) *
        (v p.2 * trigonometricFiveTest j p.2))
      (normalizedIntervalMeasure.prod normalizedIntervalMeasure) := by
  have hmeas : Measurable (fun p : ℝ × ℝ ↦
      K p.1 p.2 * (v p.1 * trigonometricFiveTest i p.1) *
        (v p.2 * trigonometricFiveTest j p.2)) :=
    (hK.mul ((hv.measurable.comp measurable_fst).mul
      ((continuous_trigonometricFiveTest i).measurable.comp measurable_fst))).mul
      ((hv.measurable.comp measurable_snd).mul
        ((continuous_trigonometricFiveTest j).measurable.comp measurable_snd))
  refine Integrable.of_bound hmeas.aestronglyMeasurable (4 * C) ?_
  have hIcc : ∀ᵐ x ∂normalizedIntervalMeasure, x ∈ Set.Icc (-1 : ℝ) 1 := by
    rw [normalizedIntervalMeasure]
    exact Measure.ae_smul_measure (ae_restrict_mem measurableSet_Icc) (1 / 2 : ENNReal)
  have hpair := ae_normalizedIntervalMeasure_prod_mem_sourceIcc
  filter_upwards [hpair] with p hp
  simp only [Real.norm_eq_abs, abs_mul]
  calc
    |K p.1 p.2| * (|v p.1| * |trigonometricFiveTest i p.1|) *
        (|v p.2| * |trigonometricFiveTest j p.2|) ≤ C * (1 * 2) * (1 * 2) := by
      gcongr
      · exact hbound p.1 p.2
      · exact hunit p.1 hp.1
      · exact abs_trigonometricFiveTest_le_two i p.1
      · exact hunit p.2 hp.2
      · exact abs_trigonometricFiveTest_le_two j p.2
    _ = 4 * C := by ring

/-- A uniform frozen/reference kernel approximation transfers to the weighted
five-test fibre mean with constant four. -/
theorem abs_frozenHiddenTaylorSineWeightedBilinearMean_sub_reference_le
    {n r : ℕ} (hn : n ≠ 0) (M : ℕ)
    (e : (Finset.univ \ initializationOuterFeatureCoordinates n r :
      Finset (InitializationCoordinate n r)) → ℝ)
    (v : C(Set.Icc (-1 : ℝ) 1, ℝ)) (hv : ‖v‖ ≤ 1) (i j : Fin 5)
    {epsilon : ℝ} (hepsilon : 0 ≤ epsilon)
    (happrox : ∀ x ∈ Set.Icc (-1 : ℝ) 1, ∀ y ∈ Set.Icc (-1 : ℝ) 1,
      |outerFeatureMatrixFiberFrozenHiddenTaylorGaussianChordKernel M e x y -
        initializationOuterFeatureMatrixFiberGaussianChordReferenceKernel n r x y| ≤ epsilon) :
    |outerFeatureMatrixFiberFrozenHiddenTaylorSineBilinearMean M e
        (weightedTrigonometricFiveTestL2
          (uniformSineFeatureCompactDensityExtension v)
          (continuous_uniformSineFeatureCompactDensityExtension v) i)
        (weightedTrigonometricFiveTestL2
          (uniformSineFeatureCompactDensityExtension v)
          (continuous_uniformSineFeatureCompactDensityExtension v) j) -
      initializationGaussianChordReferenceWeightedFiveTestMatrix n r v i j| ≤
        4 * epsilon := by
  let w := uniformSineFeatureCompactDensityExtension v
  have hw : Continuous w := continuous_uniformSineFeatureCompactDensityExtension v
  have hwunit : ∀ x ∈ Set.Icc (-1 : ℝ) 1, |w x| ≤ 1 := by
    intro x _hx
    exact (abs_uniformSineFeatureCompactDensityExtension_le_norm v x).trans hv
  have hfrozen := integrable_weightedKernel
    (outerFeatureMatrixFiberFrozenHiddenTaylorGaussianChordKernel M e)
    (measurable_outerFeatureMatrixFiberFrozenHiddenTaylorGaussianChordKernel_source M e)
    (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (fun x y ↦ by
      rw [abs_of_nonneg
        (outerFeatureMatrixFiberFrozenHiddenTaylorGaussianChordKernel_nonneg M e x y)]
      exact outerFeatureMatrixFiberFrozenHiddenTaylorGaussianChordKernel_le_half M e x y)
    w hw hwunit i j
  have href := integrable_weightedKernel
    (initializationOuterFeatureMatrixFiberGaussianChordReferenceKernel n r)
    (measurable_initializationOuterFeatureMatrixFiberGaussianChordReferenceKernel n r)
    (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (fun x y ↦ by
      rw [abs_of_nonneg
        (initializationOuterFeatureMatrixFiberGaussianChordReferenceKernel_nonneg n r x y)]
      exact initializationOuterFeatureMatrixFiberGaussianChordReferenceKernel_le_half n r x y)
    w hw hwunit i j
  rw [outerFeatureMatrixFiberFrozenHiddenTaylorSineBilinearMean_eq_weightedKernel
    hn M e w hw hwunit i j]
  rw [initializationGaussianChordReferenceWeightedFiveTestMatrix]
  change |(∫ x, ∫ y,
      outerFeatureMatrixFiberFrozenHiddenTaylorGaussianChordKernel M e x y *
        (w x * trigonometricFiveTest i x) * (w y * trigonometricFiveTest j y)
      ∂normalizedIntervalMeasure ∂normalizedIntervalMeasure) -
    ∫ p : ℝ × ℝ,
      initializationOuterFeatureMatrixFiberGaussianChordReferenceKernel n r p.1 p.2 *
        (w p.1 * trigonometricFiveTest i p.1) *
        (w p.2 * trigonometricFiveTest j p.2)
      ∂normalizedIntervalMeasure.prod normalizedIntervalMeasure| ≤ 4 * epsilon
  rw [← integral_prod _ hfrozen]
  change |(∫ p : ℝ × ℝ,
      outerFeatureMatrixFiberFrozenHiddenTaylorGaussianChordKernel M e p.1 p.2 *
        (w p.1 * trigonometricFiveTest i p.1) *
        (w p.2 * trigonometricFiveTest j p.2)
      ∂normalizedIntervalMeasure.prod normalizedIntervalMeasure) -
    ∫ p : ℝ × ℝ,
      initializationOuterFeatureMatrixFiberGaussianChordReferenceKernel n r p.1 p.2 *
        (w p.1 * trigonometricFiveTest i p.1) *
        (w p.2 * trigonometricFiveTest j p.2)
      ∂normalizedIntervalMeasure.prod normalizedIntervalMeasure| ≤ 4 * epsilon
  rw [← integral_sub hfrozen href]
  calc
    |∫ p : ℝ × ℝ,
        outerFeatureMatrixFiberFrozenHiddenTaylorGaussianChordKernel M e p.1 p.2 *
            (w p.1 * trigonometricFiveTest i p.1) *
            (w p.2 * trigonometricFiveTest j p.2) -
          initializationOuterFeatureMatrixFiberGaussianChordReferenceKernel n r p.1 p.2 *
            (w p.1 * trigonometricFiveTest i p.1) *
            (w p.2 * trigonometricFiveTest j p.2)
        ∂normalizedIntervalMeasure.prod normalizedIntervalMeasure| ≤ 4 * epsilon := by
      have hIcc : ∀ᵐ x ∂normalizedIntervalMeasure, x ∈ Set.Icc (-1 : ℝ) 1 := by
        rw [normalizedIntervalMeasure]
        exact Measure.ae_smul_measure (ae_restrict_mem measurableSet_Icc) (1 / 2 : ENNReal)
      have hpair := ae_normalizedIntervalMeasure_prod_mem_sourceIcc
      rw [← Real.norm_eq_abs]
      calc
        ‖∫ p : ℝ × ℝ,
            outerFeatureMatrixFiberFrozenHiddenTaylorGaussianChordKernel M e p.1 p.2 *
                (w p.1 * trigonometricFiveTest i p.1) *
                (w p.2 * trigonometricFiveTest j p.2) -
              initializationOuterFeatureMatrixFiberGaussianChordReferenceKernel n r p.1 p.2 *
                (w p.1 * trigonometricFiveTest i p.1) *
                (w p.2 * trigonometricFiveTest j p.2)
            ∂normalizedIntervalMeasure.prod normalizedIntervalMeasure‖ ≤
            (4 * epsilon) *
              (normalizedIntervalMeasure.prod normalizedIntervalMeasure).real Set.univ :=
          norm_integral_le_of_norm_le_const (by
            filter_upwards [hpair] with p hp
            rw [Real.norm_eq_abs, show
              outerFeatureMatrixFiberFrozenHiddenTaylorGaussianChordKernel M e p.1 p.2 *
                    (w p.1 * trigonometricFiveTest i p.1) *
                    (w p.2 * trigonometricFiveTest j p.2) -
                  initializationOuterFeatureMatrixFiberGaussianChordReferenceKernel n r p.1 p.2 *
                    (w p.1 * trigonometricFiveTest i p.1) *
                    (w p.2 * trigonometricFiveTest j p.2) =
                (outerFeatureMatrixFiberFrozenHiddenTaylorGaussianChordKernel M e p.1 p.2 -
                  initializationOuterFeatureMatrixFiberGaussianChordReferenceKernel n r p.1 p.2) *
                    (w p.1 * trigonometricFiveTest i p.1) *
                    (w p.2 * trigonometricFiveTest j p.2) by ring]
            simp only [abs_mul]
            calc
              |outerFeatureMatrixFiberFrozenHiddenTaylorGaussianChordKernel M e p.1 p.2 -
                    initializationOuterFeatureMatrixFiberGaussianChordReferenceKernel n r p.1 p.2| *
                  (|w p.1| * |trigonometricFiveTest i p.1|) *
                  (|w p.2| * |trigonometricFiveTest j p.2|) ≤
                  epsilon * (1 * 2) * (1 * 2) := by
                    gcongr
                    · exact happrox p.1 hp.1 p.2 hp.2
                    · exact hwunit p.1 hp.1
                    · exact abs_trigonometricFiveTest_le_two i p.1
                    · exact hwunit p.2 hp.2
                    · exact abs_trigonometricFiveTest_le_two j p.2
              _ = 4 * epsilon := by ring)
        _ = 4 * epsilon := by simp [Measure.real]
    _ = 4 * epsilon := rfl

end

end MMNNTrain
