import MMNNTrain.Initialization.Fields.FrozenTaylor.InitializationFrozenHiddenTaylorFiberGaussianChordL2Bridge
import MMNNTrain.Initialization.Fields.FrozenTaylor.InitializationFrozenHiddenTaylorCoefficientMeasurable
import Mathlib.MeasureTheory.Function.SpecialFunctions.Inner

/-!
The literal five-test population formulas for the frozen-Taylor Gaussian chord
kernel.

This is the source-Fubini bridge between the row-local `L²` features used by
the fibre Hoeffding estimates and the explicit Gaussian chord kernel.  It is
deliberately stated for the five fixed tests: that is the finite-dimensional
population input used by the small-ball route, and avoids introducing an
unneeded abstract integral-operator layer.
-/

namespace MMNNTrain

open MeasureTheory ProbabilityTheory

noncomputable section

/-- A bounded row/source feature with a known pointwise row covariance has the
corresponding two-source covariance formula for the five fixed tests. -/
theorem integral_rowSourceFiveTestCoefficient_mul_eq_kernel
    {α : Type*} [MeasurableSpace α] (ν : Measure α) [IsFiniteMeasure ν]
    (u : α → ℝ → ℝ) (K : ℝ → ℝ → ℝ)
    (hu : Measurable (fun q : α × ℝ ↦ u q.1 q.2))
    (hubound : ∀ p x, |u p x| ≤ 1)
    (hcov : ∀ x y, (∫ p, u p x * u p y ∂ν) = K x y)
    (i j : Fin 5) :
    (∫ p, (∫ x, u p x * trigonometricFiveTest i x ∂normalizedIntervalMeasure) *
      (∫ y, u p y * trigonometricFiveTest j y ∂normalizedIntervalMeasure) ∂ν) =
      ∫ x, ∫ y, K x y * trigonometricFiveTest i x * trigonometricFiveTest j y
        ∂normalizedIntervalMeasure
      ∂normalizedIntervalMeasure := by
  let _ : IsFiniteMeasure normalizedIntervalMeasure := ⟨by
    rw [normalizedIntervalMeasure_univ]
    norm_num⟩
  let T : α × (ℝ × ℝ) → ℝ := fun q ↦
    (u q.1 q.2.1 * trigonometricFiveTest i q.2.1) *
      (u q.1 q.2.2 * trigonometricFiveTest j q.2.2)
  have hleft : Measurable (fun q : α × (ℝ × ℝ) ↦ u q.1 q.2.1) :=
    hu.comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd))
  have hright : Measurable (fun q : α × (ℝ × ℝ) ↦ u q.1 q.2.2) :=
    hu.comp (measurable_fst.prodMk (measurable_snd.comp measurable_snd))
  have hTmeas : Measurable T := by
    exact (hleft.mul ((continuous_trigonometricFiveTest i).measurable.comp
      (measurable_fst.comp measurable_snd))).mul
      (hright.mul ((continuous_trigonometricFiveTest j).measurable.comp
        (measurable_snd.comp measurable_snd)))
  have hT : Integrable T (ν.prod (normalizedIntervalMeasure.prod normalizedIntervalMeasure)) := by
    refine Integrable.of_bound hTmeas.aestronglyMeasurable 4 ?_
    filter_upwards with q
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul]
    have hleftbound : |u q.1 q.2.1| * |trigonometricFiveTest i q.2.1| ≤ 2 := by
      calc
        |u q.1 q.2.1| * |trigonometricFiveTest i q.2.1| ≤ 1 * 2 := by
          gcongr
          · exact hubound q.1 q.2.1
          · exact abs_trigonometricFiveTest_le_two i q.2.1
        _ = 2 := by norm_num
    have hrightbound : |u q.1 q.2.2| * |trigonometricFiveTest j q.2.2| ≤ 2 := by
      calc
        |u q.1 q.2.2| * |trigonometricFiveTest j q.2.2| ≤ 1 * 2 := by
          gcongr
          · exact hubound q.1 q.2.2
          · exact abs_trigonometricFiveTest_le_two j q.2.2
        _ = 2 := by norm_num
    calc
      |u q.1 q.2.1| * |trigonometricFiveTest i q.2.1| *
          (|u q.1 q.2.2| * |trigonometricFiveTest j q.2.2|) ≤ 2 * 2 :=
        mul_le_mul hleftbound hrightbound (mul_nonneg (abs_nonneg _) (abs_nonneg _))
          (by norm_num)
      _ = 4 := by norm_num
  calc
    (∫ p, (∫ x, u p x * trigonometricFiveTest i x ∂normalizedIntervalMeasure) *
        (∫ y, u p y * trigonometricFiveTest j y ∂normalizedIntervalMeasure) ∂ν) =
        ∫ p, ∫ q, T (p, q) ∂normalizedIntervalMeasure.prod normalizedIntervalMeasure ∂ν := by
          apply integral_congr_ae
          filter_upwards with p
          dsimp [T]
          rw [← integral_prod_mul]
    _ = ∫ q, ∫ p, T (p, q) ∂ν ∂normalizedIntervalMeasure.prod normalizedIntervalMeasure :=
      integral_integral_swap hT
    _ = ∫ x, ∫ y, ∫ p, T (p, (x, y)) ∂ν ∂normalizedIntervalMeasure
        ∂normalizedIntervalMeasure :=
      integral_prod (fun q ↦ ∫ p, T (p, q) ∂ν) hT.integral_prod_right
    _ = ∫ x, ∫ y, K x y * trigonometricFiveTest i x * trigonometricFiveTest j y
        ∂normalizedIntervalMeasure
      ∂normalizedIntervalMeasure := by
        apply integral_congr_ae
        filter_upwards with x
        apply integral_congr_ae
        filter_upwards with y
        rw [show (fun p ↦ T (p, (x, y))) =
            (fun p ↦ u p x * u p y *
              (trigonometricFiveTest i x * trigonometricFiveTest j y)) by
              funext p
              dsimp [T]
              ring]
        rw [integral_mul_const, hcov]
        ring

/-- Averaging independent row-local five-test products over all rows cancels
the width normalization when every row has the same one-row mean. -/
theorem integral_normalizedFiveRowProduct_eq_rowMean
    {n r : ℕ} (hn : n ≠ 0)
    (c : Fin n → (ℝ × (Fin r → ℝ)) → Fin 5 → ℝ) (K : Fin 5 → Fin 5 → ℝ)
    (hmeas : ∀ k i, Measurable (fun p ↦ c k p i))
    {B : ℝ} (hB : 0 ≤ B) (hbound : ∀ k p i, |c k p i| ≤ B)
    (hrow : ∀ k i j,
      (∫ p, c k p i * c k p j
        ∂((initializationProbabilitySpace n r :
          Measure (InitializationCoordinate n r → ℝ)).map
            (initializationOuterFeatureRowPair n r k))) = K i j)
    (i j : Fin 5) :
    (∫ rows, ∑ k, (n : ℝ)⁻¹ * c k (rows k) i * c k (rows k) j
      ∂outerFeatureMatrixFiberRowMeasure n r) = K i j := by
  let μ : Fin n → Measure (ℝ × (Fin r → ℝ)) := fun k ↦
    (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).map
      (initializationOuterFeatureRowPair n r k)
  let _ : ∀ k, IsProbabilityMeasure (μ k) := fun k ↦ by
    dsimp [μ]
    exact Measure.isProbabilityMeasure_map
      ((measurable_pi_apply _).prodMk
        (measurable_pi_lambda _ fun _ ↦ measurable_pi_apply _)).aemeasurable
  let _ : IsFiniteMeasure (Measure.pi μ) := by infer_instance
  have hintegrable (k : Fin n) :
      Integrable (fun rows ↦ (n : ℝ)⁻¹ * c k (rows k) i * c k (rows k) j)
        (Measure.pi μ) := by
    refine Integrable.of_bound
      ((measurable_const.mul ((hmeas k i).comp (measurable_pi_apply k))).mul
        ((hmeas k j).comp (measurable_pi_apply k))).aestronglyMeasurable
      (|(n : ℝ)⁻¹| * B * B) ?_
    filter_upwards with rows
    rw [Real.norm_eq_abs, abs_mul, abs_mul]
    calc
      |(n : ℝ)⁻¹| * |c k (rows k) i| * |c k (rows k) j| ≤ |(n : ℝ)⁻¹| * B * B := by
        gcongr
        · exact hbound k (rows k) i
        · exact hbound k (rows k) j
      _ = |(n : ℝ)⁻¹| * B * B := rfl
  have hrow' (k : Fin n) :
      (∫ rows, (n : ℝ)⁻¹ * c k (rows k) i * c k (rows k) j ∂Measure.pi μ) =
        (n : ℝ)⁻¹ * K i j := by
    calc
      (∫ rows, (n : ℝ)⁻¹ * c k (rows k) i * c k (rows k) j ∂Measure.pi μ) =
          (n : ℝ)⁻¹ * ∫ rows, c k (rows k) i * c k (rows k) j ∂Measure.pi μ := by
            rw [show (fun rows : Fin n → ℝ × (Fin r → ℝ) ↦
              (n : ℝ)⁻¹ * c k (rows k) i * c k (rows k) j) =
                (fun rows ↦ (n : ℝ)⁻¹ * (c k (rows k) i * c k (rows k) j)) by
              funext rows
              ring]
            rw [integral_const_mul]
      _ = (n : ℝ)⁻¹ * ∫ p, c k p i * c k p j ∂μ k := by
            have hcomp :
                (∫ rows, c k (rows k) i * c k (rows k) j ∂Measure.pi μ) =
                  ∫ p, c k p i * c k p j ∂μ k := by
              exact integral_comp_eval (μ := μ) (i := k)
                (f := fun p ↦ c k p i * c k p j)
                (((hmeas k i).mul (hmeas k j)).aestronglyMeasurable)
            rw [hcomp]
      _ = (n : ℝ)⁻¹ * K i j := by
            rw [show (∫ p, c k p i * c k p j ∂μ k) = K i j by
              change (∫ p, c k p i * c k p j
                ∂((initializationProbabilitySpace n r :
                  Measure (InitializationCoordinate n r → ℝ)).map
                    (initializationOuterFeatureRowPair n r k))) = K i j
              exact hrow k i j]
  change (∫ rows, ∑ k, (n : ℝ)⁻¹ * c k (rows k) i * c k (rows k) j
    ∂Measure.pi μ) = K i j
  rw [integral_finsetSum Finset.univ (fun k _ ↦ hintegrable k)]
  calc
    (∑ k, ∫ rows, (n : ℝ)⁻¹ * c k (rows k) i * c k (rows k) j
      ∂Measure.pi μ) = ∑ _k : Fin n, (n : ℝ)⁻¹ * K i j := by
        apply Finset.sum_congr rfl
        intro k _
        exact hrow' k
    _ = (n : ℝ) * ((n : ℝ)⁻¹ * K i j) := by simp
    _ = K i j := by
      have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast hn
      calc
        (n : ℝ) * ((n : ℝ)⁻¹ * K i j) =
            ((n : ℝ) * (n : ℝ)⁻¹) * K i j := by ring
        _ = K i j := by rw [mul_inv_cancel₀ hnR, one_mul]

/-- A uniform source-square error between two integrable kernels transfers to
their weighted five-test double integrals with the elementary factor four. -/
theorem abs_trigonometricFiveKernel_doubleIntegral_sub_le_of_uniform
    (K L : ℝ → ℝ → ℝ) (i j : Fin 5)
    (hK : Integrable (fun p : ℝ × ℝ ↦ K p.1 p.2 *
      trigonometricFiveTest i p.1 * trigonometricFiveTest j p.2)
      (normalizedIntervalMeasure.prod normalizedIntervalMeasure))
    (hL : Integrable (fun p : ℝ × ℝ ↦ L p.1 p.2 *
      trigonometricFiveTest i p.1 * trigonometricFiveTest j p.2)
      (normalizedIntervalMeasure.prod normalizedIntervalMeasure))
    {epsilon : ℝ} (hepsilon : 0 ≤ epsilon)
    (happrox : ∀ x ∈ Set.Icc (-1 : ℝ) 1, ∀ y ∈ Set.Icc (-1 : ℝ) 1,
      |K x y - L x y| ≤ epsilon) :
    |(∫ x, ∫ y, K x y * trigonometricFiveTest i x * trigonometricFiveTest j y
        ∂normalizedIntervalMeasure ∂normalizedIntervalMeasure) -
      ∫ x, ∫ y, L x y * trigonometricFiveTest i x * trigonometricFiveTest j y
        ∂normalizedIntervalMeasure ∂normalizedIntervalMeasure| ≤ 4 * epsilon := by
  have hIcc : ∀ᵐ x ∂normalizedIntervalMeasure, x ∈ Set.Icc (-1 : ℝ) 1 := by
    rw [normalizedIntervalMeasure]
    exact Measure.ae_smul_measure (ae_restrict_mem measurableSet_Icc) (1 / 2 : ENNReal)
  rw [← integral_integral_sub hK hL]
  apply abs_integral_normalizedIntervalMeasure_le_of_ae_abs_le
  filter_upwards [hIcc] with x hx
  apply abs_integral_normalizedIntervalMeasure_le_of_ae_abs_le
  filter_upwards [hIcc] with y hy
  have hfactor :
      K x y * trigonometricFiveTest i x * trigonometricFiveTest j y -
          L x y * trigonometricFiveTest i x * trigonometricFiveTest j y =
        (K x y - L x y) * trigonometricFiveTest i x * trigonometricFiveTest j y := by
    ring
  rw [hfactor, abs_mul, abs_mul]
  calc
    |K x y - L x y| * |trigonometricFiveTest i x| * |trigonometricFiveTest j y| ≤
        epsilon * 2 * 2 := by
      gcongr
      · exact happrox x hx y hy
      · exact abs_trigonometricFiveTest_le_two i x
      · exact abs_trigonometricFiveTest_le_two j y
    _ = 4 * epsilon := by ring

/-- The source coefficient of a literal frozen sine row against a fixed five
test, written using its explicit affine phase representative. -/
def outerFeatureMatrixFiberFrozenHiddenTaylorSineFiveTestCoefficient {n r : ℕ}
    (M : ℕ)
    (e : (Finset.univ \ initializationOuterFeatureCoordinates n r :
      Finset (InitializationCoordinate n r)) → ℝ)
    (k : Fin n) (p : ℝ × (Fin r → ℝ)) (i : Fin 5) : ℝ :=
  ∫ x, Real.sin (outerFeatureMatrixFiberFrozenHiddenTaylorPhase M e k p ((x + 1) / 2)) *
    trigonometricFiveTest i x ∂normalizedIntervalMeasure

/-- The source coefficient of a literal frozen cosine row against a fixed
five test, written using its explicit affine phase representative. -/
def outerFeatureMatrixFiberFrozenHiddenTaylorCosineFiveTestCoefficient {n r : ℕ}
    (M : ℕ)
    (e : (Finset.univ \ initializationOuterFeatureCoordinates n r :
      Finset (InitializationCoordinate n r)) → ℝ)
    (k : Fin n) (p : ℝ × (Fin r → ℝ)) (i : Fin 5) : ℝ :=
  ∫ x, Real.cos (outerFeatureMatrixFiberFrozenHiddenTaylorPhase M e k p ((x + 1) / 2)) *
    trigonometricFiveTest i x ∂normalizedIntervalMeasure

/-- The literal frozen sine `L²` correlation with a five test is its explicit
source coefficient. -/
theorem inner_trigonometricFiveTestL2_frozenHiddenTaylorSineFeature_eq_coefficient
    {n r M : ℕ}
    (e : (Finset.univ \ initializationOuterFeatureCoordinates n r :
      Finset (InitializationCoordinate n r)) → ℝ)
    (k : Fin n) (p : ℝ × (Fin r → ℝ)) (i : Fin 5) :
    inner ℝ (trigonometricFiveTestL2 i)
        (outerFeatureMatrixFiberFrozenHiddenTaylorSineFeatureL2 M e k p) =
      outerFeatureMatrixFiberFrozenHiddenTaylorSineFiveTestCoefficient M e k p i := by
  rw [L2.inner_def]
  unfold outerFeatureMatrixFiberFrozenHiddenTaylorSineFiveTestCoefficient
  apply integral_congr_ae
  filter_upwards [trigonometricFiveTestL2_coeFn_ae i,
    outerFeatureMatrixFiberFrozenHiddenTaylorSineFeatureL2_coeFn_ae_eq_phase e k p] with
      x htest hfeature
  rw [htest, hfeature]
  simp only [RCLike.inner_apply, conj_trivial]

/-- The literal frozen cosine `L²` correlation with a five test is its
explicit source coefficient. -/
theorem inner_trigonometricFiveTestL2_frozenHiddenTaylorCosineFeature_eq_coefficient
    {n r M : ℕ}
    (e : (Finset.univ \ initializationOuterFeatureCoordinates n r :
      Finset (InitializationCoordinate n r)) → ℝ)
    (k : Fin n) (p : ℝ × (Fin r → ℝ)) (i : Fin 5) :
    inner ℝ (trigonometricFiveTestL2 i)
        (outerFeatureMatrixFiberFrozenHiddenTaylorCosineFeatureL2 M e k p) =
      outerFeatureMatrixFiberFrozenHiddenTaylorCosineFiveTestCoefficient M e k p i := by
  rw [L2.inner_def]
  unfold outerFeatureMatrixFiberFrozenHiddenTaylorCosineFiveTestCoefficient
  apply integral_congr_ae
  filter_upwards [trigonometricFiveTestL2_coeFn_ae i,
    outerFeatureMatrixFiberFrozenHiddenTaylorCosineFeatureL2_coeFn_ae_eq_phase e k p] with
      x htest hfeature
  rw [htest, hfeature]
  simp only [RCLike.inner_apply, conj_trivial]

theorem measurable_frozenHiddenTaylorSinePhase_on_row_source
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
    have hrescale : Continuous
        (fun q : (ℝ × (Fin r → ℝ)) × ℝ ↦ (q.2 + 1) / 2) := by
      fun_prop
    exact hrescale
  have hphase : Continuous (fun q : (ℝ × (Fin r → ℝ)) × ℝ ↦
      outerFeatureMatrixFiberFrozenHiddenTaylorPhase M e k q.1 ((q.2 + 1) / 2)) := by
    unfold outerFeatureMatrixFiberFrozenHiddenTaylorPhase
    apply Continuous.add
    · exact continuous_fst.comp continuous_fst
    · apply continuous_finsetSum
      intro i _
      exact ((continuous_apply i).comp (continuous_snd.comp continuous_fst)).mul (hpoly i)
  exact (Real.continuous_sin.comp hphase).measurable

private theorem measurable_frozenHiddenTaylorCosinePhase_on_row_source
    {n r M : ℕ}
    (e : (Finset.univ \ initializationOuterFeatureCoordinates n r :
      Finset (InitializationCoordinate n r)) → ℝ)
    (k : Fin n) :
    Measurable (fun q : (ℝ × (Fin r → ℝ)) × ℝ ↦
      Real.cos (outerFeatureMatrixFiberFrozenHiddenTaylorPhase M e k q.1 ((q.2 + 1) / 2))) := by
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
    have hrescale : Continuous
        (fun q : (ℝ × (Fin r → ℝ)) × ℝ ↦ (q.2 + 1) / 2) := by
      fun_prop
    exact hrescale
  have hphase : Continuous (fun q : (ℝ × (Fin r → ℝ)) × ℝ ↦
      outerFeatureMatrixFiberFrozenHiddenTaylorPhase M e k q.1 ((q.2 + 1) / 2)) := by
    unfold outerFeatureMatrixFiberFrozenHiddenTaylorPhase
    apply Continuous.add
    · exact continuous_fst.comp continuous_fst
    · apply continuous_finsetSum
      intro i _
      exact ((continuous_apply i).comp (continuous_snd.comp continuous_fst)).mul (hpoly i)
  exact (Real.continuous_cos.comp hphase).measurable

/-- One literal frozen sine row has the exact five-test source covariance
given by the frozen-Taylor Gaussian chord kernel. -/
theorem integral_outerFeatureRowPair_frozenHiddenTaylorSineFiveTestCoefficient_mul_eq_kernel
    {n r : ℕ}
    (M : ℕ)
    (e : (Finset.univ \ initializationOuterFeatureCoordinates n r :
      Finset (InitializationCoordinate n r)) → ℝ)
    (k : Fin n) (i j : Fin 5) :
    (∫ p, outerFeatureMatrixFiberFrozenHiddenTaylorSineFiveTestCoefficient M e k p i *
      outerFeatureMatrixFiberFrozenHiddenTaylorSineFiveTestCoefficient M e k p j
      ∂((initializationProbabilitySpace n r :
        Measure (InitializationCoordinate n r → ℝ)).map
          (initializationOuterFeatureRowPair n r k))) =
      ∫ x, ∫ y, outerFeatureMatrixFiberFrozenHiddenTaylorGaussianChordKernel M e x y *
        trigonometricFiveTest i x * trigonometricFiveTest j y ∂normalizedIntervalMeasure
      ∂normalizedIntervalMeasure := by
  let ν : Measure (ℝ × (Fin r → ℝ)) :=
    (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).map
      (initializationOuterFeatureRowPair n r k)
  let _ : IsProbabilityMeasure ν := by
    dsimp [ν]
    exact Measure.isProbabilityMeasure_map
      ((measurable_pi_apply _).prodMk
        (measurable_pi_lambda _ fun _ ↦ measurable_pi_apply _)).aemeasurable
  change (∫ p, outerFeatureMatrixFiberFrozenHiddenTaylorSineFiveTestCoefficient M e k p i *
    outerFeatureMatrixFiberFrozenHiddenTaylorSineFiveTestCoefficient M e k p j ∂ν) = _
  unfold outerFeatureMatrixFiberFrozenHiddenTaylorSineFiveTestCoefficient
  exact integral_rowSourceFiveTestCoefficient_mul_eq_kernel ν
    (fun p x ↦ Real.sin
      (outerFeatureMatrixFiberFrozenHiddenTaylorPhase M e k p ((x + 1) / 2)))
    (outerFeatureMatrixFiberFrozenHiddenTaylorGaussianChordKernel M e)
    (measurable_frozenHiddenTaylorSinePhase_on_row_source e k)
    (fun p x ↦ Real.abs_sin_le_one _)
    (fun x y ↦ by
      simpa only using
        integral_outerFeatureRowPair_frozenHiddenTaylorSine_covariance_eq_gaussianChord M e k x y)
    i j

/-- One literal frozen cosine row has the same exact five-test source
covariance kernel. -/
theorem integral_outerFeatureRowPair_frozenHiddenTaylorCosineFiveTestCoefficient_mul_eq_kernel
    {n r : ℕ}
    (M : ℕ)
    (e : (Finset.univ \ initializationOuterFeatureCoordinates n r :
      Finset (InitializationCoordinate n r)) → ℝ)
    (k : Fin n) (i j : Fin 5) :
    (∫ p, outerFeatureMatrixFiberFrozenHiddenTaylorCosineFiveTestCoefficient M e k p i *
      outerFeatureMatrixFiberFrozenHiddenTaylorCosineFiveTestCoefficient M e k p j
      ∂((initializationProbabilitySpace n r :
        Measure (InitializationCoordinate n r → ℝ)).map
          (initializationOuterFeatureRowPair n r k))) =
      ∫ x, ∫ y, outerFeatureMatrixFiberFrozenHiddenTaylorGaussianChordKernel M e x y *
        trigonometricFiveTest i x * trigonometricFiveTest j y ∂normalizedIntervalMeasure
      ∂normalizedIntervalMeasure := by
  let ν : Measure (ℝ × (Fin r → ℝ)) :=
    (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).map
      (initializationOuterFeatureRowPair n r k)
  let _ : IsProbabilityMeasure ν := by
    dsimp [ν]
    exact Measure.isProbabilityMeasure_map
      ((measurable_pi_apply _).prodMk
        (measurable_pi_lambda _ fun _ ↦ measurable_pi_apply _)).aemeasurable
  change (∫ p, outerFeatureMatrixFiberFrozenHiddenTaylorCosineFiveTestCoefficient M e k p i *
    outerFeatureMatrixFiberFrozenHiddenTaylorCosineFiveTestCoefficient M e k p j ∂ν) = _
  unfold outerFeatureMatrixFiberFrozenHiddenTaylorCosineFiveTestCoefficient
  exact integral_rowSourceFiveTestCoefficient_mul_eq_kernel ν
    (fun p x ↦ Real.cos
      (outerFeatureMatrixFiberFrozenHiddenTaylorPhase M e k p ((x + 1) / 2)))
    (outerFeatureMatrixFiberFrozenHiddenTaylorGaussianChordKernel M e)
    (measurable_frozenHiddenTaylorCosinePhase_on_row_source e k)
    (fun p x ↦ Real.abs_cos_le_one _)
    (fun x y ↦ by
      simpa only using
        integral_outerFeatureRowPair_frozenHiddenTaylorCosine_covariance_eq_gaussianChord M e k x y)
    i j

/-- The actual frozen sine-row `L²` correlations have the Gaussian-chord
five-test covariance formula. -/
theorem integral_outerFeatureRowPair_inner_frozenHiddenTaylorSineFeature_mul_eq_kernel
    {n r : ℕ}
    (M : ℕ)
    (e : (Finset.univ \ initializationOuterFeatureCoordinates n r :
      Finset (InitializationCoordinate n r)) → ℝ)
    (k : Fin n) (i j : Fin 5) :
    (∫ p, inner ℝ (trigonometricFiveTestL2 i)
        (outerFeatureMatrixFiberFrozenHiddenTaylorSineFeatureL2 M e k p) *
      inner ℝ (trigonometricFiveTestL2 j)
        (outerFeatureMatrixFiberFrozenHiddenTaylorSineFeatureL2 M e k p)
      ∂((initializationProbabilitySpace n r :
        Measure (InitializationCoordinate n r → ℝ)).map
          (initializationOuterFeatureRowPair n r k))) =
      ∫ x, ∫ y, outerFeatureMatrixFiberFrozenHiddenTaylorGaussianChordKernel M e x y *
        trigonometricFiveTest i x * trigonometricFiveTest j y ∂normalizedIntervalMeasure
      ∂normalizedIntervalMeasure := by
  simpa only [inner_trigonometricFiveTestL2_frozenHiddenTaylorSineFeature_eq_coefficient] using
    integral_outerFeatureRowPair_frozenHiddenTaylorSineFiveTestCoefficient_mul_eq_kernel M e k i j

/-- The actual frozen cosine-row `L²` correlations have the same
Gaussian-chord five-test covariance formula. -/
theorem integral_outerFeatureRowPair_inner_frozenHiddenTaylorCosineFeature_mul_eq_kernel
    {n r : ℕ}
    (M : ℕ)
    (e : (Finset.univ \ initializationOuterFeatureCoordinates n r :
      Finset (InitializationCoordinate n r)) → ℝ)
    (k : Fin n) (i j : Fin 5) :
    (∫ p, inner ℝ (trigonometricFiveTestL2 i)
        (outerFeatureMatrixFiberFrozenHiddenTaylorCosineFeatureL2 M e k p) *
      inner ℝ (trigonometricFiveTestL2 j)
        (outerFeatureMatrixFiberFrozenHiddenTaylorCosineFeatureL2 M e k p)
      ∂((initializationProbabilitySpace n r :
        Measure (InitializationCoordinate n r → ℝ)).map
          (initializationOuterFeatureRowPair n r k))) =
      ∫ x, ∫ y, outerFeatureMatrixFiberFrozenHiddenTaylorGaussianChordKernel M e x y *
        trigonometricFiveTest i x * trigonometricFiveTest j y ∂normalizedIntervalMeasure
      ∂normalizedIntervalMeasure := by
  simpa only [inner_trigonometricFiveTestL2_frozenHiddenTaylorCosineFeature_eq_coefficient] using
    integral_outerFeatureRowPair_frozenHiddenTaylorCosineFiveTestCoefficient_mul_eq_kernel M e k i j

/-- The normalized product-row population mean of literal frozen sine
five-test correlations. -/
def outerFeatureMatrixFiberFrozenHiddenTaylorSineFiveTestGramMean {n r : ℕ}
    (M : ℕ)
    (e : (Finset.univ \ initializationOuterFeatureCoordinates n r :
      Finset (InitializationCoordinate n r)) → ℝ)
    (i j : Fin 5) : ℝ :=
  ∫ rows, ∑ k, (n : ℝ)⁻¹ *
    inner ℝ (trigonometricFiveTestL2 i)
      (outerFeatureMatrixFiberFrozenHiddenTaylorSineFeatureL2 M e k (rows k)) *
    inner ℝ (trigonometricFiveTestL2 j)
      (outerFeatureMatrixFiberFrozenHiddenTaylorSineFeatureL2 M e k (rows k))
    ∂outerFeatureMatrixFiberRowMeasure n r

/-- The normalized product-row population mean of literal frozen cosine
five-test correlations. -/
def outerFeatureMatrixFiberFrozenHiddenTaylorCosineFiveTestGramMean {n r : ℕ}
    (M : ℕ)
    (e : (Finset.univ \ initializationOuterFeatureCoordinates n r :
      Finset (InitializationCoordinate n r)) → ℝ)
    (i j : Fin 5) : ℝ :=
  ∫ rows, ∑ k, (n : ℝ)⁻¹ *
    inner ℝ (trigonometricFiveTestL2 i)
      (outerFeatureMatrixFiberFrozenHiddenTaylorCosineFeatureL2 M e k (rows k)) *
    inner ℝ (trigonometricFiveTestL2 j)
      (outerFeatureMatrixFiberFrozenHiddenTaylorCosineFeatureL2 M e k (rows k))
    ∂outerFeatureMatrixFiberRowMeasure n r

private theorem norm_trigonometricFiveTestL2_eq_one (i : Fin 5) :
    ‖trigonometricFiveTestL2 i‖ = 1 := by
  simpa [trigonometricFiveTests] using orthonormal_trigonometricFiveTests.norm_eq_one i

private theorem abs_inner_trigonometricFiveTestL2_frozenHiddenTaylorSineFeature_le_one
    {n r M : ℕ}
    (e : (Finset.univ \ initializationOuterFeatureCoordinates n r :
      Finset (InitializationCoordinate n r)) → ℝ)
    (k : Fin n) (p : ℝ × (Fin r → ℝ)) (i : Fin 5) :
    |inner ℝ (trigonometricFiveTestL2 i)
      (outerFeatureMatrixFiberFrozenHiddenTaylorSineFeatureL2 M e k p)| ≤ 1 := by
  calc
    |inner ℝ (trigonometricFiveTestL2 i)
        (outerFeatureMatrixFiberFrozenHiddenTaylorSineFeatureL2 M e k p)| ≤
        ‖trigonometricFiveTestL2 i‖ *
          ‖outerFeatureMatrixFiberFrozenHiddenTaylorSineFeatureL2 M e k p‖ :=
      abs_real_inner_le_norm _ _
    _ ≤ 1 * 1 := by
      gcongr
      · rw [norm_trigonometricFiveTestL2_eq_one]
      · exact outerFeatureMatrixFiberFrozenHiddenTaylorSineFeatureL2_norm_le_one e k p
    _ = 1 := by norm_num

private theorem abs_inner_trigonometricFiveTestL2_frozenHiddenTaylorCosineFeature_le_one
    {n r M : ℕ}
    (e : (Finset.univ \ initializationOuterFeatureCoordinates n r :
      Finset (InitializationCoordinate n r)) → ℝ)
    (k : Fin n) (p : ℝ × (Fin r → ℝ)) (i : Fin 5) :
    |inner ℝ (trigonometricFiveTestL2 i)
      (outerFeatureMatrixFiberFrozenHiddenTaylorCosineFeatureL2 M e k p)| ≤ 1 := by
  calc
    |inner ℝ (trigonometricFiveTestL2 i)
        (outerFeatureMatrixFiberFrozenHiddenTaylorCosineFeatureL2 M e k p)| ≤
        ‖trigonometricFiveTestL2 i‖ *
          ‖outerFeatureMatrixFiberFrozenHiddenTaylorCosineFeatureL2 M e k p‖ :=
      abs_real_inner_le_norm _ _
    _ ≤ 1 * 1 := by
      gcongr
      · rw [norm_trigonometricFiveTestL2_eq_one]
      · exact outerFeatureMatrixFiberFrozenHiddenTaylorCosineFeatureL2_norm_le_one e k p
    _ = 1 := by norm_num

private theorem integrable_outerFeatureMatrixFiberFrozenHiddenTaylorSineQuadraticRowSum_of_norm_le
    {n r M : ℕ}
    (e : (Finset.univ \ initializationOuterFeatureCoordinates n r :
      Finset (InitializationCoordinate n r)) → ℝ)
    (f : Lp ℝ 2 normalizedIntervalMeasure) {B : ℝ} (hB : 0 ≤ B) (hf : ‖f‖ ≤ B) :
    Integrable (fun rows ↦ outerFeatureMatrixFiberFrozenHiddenTaylorSineQuadraticRowSum M e f rows)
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
  have hterm (k : Fin n) :
      Integrable (fun rows ↦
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

private theorem integrable_outerFeatureMatrixFiberFrozenHiddenTaylorCosineQuadraticRowSum_of_norm_le
    {n r M : ℕ}
    (e : (Finset.univ \ initializationOuterFeatureCoordinates n r :
      Finset (InitializationCoordinate n r)) → ℝ)
    (f : Lp ℝ 2 normalizedIntervalMeasure) {B : ℝ} (hB : 0 ≤ B) (hf : ‖f‖ ≤ B) :
    Integrable (fun rows ↦
      outerFeatureMatrixFiberFrozenHiddenTaylorCosineQuadraticRowSum M e f rows)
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
  have hterm (k : Fin n) :
      Integrable (fun rows ↦
        outerFeatureMatrixFiberFrozenHiddenTaylorCosineQuadraticSummand M e f k (rows k))
        (outerFeatureMatrixFiberRowMeasure n r) := by
    refine Integrable.of_bound
      ((measurable_outerFeatureMatrixFiberFrozenHiddenTaylorCosineQuadraticSummand e f k).comp
        (measurable_pi_apply k)).aestronglyMeasurable
      (|0| + |(n : ℝ)⁻¹ * B ^ 2|) ?_
    filter_upwards with rows
    rw [Real.norm_eq_abs]
    apply abs_le.2
    have hmem := outerFeatureMatrixFiberFrozenHiddenTaylorCosineQuadraticSummand_mem_Icc
      (M := M) e f hB hf k (rows k)
    constructor <;> linarith [neg_abs_le (0 : ℝ), le_abs_self ((n : ℝ)⁻¹ * B ^ 2),
      abs_nonneg ((n : ℝ)⁻¹ * B ^ 2), hmem.1, hmem.2]
  unfold outerFeatureMatrixFiberFrozenHiddenTaylorCosineQuadraticRowSum
  exact integrable_finsetSum Finset.univ fun k _ ↦ hterm k

/-- Polarization of the existing sine quadratic fibre means is exactly the
direct normalized five-test product-row mean. -/
theorem outerFeatureMatrixFiberFrozenHiddenTaylorSineBilinearMean_eq_fiveTestGramMean
    {n r M : ℕ}
    (e : (Finset.univ \ initializationOuterFeatureCoordinates n r :
      Finset (InitializationCoordinate n r)) → ℝ)
    (i j : Fin 5) :
    outerFeatureMatrixFiberFrozenHiddenTaylorSineBilinearMean M e
      (trigonometricFiveTestL2 i) (trigonometricFiveTestL2 j) =
      outerFeatureMatrixFiberFrozenHiddenTaylorSineFiveTestGramMean M e i j := by
  have hi : ‖trigonometricFiveTestL2 i‖ ≤ 1 := by
    rw [norm_trigonometricFiveTestL2_eq_one]
  have hj : ‖trigonometricFiveTestL2 j‖ ≤ 1 := by
    rw [norm_trigonometricFiveTestL2_eq_one]
  have hplus : ‖trigonometricFiveTestL2 i + trigonometricFiveTestL2 j‖ ≤ 2 := by
    calc
      ‖trigonometricFiveTestL2 i + trigonometricFiveTestL2 j‖ ≤
          ‖trigonometricFiveTestL2 i‖ + ‖trigonometricFiveTestL2 j‖ := norm_add_le _ _
      _ ≤ 1 + 1 := add_le_add hi hj
      _ = 2 := by norm_num
  have hminus : ‖trigonometricFiveTestL2 i - trigonometricFiveTestL2 j‖ ≤ 2 := by
    calc
      ‖trigonometricFiveTestL2 i - trigonometricFiveTestL2 j‖ ≤
          ‖trigonometricFiveTestL2 i‖ + ‖trigonometricFiveTestL2 j‖ := norm_sub_le _ _
      _ ≤ 1 + 1 := add_le_add hi hj
      _ = 2 := by norm_num
  have hsumplus :=
    integrable_outerFeatureMatrixFiberFrozenHiddenTaylorSineQuadraticRowSum_of_norm_le
      (M := M) e (trigonometricFiveTestL2 i + trigonometricFiveTestL2 j) (by norm_num) hplus
  have hsumminus :=
    integrable_outerFeatureMatrixFiberFrozenHiddenTaylorSineQuadraticRowSum_of_norm_le
      (M := M) e (trigonometricFiveTestL2 i - trigonometricFiveTestL2 j) (by norm_num) hminus
  unfold outerFeatureMatrixFiberFrozenHiddenTaylorSineBilinearMean
    outerFeatureMatrixFiberFrozenHiddenTaylorSineQuadraticMean
    outerFeatureMatrixFiberFrozenHiddenTaylorSineFiveTestGramMean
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

/-- Polarization of the existing cosine quadratic fibre means is exactly the
direct normalized five-test product-row mean. -/
theorem outerFeatureMatrixFiberFrozenHiddenTaylorCosineBilinearMean_eq_fiveTestGramMean
    {n r M : ℕ}
    (e : (Finset.univ \ initializationOuterFeatureCoordinates n r :
      Finset (InitializationCoordinate n r)) → ℝ)
    (i j : Fin 5) :
    outerFeatureMatrixFiberFrozenHiddenTaylorCosineBilinearMean M e
      (trigonometricFiveTestL2 i) (trigonometricFiveTestL2 j) =
      outerFeatureMatrixFiberFrozenHiddenTaylorCosineFiveTestGramMean M e i j := by
  have hi : ‖trigonometricFiveTestL2 i‖ ≤ 1 := by
    rw [norm_trigonometricFiveTestL2_eq_one]
  have hj : ‖trigonometricFiveTestL2 j‖ ≤ 1 := by
    rw [norm_trigonometricFiveTestL2_eq_one]
  have hplus : ‖trigonometricFiveTestL2 i + trigonometricFiveTestL2 j‖ ≤ 2 := by
    calc
      ‖trigonometricFiveTestL2 i + trigonometricFiveTestL2 j‖ ≤
          ‖trigonometricFiveTestL2 i‖ + ‖trigonometricFiveTestL2 j‖ := norm_add_le _ _
      _ ≤ 1 + 1 := add_le_add hi hj
      _ = 2 := by norm_num
  have hminus : ‖trigonometricFiveTestL2 i - trigonometricFiveTestL2 j‖ ≤ 2 := by
    calc
      ‖trigonometricFiveTestL2 i - trigonometricFiveTestL2 j‖ ≤
          ‖trigonometricFiveTestL2 i‖ + ‖trigonometricFiveTestL2 j‖ := norm_sub_le _ _
      _ ≤ 1 + 1 := add_le_add hi hj
      _ = 2 := by norm_num
  have hsumplus :=
    integrable_outerFeatureMatrixFiberFrozenHiddenTaylorCosineQuadraticRowSum_of_norm_le
      (M := M) e (trigonometricFiveTestL2 i + trigonometricFiveTestL2 j) (by norm_num) hplus
  have hsumminus :=
    integrable_outerFeatureMatrixFiberFrozenHiddenTaylorCosineQuadraticRowSum_of_norm_le
      (M := M) e (trigonometricFiveTestL2 i - trigonometricFiveTestL2 j) (by norm_num) hminus
  unfold outerFeatureMatrixFiberFrozenHiddenTaylorCosineBilinearMean
    outerFeatureMatrixFiberFrozenHiddenTaylorCosineQuadraticMean
    outerFeatureMatrixFiberFrozenHiddenTaylorCosineFiveTestGramMean
  rw [← integral_sub hsumplus hsumminus, ← integral_div]
  apply integral_congr_ae
  filter_upwards with rows
  unfold outerFeatureMatrixFiberFrozenHiddenTaylorCosineQuadraticRowSum
    outerFeatureMatrixFiberFrozenHiddenTaylorCosineQuadraticSummand
  rw [← Finset.sum_sub_distrib, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro k _
  rw [inner_add_left, inner_sub_left]
  ring

/-- The literal frozen sine five-test population Gram mean is exactly the
frozen Gaussian-chord source matrix. -/
theorem outerFeatureMatrixFiberFrozenHiddenTaylorSineFiveTestGramMean_eq_kernel
    {n r : ℕ} (hn : n ≠ 0)
    (M : ℕ)
    (e : (Finset.univ \ initializationOuterFeatureCoordinates n r :
      Finset (InitializationCoordinate n r)) → ℝ)
    (i j : Fin 5) :
    outerFeatureMatrixFiberFrozenHiddenTaylorSineFiveTestGramMean M e i j =
      ∫ x, ∫ y, outerFeatureMatrixFiberFrozenHiddenTaylorGaussianChordKernel M e x y *
        trigonometricFiveTest i x * trigonometricFiveTest j y ∂normalizedIntervalMeasure
      ∂normalizedIntervalMeasure := by
  unfold outerFeatureMatrixFiberFrozenHiddenTaylorSineFiveTestGramMean
  exact integral_normalizedFiveRowProduct_eq_rowMean hn
    (fun k p i ↦ inner ℝ (trigonometricFiveTestL2 i)
      (outerFeatureMatrixFiberFrozenHiddenTaylorSineFeatureL2 M e k p))
    (fun i j ↦ ∫ x, ∫ y, outerFeatureMatrixFiberFrozenHiddenTaylorGaussianChordKernel M e x y *
      trigonometricFiveTest i x * trigonometricFiveTest j y ∂normalizedIntervalMeasure
      ∂normalizedIntervalMeasure)
    (fun k i ↦ (continuous_const.inner
      (continuous_outerFeatureMatrixFiberFrozenHiddenTaylorSineFeatureL2 e k)).measurable)
    (by norm_num)
    (fun k p i ↦
      abs_inner_trigonometricFiveTestL2_frozenHiddenTaylorSineFeature_le_one e k p i)
    (fun k i j ↦
      integral_outerFeatureRowPair_inner_frozenHiddenTaylorSineFeature_mul_eq_kernel M e k i j)
    i j

/-- The literal frozen cosine five-test population Gram mean is the same
frozen Gaussian-chord source matrix. -/
theorem outerFeatureMatrixFiberFrozenHiddenTaylorCosineFiveTestGramMean_eq_kernel
    {n r : ℕ} (hn : n ≠ 0)
    (M : ℕ)
    (e : (Finset.univ \ initializationOuterFeatureCoordinates n r :
      Finset (InitializationCoordinate n r)) → ℝ)
    (i j : Fin 5) :
    outerFeatureMatrixFiberFrozenHiddenTaylorCosineFiveTestGramMean M e i j =
      ∫ x, ∫ y, outerFeatureMatrixFiberFrozenHiddenTaylorGaussianChordKernel M e x y *
        trigonometricFiveTest i x * trigonometricFiveTest j y ∂normalizedIntervalMeasure
      ∂normalizedIntervalMeasure := by
  unfold outerFeatureMatrixFiberFrozenHiddenTaylorCosineFiveTestGramMean
  exact integral_normalizedFiveRowProduct_eq_rowMean hn
    (fun k p i ↦ inner ℝ (trigonometricFiveTestL2 i)
      (outerFeatureMatrixFiberFrozenHiddenTaylorCosineFeatureL2 M e k p))
    (fun i j ↦ ∫ x, ∫ y, outerFeatureMatrixFiberFrozenHiddenTaylorGaussianChordKernel M e x y *
      trigonometricFiveTest i x * trigonometricFiveTest j y ∂normalizedIntervalMeasure
      ∂normalizedIntervalMeasure)
    (fun k i ↦ (continuous_const.inner
      (measurable_outerFeatureMatrixFiberFrozenHiddenTaylorCosineFeatureL2 e k)).measurable)
    (by norm_num)
    (fun k p i ↦
      abs_inner_trigonometricFiveTestL2_frozenHiddenTaylorCosineFeature_le_one e k p i)
    (fun k i j ↦
      integral_outerFeatureRowPair_inner_frozenHiddenTaylorCosineFeature_mul_eq_kernel M e k i j)
    i j

/-- The pre-existing sine fibre covariance mean, on the actual five small-ball
tests, is exactly the frozen Gaussian-chord source matrix. -/
theorem outerFeatureMatrixFiberFrozenHiddenTaylorSineBilinearMean_eq_kernel
    {n r : ℕ} (hn : n ≠ 0)
    (M : ℕ)
    (e : (Finset.univ \ initializationOuterFeatureCoordinates n r :
      Finset (InitializationCoordinate n r)) → ℝ)
    (i j : Fin 5) :
    outerFeatureMatrixFiberFrozenHiddenTaylorSineBilinearMean M e
      (trigonometricFiveTestL2 i) (trigonometricFiveTestL2 j) =
      ∫ x, ∫ y, outerFeatureMatrixFiberFrozenHiddenTaylorGaussianChordKernel M e x y *
        trigonometricFiveTest i x * trigonometricFiveTest j y ∂normalizedIntervalMeasure
      ∂normalizedIntervalMeasure := by
  rw [outerFeatureMatrixFiberFrozenHiddenTaylorSineBilinearMean_eq_fiveTestGramMean]
  exact outerFeatureMatrixFiberFrozenHiddenTaylorSineFiveTestGramMean_eq_kernel hn M e i j

/-- The pre-existing cosine fibre covariance mean, on the actual five
small-ball tests, is the same frozen Gaussian-chord source matrix. -/
theorem outerFeatureMatrixFiberFrozenHiddenTaylorCosineBilinearMean_eq_kernel
    {n r : ℕ} (hn : n ≠ 0)
    (M : ℕ)
    (e : (Finset.univ \ initializationOuterFeatureCoordinates n r :
      Finset (InitializationCoordinate n r)) → ℝ)
    (i j : Fin 5) :
    outerFeatureMatrixFiberFrozenHiddenTaylorCosineBilinearMean M e
      (trigonometricFiveTestL2 i) (trigonometricFiveTestL2 j) =
      ∫ x, ∫ y, outerFeatureMatrixFiberFrozenHiddenTaylorGaussianChordKernel M e x y *
        trigonometricFiveTest i x * trigonometricFiveTest j y ∂normalizedIntervalMeasure
      ∂normalizedIntervalMeasure := by
  rw [outerFeatureMatrixFiberFrozenHiddenTaylorCosineBilinearMean_eq_fiveTestGramMean]
  exact outerFeatureMatrixFiberFrozenHiddenTaylorCosineFiveTestGramMean_eq_kernel hn M e i j

end

end MMNNTrain
