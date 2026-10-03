import MMNNTrain.Initialization.Covariance.InitializationNearIdentityWitness
import MMNNTrain.Initialization.Covariance.InitializationOuterFeatureMatrixFiberRowSourceCoefficient
import MMNNTrain.Model.Target.NormalizedIntegralBounds

/-!
Five-mode coefficient control for the near-identity witness family.

The raw witness only sees normalized source integrals against five bounded
trigonometric tests.  The lemmas below transfer the pointwise near-identity
estimate to those coefficients with one reusable normalized-integral bound.
They do not yet assemble an initialization tuple or a determinant bound.
-/

namespace MMNNTrain

open Filter MeasureTheory

noncomputable section

private theorem ae_mem_unitInterval_normalizedIntervalMeasure_nearIdentity :
    ∀ᵐ x ∂normalizedIntervalMeasure, x ∈ Set.Icc (-1 : ℝ) 1 := by
  rw [normalizedIntervalMeasure]
  exact Measure.ae_smul_measure (ae_restrict_mem measurableSet_Icc)
    (1 / 2 : ENNReal)

/-- The five source test functions have the expected pointwise normalized
inner products. -/
theorem integral_trigonometricFiveTest_mul (i j : Fin 5) :
    (∫ x, trigonometricFiveTest i x * trigonometricFiveTest j x
      ∂normalizedIntervalMeasure) = if i = j then 1 else 0 := by
  have horth : inner ℝ (trigonometricFiveTestL2 i) (trigonometricFiveTestL2 j) =
      if i = j then 1 else 0 :=
    (orthonormal_iff_ite.mp orthonormal_trigonometricFiveTests) i j
  have hinner : inner ℝ (trigonometricFiveTestL2 i) (trigonometricFiveTestL2 j) =
      ∫ x, trigonometricFiveTest j x * trigonometricFiveTest i x
        ∂normalizedIntervalMeasure := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [trigonometricFiveTestL2_coeFn_ae i,
      trigonometricFiveTestL2_coeFn_ae j] with x hi hj
    simp only [hi, hj, RCLike.inner_apply, conj_trivial]
  calc
    ∫ x, trigonometricFiveTest i x * trigonometricFiveTest j x
        ∂normalizedIntervalMeasure =
        ∫ x, trigonometricFiveTest j x * trigonometricFiveTest i x
          ∂normalizedIntervalMeasure := by
            apply integral_congr_ae
            filter_upwards with x
            ring
    _ = inner ℝ (trigonometricFiveTestL2 i) (trigonometricFiveTestL2 j) := hinner.symm
    _ = if i = j then 1 else 0 := horth

/-- The amplitude factors turning the normalized test family into bounded
constant, sine, and cosine modes. -/
def trigonometricFiveUnscaledScale (j : Fin 5) : ℝ :=
  ![1, (Real.sqrt 2)⁻¹, (Real.sqrt 2)⁻¹, (Real.sqrt 2)⁻¹, (Real.sqrt 2)⁻¹] j

/-- The bounded ideal outer modes used by the near-identity witness. -/
def trigonometricFiveUnscaledMode (j : Fin 5) (x : ℝ) : ℝ :=
  trigonometricFiveUnscaledScale j * trigonometricFiveTest j x

/-- Every unscaled Fourier amplitude factor is strictly positive. -/
theorem trigonometricFiveUnscaledScale_pos (j : Fin 5) :
    0 < trigonometricFiveUnscaledScale j := by
  fin_cases j
  · norm_num [trigonometricFiveUnscaledScale]
  all_goals
    change 0 < (Real.sqrt 2)⁻¹
    exact inv_pos.mpr (Real.sqrt_pos.2 (by norm_num))

/-- The ideal bounded modes have diagonal five-test analysis. -/
theorem integral_trigonometricFiveUnscaledMode_mul_test (i j : Fin 5) :
    (∫ x, trigonometricFiveUnscaledMode i x * trigonometricFiveTest j x
      ∂normalizedIntervalMeasure) =
      if i = j then trigonometricFiveUnscaledScale i else 0 := by
  unfold trigonometricFiveUnscaledMode
  rw [show (fun x ↦ trigonometricFiveUnscaledScale i * trigonometricFiveTest i x *
      trigonometricFiveTest j x) =
      fun x ↦ trigonometricFiveUnscaledScale i *
        (trigonometricFiveTest i x * trigonometricFiveTest j x) by
        funext x
        ring,
    integral_const_mul, integral_trigonometricFiveTest_mul]
  split_ifs <;> ring

/-- The finite ideal analysis matrix obtained from the five bounded Fourier
modes at any nonzero common source normalization. -/
def trigonometricFiveIdealAnalysisMatrix (normalization : ℝ) :
    Matrix (Fin 5) (Fin 5) ℝ :=
  Matrix.diagonal fun j ↦ normalization * trigonometricFiveUnscaledScale j

/-- The ideal five-row Gram has strictly positive determinant whenever its
common source normalization is nonzero. -/
theorem trigonometricFiveIdealAnalysisMatrix_rowGram_det_pos {normalization : ℝ}
    (hnormalization : normalization ≠ 0) :
    0 < ((trigonometricFiveIdealAnalysisMatrix normalization) *
      (trigonometricFiveIdealAnalysisMatrix normalization).transpose).det := by
  have hdet : (trigonometricFiveIdealAnalysisMatrix normalization).det ≠ 0 := by
    rw [trigonometricFiveIdealAnalysisMatrix, Matrix.det_diagonal]
    exact Finset.prod_ne_zero_iff.mpr fun j _ ↦
      mul_ne_zero hnormalization (ne_of_gt (trigonometricFiveUnscaledScale_pos j))
  rw [Matrix.det_mul, Matrix.det_transpose]
  simpa only [pow_two] using sq_pos_of_ne_zero hdet

/-- A source-uniform pointwise approximation transfers to each of the five
bounded Fourier analysis coefficients. -/
theorem abs_integral_sub_mul_trigonometricFiveTest_le {f g : ℝ → ℝ} (hf : Continuous f)
    (hg : Continuous g) {C : ℝ} (hC : 0 ≤ C)
    (hbound : ∀ x ∈ Set.Icc (-1 : ℝ) 1, |f x - g x| ≤ C) (j : Fin 5) :
    |(∫ x, f x * trigonometricFiveTest j x ∂normalizedIntervalMeasure) -
        ∫ x, g x * trigonometricFiveTest j x ∂normalizedIntervalMeasure| ≤ 2 * C := by
  have hfi : Integrable (fun x ↦ f x * trigonometricFiveTest j x)
      normalizedIntervalMeasure := by
    rw [normalizedIntervalMeasure]
    exact ((hf.mul (continuous_trigonometricFiveTest j)).integrableOn_Icc).smul_measure
      (by norm_num)
  have hgi : Integrable (fun x ↦ g x * trigonometricFiveTest j x)
      normalizedIntervalMeasure := by
    rw [normalizedIntervalMeasure]
    exact ((hg.mul (continuous_trigonometricFiveTest j)).integrableOn_Icc).smul_measure
      (by norm_num)
  rw [← integral_sub hfi hgi]
  rw [show (fun x ↦ f x * trigonometricFiveTest j x -
      g x * trigonometricFiveTest j x) =
      fun x ↦ (f x - g x) * trigonometricFiveTest j x by
        funext x
        ring]
  apply abs_integral_normalizedIntervalMeasure_le_of_ae_abs_le
  filter_upwards [ae_mem_unitInterval_normalizedIntervalMeasure_nearIdentity] with x hx
  rw [abs_mul]
  calc
    |f x - g x| * |trigonometricFiveTest j x| ≤ C * 2 :=
      mul_le_mul (hbound x hx) (abs_trigonometricFiveTest_le_two j x)
        (abs_nonneg _) hC
    _ = 2 * C := by ring

/-- The near-identity zero-phase outer feature has each sine-mode coefficient
within the explicit uniform approximation error. -/
theorem abs_integral_nearIdentityOuterFeature_sub_sin_mul_trigonometricFiveTest_le
    {omega epsilon : ℝ} (hepsilon : 0 < epsilon) (j : Fin 5) :
    |(∫ x, nearIdentityOuterFeature 0 omega epsilon x * trigonometricFiveTest j x
        ∂normalizedIntervalMeasure) -
        ∫ x, Real.sin (omega * x) * trigonometricFiveTest j x
          ∂normalizedIntervalMeasure| ≤ 2 * (|omega| * (epsilon ^ 2 / 6)) := by
  apply abs_integral_sub_mul_trigonometricFiveTest_le
    (continuous_nearIdentityOuterFeature 0 omega epsilon) (by fun_prop)
  · positivity
  · intro x hx
    exact abs_nearIdentityOuterFeature_sub_sin_le hepsilon hx

/-- The near-identity quarter-period outer feature has each cosine-mode
coefficient within the explicit uniform approximation error. -/
theorem abs_integral_nearIdentityOuterFeature_sub_cos_mul_trigonometricFiveTest_le
    {omega epsilon : ℝ} (hepsilon : 0 < epsilon) (j : Fin 5) :
    |(∫ x, nearIdentityOuterFeature (Real.pi / 2) omega epsilon x *
        trigonometricFiveTest j x ∂normalizedIntervalMeasure) -
        ∫ x, Real.cos (omega * x) * trigonometricFiveTest j x
          ∂normalizedIntervalMeasure| ≤ 2 * (|omega| * (epsilon ^ 2 / 6)) := by
  apply abs_integral_sub_mul_trigonometricFiveTest_le
    (continuous_nearIdentityOuterFeature (Real.pi / 2) omega epsilon) (by fun_prop)
  · positivity
  · intro x hx
    exact abs_nearIdentityOuterFeature_sub_cos_le hepsilon hx

end

end MMNNTrain
