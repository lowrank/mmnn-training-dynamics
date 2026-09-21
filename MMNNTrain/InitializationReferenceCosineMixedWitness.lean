import MMNNTrain.InitializationCompactifiedChordConditionalAmplitudeEnergy
import MMNNTrain.InitializationFrozenHiddenTaylorConditionalReferenceCosineFiveRowMinorMeasurability
import MMNNTrain.InitializationNearIdentityFiveAnalysis
import MMNNTrain.FiniteFiveMatrixDeterminantStability
import MMNNTrain.AdaptiveMinorCompactBase
import Mathlib.Algebra.Order.Field.Pi
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.LinearAlgebra.Matrix.Permutation

/-!
The mixed-phase width-five raw sample for the literal reference-cosine minor.

The inner sample makes every compactified chord a scalar multiple of one
explicit sine feature.  Its outer phases select the constant, cosine, and
sine Fourier modes needed by the reference-cosine cross Gram.  This module
records the explicit finite reference matrix and the entrywise small-scale
estimate.  Transferring that estimate to one raw positive determinant remains
analytic work.
-/

namespace MMNNTrain

open MeasureTheory

noncomputable section

/-- The five outer frequencies of the mixed sine/cosine witness. -/
def mixedReferenceCosineFiveOuterFrequency (k : Fin 5) : ℝ :=
  ![0, Real.pi, Real.pi, 2 * Real.pi, 2 * Real.pi] k

/-- The phases that interlace cosine reference rows with sine columns. -/
def mixedReferenceCosineFiveOuterPhase (k : Fin 5) : ℝ :=
  ![Real.pi / 4, 0, Real.pi / 2, 0, Real.pi / 2] k

/-- The limiting sine columns selected by the mixed witness. -/
def mixedReferenceCosineFiveIdealSineMode (k : Fin 5) (x : ℝ) : ℝ :=
  ![Real.sqrt 2 / 2, Real.sin (Real.pi * x), Real.cos (Real.pi * x),
    Real.sin (2 * Real.pi * x), Real.cos (2 * Real.pi * x)] k

/-- The limiting cosine reference rows selected by the mixed witness. -/
def mixedReferenceCosineFiveIdealCosineMode (k : Fin 5) (x : ℝ) : ℝ :=
  ![Real.sqrt 2 / 2, Real.cos (Real.pi * x), -Real.sin (Real.pi * x),
    Real.cos (2 * Real.pi * x), -Real.sin (2 * Real.pi * x)] k

/-- The orthonormal five-test coordinate selected by each limiting sine
column. -/
def mixedReferenceCosineFiveIdealSineTestIndex (k : Fin 5) : Fin 5 :=
  ![0, 2, 1, 4, 3] k

/-- The scalar relating each limiting sine column to its orthonormal test. -/
def mixedReferenceCosineFiveIdealSineTestScale (k : Fin 5) : ℝ :=
  ![Real.sqrt 2 / 2, (Real.sqrt 2)⁻¹, (Real.sqrt 2)⁻¹,
    (Real.sqrt 2)⁻¹, (Real.sqrt 2)⁻¹] k

/-- The scalar relating each limiting cosine row to its orthonormal test. -/
def mixedReferenceCosineFiveIdealCosineTestScale (k : Fin 5) : ℝ :=
  ![Real.sqrt 2 / 2, (Real.sqrt 2)⁻¹, -(Real.sqrt 2)⁻¹,
    (Real.sqrt 2)⁻¹, -(Real.sqrt 2)⁻¹] k

/-- The limiting sine columns are rescaled, permuted members of the existing
orthonormal five-test family. -/
theorem mixedReferenceCosineFiveIdealSineMode_eq_test
    (k : Fin 5) (x : ℝ) :
    mixedReferenceCosineFiveIdealSineMode k x =
      mixedReferenceCosineFiveIdealSineTestScale k *
        trigonometricFiveTest (mixedReferenceCosineFiveIdealSineTestIndex k) x := by
  have hsqrt : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.2 (by norm_num)).ne'
  have htwo (t : ℝ) : 2 * Real.pi * t = Real.pi * 2 * t := by ring
  fin_cases k <;>
    simp [mixedReferenceCosineFiveIdealSineMode, mixedReferenceCosineFiveIdealSineTestScale,
      mixedReferenceCosineFiveIdealSineTestIndex, trigonometricFiveTest, htwo] <;>
    field_simp [hsqrt] <;>
    ring

/-- The limiting cosine rows are signed rescalings of the corresponding
orthonormal five-test rows. -/
theorem mixedReferenceCosineFiveIdealCosineMode_eq_test
    (k : Fin 5) (x : ℝ) :
    mixedReferenceCosineFiveIdealCosineMode k x =
      mixedReferenceCosineFiveIdealCosineTestScale k * trigonometricFiveTest k x := by
  have hsqrt : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.2 (by norm_num)).ne'
  have htwo (t : ℝ) : 2 * Real.pi * t = Real.pi * 2 * t := by ring
  fin_cases k <;>
    simp [mixedReferenceCosineFiveIdealCosineMode, mixedReferenceCosineFiveIdealCosineTestScale,
      trigonometricFiveTest, htwo] <;>
    field_simp [hsqrt] <;>
    ring

/-- The limiting cosine--sine cross integral is a signed, rescaled permutation
matrix entry of the existing orthonormal five-test family. -/
theorem integral_mixedReferenceCosineFiveIdealCosineMode_mul_sineMode
    (i k : Fin 5) :
    (∫ t, mixedReferenceCosineFiveIdealCosineMode i t *
      mixedReferenceCosineFiveIdealSineMode k t ∂normalizedIntervalMeasure) =
      mixedReferenceCosineFiveIdealCosineTestScale i *
        mixedReferenceCosineFiveIdealSineTestScale k *
          if i = mixedReferenceCosineFiveIdealSineTestIndex k then 1 else 0 := by
  rw [show (fun t ↦ mixedReferenceCosineFiveIdealCosineMode i t *
      mixedReferenceCosineFiveIdealSineMode k t) =
      fun t ↦ (mixedReferenceCosineFiveIdealCosineTestScale i *
        trigonometricFiveTest i t) *
          (mixedReferenceCosineFiveIdealSineTestScale k *
            trigonometricFiveTest (mixedReferenceCosineFiveIdealSineTestIndex k) t) by
      funext t
      rw [mixedReferenceCosineFiveIdealCosineMode_eq_test,
        mixedReferenceCosineFiveIdealSineMode_eq_test],
    show (fun t ↦ (mixedReferenceCosineFiveIdealCosineTestScale i *
        trigonometricFiveTest i t) *
          (mixedReferenceCosineFiveIdealSineTestScale k *
            trigonometricFiveTest (mixedReferenceCosineFiveIdealSineTestIndex k) t)) =
      fun t ↦ (mixedReferenceCosineFiveIdealCosineTestScale i *
        mixedReferenceCosineFiveIdealSineTestScale k) *
          (trigonometricFiveTest i t *
            trigonometricFiveTest (mixedReferenceCosineFiveIdealSineTestIndex k) t) by
      funext t
      ring,
    integral_const_mul, integral_trigonometricFiveTest_mul]

/-- The inner phase is shifted so the degree-one source Taylor chart is
anchored at the left source endpoint. -/
def mixedReferenceCosineFiveInnerPhase (epsilon : ℝ) : ℝ :=
  Real.pi / 4 + epsilon

/-- The common inner sine feature at the mixed witness. -/
def mixedReferenceCosineFiveInnerFeature (epsilon x : ℝ) : ℝ :=
  Real.sin (epsilon * x + mixedReferenceCosineFiveInnerPhase epsilon)

/-- The ideal limiting coefficient matrix before its scalar compactified-chord
factor is inserted. -/
def mixedReferenceCosineFiveIdealCrossGram : Matrix (Fin 5) (Fin 5) ℝ :=
  fun i k ↦ ∫ t, mixedReferenceCosineFiveIdealCosineMode i t *
    mixedReferenceCosineFiveIdealSineMode k t ∂normalizedIntervalMeasure

/-- The sine-test coordinate permutation is an involution: it swaps the two
nonconstant modes at each of the first two Fourier frequencies. -/
def mixedReferenceCosineFiveIdealTestPermutation : Equiv.Perm (Fin 5) where
  toFun := mixedReferenceCosineFiveIdealSineTestIndex
  invFun := mixedReferenceCosineFiveIdealSineTestIndex
  left_inv k := by fin_cases k <;> rfl
  right_inv k := by fin_cases k <;> rfl

/-- Entrywise form of the finite permutation matrix selected by the ideal
sine modes. -/
theorem mixedReferenceCosineFiveIdealTestPermutation_apply (i k : Fin 5) :
    (mixedReferenceCosineFiveIdealTestPermutation.permMatrix ℝ) i k =
      if i = mixedReferenceCosineFiveIdealSineTestIndex k then 1 else 0 := by
  fin_cases i <;> fin_cases k <;>
    simp [mixedReferenceCosineFiveIdealTestPermutation,
      mixedReferenceCosineFiveIdealSineTestIndex, Equiv.Perm.permMatrix,
      PEquiv.toMatrix_apply, Equiv.toPEquiv]

/-- The exact limiting cross Gram has a diagonal--permutation--diagonal
factorization, so no expanded five-by-five determinant is needed. -/
theorem mixedReferenceCosineFiveIdealCrossGram_eq_factor :
    mixedReferenceCosineFiveIdealCrossGram =
      Matrix.diagonal mixedReferenceCosineFiveIdealCosineTestScale *
        mixedReferenceCosineFiveIdealTestPermutation.permMatrix ℝ *
          Matrix.diagonal mixedReferenceCosineFiveIdealSineTestScale := by
  ext i k
  simp only [mixedReferenceCosineFiveIdealCrossGram]
  rw [integral_mixedReferenceCosineFiveIdealCosineMode_mul_sineMode]
  simp only [Matrix.diagonal_mul, Matrix.mul_diagonal,
    mixedReferenceCosineFiveIdealTestPermutation_apply]
  ring

/-- None of the diagonal scales in the cosine factor vanishes. -/
theorem mixedReferenceCosineFiveIdealCosineTestScale_ne_zero (i : Fin 5) :
    mixedReferenceCosineFiveIdealCosineTestScale i ≠ 0 := by
  have hsqrt : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.2 (by norm_num)).ne'
  fin_cases i <;>
    simp [mixedReferenceCosineFiveIdealCosineTestScale, hsqrt]

/-- None of the diagonal scales in the sine factor vanishes. -/
theorem mixedReferenceCosineFiveIdealSineTestScale_ne_zero (i : Fin 5) :
    mixedReferenceCosineFiveIdealSineTestScale i ≠ 0 := by
  have hsqrt : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.2 (by norm_num)).ne'
  fin_cases i <;>
    simp [mixedReferenceCosineFiveIdealSineTestScale, hsqrt]

/-- The determinant of the ideal permutation factor is nonzero, proved from
its inverse transpose rather than by evaluating a determinant expansion. -/
theorem det_mixedReferenceCosineFiveIdealTestPermutation_ne_zero :
    (mixedReferenceCosineFiveIdealTestPermutation.permMatrix ℝ).det ≠ 0 := by
  have hmul :
      mixedReferenceCosineFiveIdealTestPermutation.permMatrix ℝ *
        (mixedReferenceCosineFiveIdealTestPermutation.permMatrix ℝ).transpose = 1 := by
    rw [Matrix.transpose_permMatrix, ← Matrix.permMatrix_mul]
    simp
  intro hzero
  have hdet := congrArg Matrix.det hmul
  rw [Matrix.det_mul, Matrix.det_transpose, hzero, zero_mul, Matrix.det_one] at hdet
  norm_num at hdet

/-- The exact limiting coefficient matrix is nonsingular. -/
theorem det_mixedReferenceCosineFiveIdealCrossGram_ne_zero :
    mixedReferenceCosineFiveIdealCrossGram.det ≠ 0 := by
  rw [mixedReferenceCosineFiveIdealCrossGram_eq_factor, Matrix.det_mul, Matrix.det_mul]
  apply mul_ne_zero
  · apply mul_ne_zero
    · rw [Matrix.det_diagonal]
      exact Finset.prod_ne_zero_iff.mpr fun i _ ↦
        mixedReferenceCosineFiveIdealCosineTestScale_ne_zero i
    · exact det_mixedReferenceCosineFiveIdealTestPermutation_ne_zero
  · rw [Matrix.det_diagonal]
    exact Finset.prod_ne_zero_iff.mpr fun i _ ↦
      mixedReferenceCosineFiveIdealSineTestScale_ne_zero i

/-- Consequently the limiting row Gram has strictly positive determinant. -/
theorem det_mixedReferenceCosineFiveIdealCrossGram_mul_transpose_pos :
    0 < (mixedReferenceCosineFiveIdealCrossGram *
      mixedReferenceCosineFiveIdealCrossGram.transpose).det := by
  rw [Matrix.det_mul, Matrix.det_transpose]
  exact mul_self_pos.mpr det_mixedReferenceCosineFiveIdealCrossGram_ne_zero

/-- The bounded Fourier coefficient matrix at a positive inner scale. -/
def mixedReferenceCosineFiveInnerCoefficientMatrix (epsilon : ℝ) :
    Matrix (Fin 5) (Fin 5) ℝ :=
  fun i k ↦ ∫ t, mixedReferenceCosineFiveIdealCosineMode i t *
    mixedReferenceCosineFiveIdealSineMode k t *
      mixedReferenceCosineFiveInnerFeature epsilon t ∂normalizedIntervalMeasure

/-- The coefficient matrix approached by the small-positive-scale family. -/
def mixedReferenceCosineFiveLimitCoefficientMatrix : Matrix (Fin 5) (Fin 5) ℝ :=
  (Real.sqrt 2 / 2) • mixedReferenceCosineFiveIdealCrossGram

/-- The common inner feature is continuous in the source coordinate. -/
theorem continuous_mixedReferenceCosineFiveInnerFeature (epsilon : ℝ) :
    Continuous (mixedReferenceCosineFiveInnerFeature epsilon) := by
  unfold mixedReferenceCosineFiveInnerFeature
  fun_prop

/-- Both limiting Fourier mode families are uniformly bounded by one. -/
theorem abs_mixedReferenceCosineFiveIdealSineMode_le_one (k : Fin 5) (x : ℝ) :
    |mixedReferenceCosineFiveIdealSineMode k x| ≤ 1 := by
  fin_cases k
  · change |Real.sqrt 2 / 2| ≤ 1
    have hsqrt : 0 ≤ Real.sqrt (2 : ℝ) := Real.sqrt_nonneg _
    rw [abs_of_nonneg (div_nonneg hsqrt (by norm_num))]
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  · simpa [mixedReferenceCosineFiveIdealSineMode] using Real.abs_sin_le_one (Real.pi * x)
  · simpa [mixedReferenceCosineFiveIdealSineMode] using Real.abs_cos_le_one (Real.pi * x)
  · simpa [mixedReferenceCosineFiveIdealSineMode] using Real.abs_sin_le_one (2 * Real.pi * x)
  · simpa [mixedReferenceCosineFiveIdealSineMode] using Real.abs_cos_le_one (2 * Real.pi * x)

/-- Both limiting Fourier mode families are uniformly bounded by one. -/
theorem abs_mixedReferenceCosineFiveIdealCosineMode_le_one (k : Fin 5) (x : ℝ) :
    |mixedReferenceCosineFiveIdealCosineMode k x| ≤ 1 := by
  fin_cases k
  · change |Real.sqrt 2 / 2| ≤ 1
    have hsqrt : 0 ≤ Real.sqrt (2 : ℝ) := Real.sqrt_nonneg _
    rw [abs_of_nonneg (div_nonneg hsqrt (by norm_num))]
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  · simpa [mixedReferenceCosineFiveIdealCosineMode] using Real.abs_cos_le_one (Real.pi * x)
  · simpa [mixedReferenceCosineFiveIdealCosineMode, abs_neg] using
      Real.abs_sin_le_one (Real.pi * x)
  · simpa [mixedReferenceCosineFiveIdealCosineMode] using Real.abs_cos_le_one (2 * Real.pi * x)
  · simpa [mixedReferenceCosineFiveIdealCosineMode, abs_neg] using
      Real.abs_sin_le_one (2 * Real.pi * x)

/-- On the source interval, the shifted common inner feature is within
`2 * epsilon` of its limiting constant when `epsilon` is positive. -/
theorem abs_mixedReferenceCosineFiveInnerFeature_sub_sqrtTwo_div_two_le
    {epsilon x : ℝ} (hepsilon : 0 < epsilon) (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    |mixedReferenceCosineFiveInnerFeature epsilon x - Real.sqrt 2 / 2| ≤ 2 * epsilon := by
  rw [← Real.sin_pi_div_four]
  unfold mixedReferenceCosineFiveInnerFeature mixedReferenceCosineFiveInnerPhase
  calc
    |Real.sin (epsilon * x + (Real.pi / 4 + epsilon)) - Real.sin (Real.pi / 4)| ≤
        |epsilon * x + (Real.pi / 4 + epsilon) - Real.pi / 4| :=
      Real.abs_sin_sub_sin_le _ _
    _ = |epsilon * (x + 1)| := by congr 1; ring
    _ = |epsilon| * |x + 1| := by rw [abs_mul]
    _ ≤ |epsilon| * 2 := by
      apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
      rw [abs_of_nonneg (by linarith [hx.1])]
      linarith [hx.2]
    _ = 2 * epsilon := by rw [abs_of_pos hepsilon]; ring

/-- The bounded Fourier coefficient integrals converge to their constant-
section limits at the explicit `2 * epsilon` rate. -/
theorem abs_integral_mixedReferenceCosineFiveIdealMode_mul_innerFeature_sub_limit_le
    {epsilon : ℝ} (hepsilon : 0 < epsilon) (i k : Fin 5) :
    |(∫ t, mixedReferenceCosineFiveIdealCosineMode i t *
        mixedReferenceCosineFiveIdealSineMode k t *
          mixedReferenceCosineFiveInnerFeature epsilon t ∂normalizedIntervalMeasure) -
        (Real.sqrt 2 / 2) *
          ∫ t, mixedReferenceCosineFiveIdealCosineMode i t *
            mixedReferenceCosineFiveIdealSineMode k t ∂normalizedIntervalMeasure| ≤
      2 * epsilon := by
  have hproduct : Continuous (fun t ↦ mixedReferenceCosineFiveIdealCosineMode i t *
      mixedReferenceCosineFiveIdealSineMode k t) := by
    fin_cases i <;> fin_cases k <;>
      simp [mixedReferenceCosineFiveIdealCosineMode,
        mixedReferenceCosineFiveIdealSineMode] <;> fun_prop
  have hweighted : Integrable (fun t ↦ mixedReferenceCosineFiveIdealCosineMode i t *
      mixedReferenceCosineFiveIdealSineMode k t * mixedReferenceCosineFiveInnerFeature epsilon t)
      normalizedIntervalMeasure := by
    rw [normalizedIntervalMeasure]
    exact (hproduct.mul (continuous_mixedReferenceCosineFiveInnerFeature epsilon)).integrableOn_Icc
      |>.smul_measure (by norm_num)
  have hlimit : Integrable (fun t ↦ (Real.sqrt 2 / 2) *
      (mixedReferenceCosineFiveIdealCosineMode i t *
        mixedReferenceCosineFiveIdealSineMode k t)) normalizedIntervalMeasure := by
    rw [normalizedIntervalMeasure]
    exact (continuous_const.mul hproduct).integrableOn_Icc.smul_measure (by norm_num)
  rw [← integral_const_mul, ← integral_sub hweighted hlimit]
  apply abs_integral_normalizedIntervalMeasure_le_of_ae_abs_le
  rw [normalizedIntervalMeasure]
  filter_upwards [Measure.ae_smul_measure (ae_restrict_mem measurableSet_Icc)
    (1 / 2 : ENNReal)] with t ht
  rw [show mixedReferenceCosineFiveIdealCosineMode i t *
      mixedReferenceCosineFiveIdealSineMode k t * mixedReferenceCosineFiveInnerFeature epsilon t -
      (Real.sqrt 2 / 2) *
        (mixedReferenceCosineFiveIdealCosineMode i t *
          mixedReferenceCosineFiveIdealSineMode k t) =
      mixedReferenceCosineFiveIdealCosineMode i t *
        mixedReferenceCosineFiveIdealSineMode k t *
          (mixedReferenceCosineFiveInnerFeature epsilon t - Real.sqrt 2 / 2) by ring,
    abs_mul, abs_mul]
  calc
    |mixedReferenceCosineFiveIdealCosineMode i t| *
        |mixedReferenceCosineFiveIdealSineMode k t| *
        |mixedReferenceCosineFiveInnerFeature epsilon t - Real.sqrt 2 / 2| ≤
      1 * 1 * |mixedReferenceCosineFiveInnerFeature epsilon t - Real.sqrt 2 / 2| := by
        gcongr
        · exact abs_mixedReferenceCosineFiveIdealCosineMode_le_one i t
        · exact abs_mixedReferenceCosineFiveIdealSineMode_le_one k t
    _ ≤ 1 * 1 * (2 * epsilon) := by
      gcongr
      exact abs_mixedReferenceCosineFiveInnerFeature_sub_sqrtTwo_div_two_le hepsilon ht
    _ = 2 * epsilon := by ring

/-- The explicit `2 * epsilon` estimate gives an entrywise finite-dimensional
approximation of the limiting coefficient matrix. -/
theorem abs_mixedReferenceCosineFiveInnerCoefficientMatrix_sub_limit_le
    {epsilon : ℝ} (hepsilon : 0 < epsilon) (i k : Fin 5) :
    |mixedReferenceCosineFiveInnerCoefficientMatrix epsilon i k -
        mixedReferenceCosineFiveLimitCoefficientMatrix i k| ≤ 2 * epsilon := by
  simpa [mixedReferenceCosineFiveInnerCoefficientMatrix,
    mixedReferenceCosineFiveLimitCoefficientMatrix,
    mixedReferenceCosineFiveIdealCrossGram] using
    abs_integral_mixedReferenceCosineFiveIdealMode_mul_innerFeature_sub_limit_le
      hepsilon i k

/-- The limiting coefficient matrix is nonsingular; the nonzero scalar only
rescales the already explicit ideal cross Gram. -/
theorem det_mixedReferenceCosineFiveLimitCoefficientMatrix_ne_zero :
    mixedReferenceCosineFiveLimitCoefficientMatrix.det ≠ 0 := by
  have hsqrt : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.2 (by norm_num)).ne'
  have hscale : Real.sqrt 2 / 2 ≠ 0 := div_ne_zero hsqrt (by norm_num)
  rw [mixedReferenceCosineFiveLimitCoefficientMatrix, Matrix.det_smul]
  exact mul_ne_zero (pow_ne_zero _ hscale)
    det_mixedReferenceCosineFiveIdealCrossGram_ne_zero

/-- The limiting coefficient row Gram has a strictly positive determinant,
the reference needed for the later finite stability transfer. -/
theorem det_mixedReferenceCosineFiveLimitCoefficientMatrix_mul_transpose_pos :
    0 < (mixedReferenceCosineFiveLimitCoefficientMatrix *
      mixedReferenceCosineFiveLimitCoefficientMatrix.transpose).det := by
  rw [Matrix.det_mul, Matrix.det_transpose]
  exact mul_self_pos.mpr det_mixedReferenceCosineFiveLimitCoefficientMatrix_ne_zero

/-- One positive scale below the chord-sign threshold has a nonsingular
bounded coefficient matrix.  This is a finite openness argument applied to
the explicit entrywise `2 * epsilon` estimate. -/
theorem exists_mixedReferenceCosineFiveInnerCoefficientMatrix_det_ne_zero :
    ∃ epsilon : ℝ, 0 < epsilon ∧ epsilon < Real.pi / 4 ∧
      epsilon + Real.pi / 4 < 1 ∧
        (mixedReferenceCosineFiveInnerCoefficientMatrix epsilon).det ≠ 0 := by
  obtain ⟨rho, hrho, hstable⟩ :=
    exists_finiteFiveMatrixEntrywiseClose_det_ne_zero
      mixedReferenceCosineFiveLimitCoefficientMatrix
      det_mixedReferenceCosineFiveLimitCoefficientMatrix_ne_zero
  have hhalf : ∀ p : Fin 5 × Fin 5, 0 < rho p.1 p.2 / 2 := by
    intro p
    exact div_pos (hrho p.1 p.2) (by norm_num)
  obtain ⟨eta, heta, heta_lt⟩ := Pi.exists_forall_pos_add_lt
    (x := fun _ : Fin 5 × Fin 5 ↦ 0) (y := fun p ↦ rho p.1 p.2 / 2) (by
      intro p
      simpa using hhalf p)
  let cap : ℝ := min (Real.pi / 4) (1 - Real.pi / 4)
  have hcap : 0 < cap := by
    dsimp [cap]
    apply lt_min
    · exact div_pos Real.pi_pos (by norm_num)
    · nlinarith [Real.pi_lt_four]
  let epsilon : ℝ := min eta cap / 2
  have hepsilon : 0 < epsilon := by
    dsimp [epsilon]
    exact div_pos (lt_min heta hcap) (by norm_num)
  have hepsilon_small : epsilon < Real.pi / 4 := by
    dsimp [epsilon, cap]
    have hcap_pi : min (Real.pi / 4) (1 - Real.pi / 4) ≤ Real.pi / 4 :=
      min_le_left _ _
    have hmin_cap : min eta (min (Real.pi / 4) (1 - Real.pi / 4)) ≤
        Real.pi / 4 := le_trans (min_le_right _ _) hcap_pi
    nlinarith [Real.pi_pos]
  have hepsilon_phase : epsilon + Real.pi / 4 < 1 := by
    dsimp [epsilon, cap]
    have hcap_one : min (Real.pi / 4) (1 - Real.pi / 4) ≤ 1 - Real.pi / 4 :=
      min_le_right _ _
    have hmin_cap : min eta (min (Real.pi / 4) (1 - Real.pi / 4)) ≤
        1 - Real.pi / 4 := le_trans (min_le_right _ _) hcap_one
    nlinarith [Real.pi_lt_four]
  refine ⟨epsilon, hepsilon, hepsilon_small, hepsilon_phase, ?_⟩
  apply hstable
  intro i k
  apply (abs_mixedReferenceCosineFiveInnerCoefficientMatrix_sub_limit_le hepsilon i k).trans_lt
  have htwo_epsilon_le_eta : 2 * epsilon ≤ eta := by
    dsimp [epsilon]
    nlinarith [min_le_left eta cap]
  have heta_lt_rho : eta < rho i k / 2 := by
    simpa using heta_lt (i, k)
  nlinarith [hrho i k]

/-- The centered hidden curve selected by the rank-one mixed witness. -/
def mixedReferenceCosineFiveCenteredHiddenCurve (epsilon x : ℝ) : ℝ :=
  Real.sqrt 2 * epsilon⁻¹ * mixedReferenceCosineFiveInnerFeature epsilon x - 1 - epsilon⁻¹

/-- A width-five, rank-one initialization sample for the literal compactified
chord witness.  The centered hidden curve tends to the identity as
`epsilon` tends to zero. -/
def mixedReferenceCosineFiveWitnessSample (epsilon : ℝ) :
    InitializationCoordinate 5 1 → ℝ
  | .innerFrequency _ => epsilon
  | .innerPhase _ => mixedReferenceCosineFiveInnerPhase epsilon
  | .outerWeight k _ => mixedReferenceCosineFiveOuterFrequency k
  | .outerBias k => mixedReferenceCosineFiveOuterPhase k
  | .outputBias => 0
  | .outputAmplitude _ => 0
  | .hiddenBias _ => -1 - epsilon⁻¹
  | .hiddenWeight _ j => if j = 0 then Real.sqrt 2 * epsilon⁻¹ else 0

/-- The finite inner kernel of the mixed witness has one common sine
coordinate, because all five sampled inner features agree. -/
theorem innerKernel_mixedReferenceCosineFiveWitnessSample (epsilon x y : ℝ) :
    innerKernel (decodeInitialization (mixedReferenceCosineFiveWitnessSample epsilon)).1 x y =
      (1 / 5 : ℝ) +
        mixedReferenceCosineFiveInnerFeature epsilon x *
          mixedReferenceCosineFiveInnerFeature epsilon y := by
  unfold innerKernel innerKernelNumerator innerFeature
    mixedReferenceCosineFiveInnerFeature
  simp [decodeInitialization, mixedReferenceCosineFiveWitnessSample, innerFeature,
    Fin.sum_univ_succ]
  ring

/-- At endpoints `1` and `-1`, the compactified chord of the mixed witness
is exactly its common inner feature times the displayed scalar. -/
theorem innerKernelCompactifiedChord_mixedReferenceCosineFiveWitnessSample
    (epsilon z : ℝ) :
    innerKernelCompactifiedChord
        (decodeInitialization (mixedReferenceCosineFiveWitnessSample epsilon)).1 1 (-1) z =
      Real.cos (mixedReferenceCosineFiveInnerPhase epsilon) * Real.sin epsilon *
        mixedReferenceCosineFiveInnerFeature epsilon z := by
  rw [innerKernelCompactifiedChord_eq_quotient _ (by norm_num),
    innerKernel_mixedReferenceCosineFiveWitnessSample,
    innerKernel_mixedReferenceCosineFiveWitnessSample]
  unfold mixedReferenceCosineFiveInnerFeature
  have hsin :
      Real.sin (epsilon * 1 + mixedReferenceCosineFiveInnerPhase epsilon) -
          Real.sin (epsilon * (-1) + mixedReferenceCosineFiveInnerPhase epsilon) =
        2 * Real.sin epsilon * Real.cos (mixedReferenceCosineFiveInnerPhase epsilon) := by
    rw [Real.sin_sub_sin]
    congr 2 <;> unfold mixedReferenceCosineFiveInnerPhase <;> ring
  calc
    ((1 / 5 : ℝ) + Real.sin (epsilon * 1 + mixedReferenceCosineFiveInnerPhase epsilon) *
          Real.sin (epsilon * z + mixedReferenceCosineFiveInnerPhase epsilon) -
        ((1 / 5 : ℝ) + Real.sin (epsilon * (-1) + mixedReferenceCosineFiveInnerPhase epsilon) *
          Real.sin (epsilon * z + mixedReferenceCosineFiveInnerPhase epsilon))) /
        (1 - (-1)) =
      (Real.sin (epsilon * 1 + mixedReferenceCosineFiveInnerPhase epsilon) -
          Real.sin (epsilon * (-1) + mixedReferenceCosineFiveInnerPhase epsilon)) *
        Real.sin (epsilon * z + mixedReferenceCosineFiveInnerPhase epsilon) / 2 := by ring
    _ = Real.cos (mixedReferenceCosineFiveInnerPhase epsilon) * Real.sin epsilon *
        Real.sin (epsilon * z + mixedReferenceCosineFiveInnerPhase epsilon) := by
          rw [hsin]
          ring

/-- The environment-selected compactified chord of the raw sample is the
same explicit scalar sine feature. -/
theorem nonAmplitudeEnvironmentCompactifiedChordSection_mixedReferenceCosineFiveWitnessSample
    (epsilon z : ℝ) :
    nonAmplitudeEnvironmentCompactifiedChordSection 5 1 1 (-1)
        (nonAmplitudeEnvironmentTuple 5 1 (mixedReferenceCosineFiveWitnessSample epsilon)) z =
      Real.cos (mixedReferenceCosineFiveInnerPhase epsilon) * Real.sin epsilon *
        mixedReferenceCosineFiveInnerFeature epsilon z := by
  unfold nonAmplitudeEnvironmentCompactifiedChordSection
  rw [← outerWeightMatrixEnvironmentCompactifiedChordSection_eq_nonAmplitudeEnvironmentLift
      (x := 1) (y := -1) (mixedReferenceCosineFiveWitnessSample epsilon),
    outerWeightMatrixEnvironmentCompactifiedChordSection_apply]
  exact innerKernelCompactifiedChord_mixedReferenceCosineFiveWitnessSample epsilon z

/-- The active hidden coordinate is the centered curve used by the mixed
witness construction. -/
theorem initialHiddenCoordinate_mixedReferenceCosineFiveWitnessSample
    (epsilon : ℝ) (i : Fin 1) (x : ℝ) :
    initialHiddenCoordinateFromEnvironment
        (nonAmplitudeEnvironmentTuple 5 1 (mixedReferenceCosineFiveWitnessSample epsilon)) i x =
      mixedReferenceCosineFiveCenteredHiddenCurve epsilon x := by
  rw [initialHiddenCoordinateFromEnvironment_nonAmplitudeEnvironmentTuple]
  fin_cases i
  unfold hiddenCoordinate innerFeature mixedReferenceCosineFiveCenteredHiddenCurve
    mixedReferenceCosineFiveInnerFeature
  simp [decodeInitialization, mixedReferenceCosineFiveWitnessSample, Fin.sum_univ_succ]
  ring

/-- The actual outer feature of the mixed witness is the selected outer
sine applied to its explicitly centered hidden curve. -/
theorem initialOuterFeature_mixedReferenceCosineFiveWitnessSample
    (epsilon : ℝ) (k : Fin 5) (x : ℝ) :
    initialOuterFeatureFromEnvironment
        (nonAmplitudeEnvironmentTuple 5 1 (mixedReferenceCosineFiveWitnessSample epsilon)) k x =
      Real.sin (mixedReferenceCosineFiveOuterPhase k +
        mixedReferenceCosineFiveOuterFrequency k *
          mixedReferenceCosineFiveCenteredHiddenCurve epsilon x) := by
  rw [initialOuterFeatureFromEnvironment_nonAmplitudeEnvironmentTuple]
  unfold outerFeature outerPhase hiddenCurve hiddenCoordinate
  simp [decodeInitialization, mixedReferenceCosineFiveWitnessSample, innerFeature,
    Fin.sum_univ_succ]
  congr 1
  unfold mixedReferenceCosineFiveCenteredHiddenCurve mixedReferenceCosineFiveInnerFeature
    mixedReferenceCosineFiveInnerPhase
  ring

/-- The selected hidden curve is anchored exactly at the left source endpoint. -/
theorem mixedReferenceCosineFiveCenteredHiddenCurve_neg_one (epsilon : ℝ) :
    mixedReferenceCosineFiveCenteredHiddenCurve epsilon (-1) = -1 := by
  unfold mixedReferenceCosineFiveCenteredHiddenCurve mixedReferenceCosineFiveInnerFeature
    mixedReferenceCosineFiveInnerPhase
  rw [show epsilon * (-1) + (Real.pi / 4 + epsilon) = Real.pi / 4 by ring,
    Real.sin_pi_div_four]
  have hsquare : Real.sqrt 2 * Real.sqrt 2 = (2 : ℝ) := by
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  calc
    Real.sqrt 2 * epsilon⁻¹ * (Real.sqrt 2 / 2) - 1 - epsilon⁻¹ =
        (Real.sqrt 2 * Real.sqrt 2 / 2) * epsilon⁻¹ - 1 - epsilon⁻¹ := by ring
    _ = -1 := by rw [hsquare]; ring

/-- The off-diagonal chord scalar is strictly positive on the small positive
scales used by the mixed witness. -/
theorem mixedReferenceCosineFiveChordScalar_pos
    {epsilon : ℝ} (hepsilon : 0 < epsilon) (hepsilon_small : epsilon < Real.pi / 4) :
    0 < Real.cos (mixedReferenceCosineFiveInnerPhase epsilon) * Real.sin epsilon := by
  have hcos : 0 < Real.cos (mixedReferenceCosineFiveInnerPhase epsilon) := by
    apply Real.cos_pos_of_mem_Ioo
    constructor <;> unfold mixedReferenceCosineFiveInnerPhase <;>
      nlinarith [Real.pi_pos, hepsilon, hepsilon_small]
  have hsin : 0 < Real.sin epsilon := by
    apply Real.sin_pos_of_pos_of_lt_pi hepsilon
    nlinarith [Real.pi_pos, hepsilon_small]
  exact mul_pos hcos hsin

/-- For nonzero `epsilon`, the mixed hidden curve has derivative one at the
left source endpoint. -/
theorem hasDerivAt_mixedReferenceCosineFiveCenteredHiddenCurve_neg_one
    {epsilon : ℝ} (hepsilon : epsilon ≠ 0) :
    HasDerivAt (mixedReferenceCosineFiveCenteredHiddenCurve epsilon) 1 (-1) := by
  unfold mixedReferenceCosineFiveCenteredHiddenCurve mixedReferenceCosineFiveInnerFeature
    mixedReferenceCosineFiveInnerPhase
  have hlinear : HasDerivAt (fun x : ℝ ↦ epsilon * x + (Real.pi / 4 + epsilon)) epsilon (-1) :=
    (hasDerivAt_const_mul epsilon).add_const (Real.pi / 4 + epsilon)
  have hsin := (Real.hasDerivAt_sin (epsilon * (-1) + (Real.pi / 4 + epsilon))).comp
    (-1) hlinear
  change HasDerivAt (fun x : ℝ ↦ Real.sin (epsilon * x + (Real.pi / 4 + epsilon)))
    (Real.cos (epsilon * (-1) + (Real.pi / 4 + epsilon)) * epsilon) (-1) at hsin
  rw [show epsilon * (-1) + (Real.pi / 4 + epsilon) = Real.pi / 4 by ring,
    Real.cos_pi_div_four] at hsin
  have hmul := hsin.const_mul (Real.sqrt 2 * epsilon⁻¹)
  have hderiv : (Real.sqrt 2 * epsilon⁻¹) * (Real.sqrt 2 / 2 * epsilon) = 1 := by
    have hsquare : Real.sqrt 2 * Real.sqrt 2 = (2 : ℝ) := by
      rw [← sq]
      exact Real.sq_sqrt (by norm_num)
    calc
      (Real.sqrt 2 * epsilon⁻¹) * (Real.sqrt 2 / 2 * epsilon) =
          (Real.sqrt 2 * Real.sqrt 2 / 2) * (epsilon⁻¹ * epsilon) := by ring
      _ = 1 := by rw [hsquare, inv_mul_cancel₀ hepsilon]; norm_num
  simpa only [sub_sub, hderiv] using hmul.sub_const (1 + epsilon⁻¹)

/-- The rescaled mixed hidden curve has derivative two at the Taylor base
point `0`, corresponding to source point `-1`. -/
theorem derivWithin_sourceTaylorRescaled_mixedReferenceCosineFiveCenteredHiddenCurve_zero
    {epsilon : ℝ} (hepsilon : epsilon ≠ 0) :
    derivWithin (sourceTaylorRescaled (mixedReferenceCosineFiveCenteredHiddenCurve epsilon))
      (Set.Icc 0 1) 0 = 2 := by
  have hlinear : HasDerivAt (fun t : ℝ ↦ 2 * t - 1) 2 0 :=
    (hasDerivAt_const_mul 2).sub_const 1
  have hcomp :=
    HasDerivAt.comp_of_eq (x := (0 : ℝ))
      (hasDerivAt_mixedReferenceCosineFiveCenteredHiddenCurve_neg_one hepsilon)
      hlinear (by norm_num : (-1 : ℝ) = 2 * 0 - 1)
  change HasDerivAt (sourceTaylorRescaled (mixedReferenceCosineFiveCenteredHiddenCurve epsilon))
    (1 * 2) 0 at hcomp
  have hunique : UniqueDiffWithinAt ℝ (Set.Icc (0 : ℝ) 1) (0 : ℝ) :=
    (uniqueDiffOn_Icc (by norm_num : (0 : ℝ) < 1)).uniqueDiffWithinAt
      (by norm_num : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1)
  simpa only [one_mul] using hcomp.hasDerivWithinAt.derivWithin hunique

/-- The degree-one source Taylor candidate of the mixed hidden curve is
exactly the source identity.  This is why the shifted inner phase is used. -/
theorem sourcePolynomialTest_sourceTaylorPolynomial_mixedReferenceCosineFiveCenteredHiddenCurve_one
    {epsilon x : ℝ} (hepsilon : epsilon ≠ 0) :
    sourcePolynomialTest (sourceTaylorPolynomial (mixedReferenceCosineFiveCenteredHiddenCurve epsilon) 1)
      x = x := by
  rw [sourcePolynomialTest_sourceTaylorPolynomial]
  simp only [taylorWithinEval_succ, taylor_within_zero_eval]
  simp only [Nat.zero_add, iteratedDerivWithin_one]
  have hvalue : sourceTaylorRescaled (mixedReferenceCosineFiveCenteredHiddenCurve epsilon) 0 = -1 := by
    unfold sourceTaylorRescaled
    simpa using mixedReferenceCosineFiveCenteredHiddenCurve_neg_one epsilon
  rw [hvalue,
    derivWithin_sourceTaylorRescaled_mixedReferenceCosineFiveCenteredHiddenCurve_zero hepsilon]
  norm_num

/-- The degree-one frozen Taylor phase of every mixed-witness outer row is
the exact limiting affine Fourier phase. -/
theorem outerPhaseHiddenTaylorCandidate_mixedReferenceCosineFiveWitnessSample_one
    {epsilon : ℝ} (hepsilon : epsilon ≠ 0) (k : Fin 5) (x : ℝ) :
    outerPhaseHiddenTaylorCandidate
        (decodeInitialization (mixedReferenceCosineFiveWitnessSample epsilon)).1
        (decodeInitialization (mixedReferenceCosineFiveWitnessSample epsilon)).2 k 1 x =
      mixedReferenceCosineFiveOuterPhase k + mixedReferenceCosineFiveOuterFrequency k * x := by
  have hhidden : hiddenCoordinate
      (decodeInitialization (mixedReferenceCosineFiveWitnessSample epsilon)).1
      (decodeInitialization (mixedReferenceCosineFiveWitnessSample epsilon)).2 (0 : Fin 1) =
        mixedReferenceCosineFiveCenteredHiddenCurve epsilon := by
    funext y
    rw [← initialHiddenCoordinateFromEnvironment_nonAmplitudeEnvironmentTuple]
    exact initialHiddenCoordinate_mixedReferenceCosineFiveWitnessSample epsilon (0 : Fin 1) y
  have hsource : sourcePolynomialTest
      (sourceTaylorPolynomial
        (hiddenCoordinate (decodeInitialization (mixedReferenceCosineFiveWitnessSample epsilon)).1
          (decodeInitialization (mixedReferenceCosineFiveWitnessSample epsilon)).2 (0 : Fin 1)) 1) =
        fun y ↦ y := by
    rw [hhidden]
    funext y
    exact sourcePolynomialTest_sourceTaylorPolynomial_mixedReferenceCosineFiveCenteredHiddenCurve_one
      hepsilon
  unfold outerPhaseHiddenTaylorCandidate
  simp only [Fin.sum_univ_succ, hsource]
  simp [decodeInitialization, mixedReferenceCosineFiveWitnessSample]

/-- The mixed outer sine phases give exactly the intended limiting sine
columns when the centered hidden curve is replaced by the identity. -/
theorem mixedReferenceCosineFiveIdealSineMode_eq_outerPhaseLimit
    (k : Fin 5) (x : ℝ) :
    Real.sin (mixedReferenceCosineFiveOuterPhase k +
      mixedReferenceCosineFiveOuterFrequency k * x) =
      mixedReferenceCosineFiveIdealSineMode k x := by
  fin_cases k <;>
    simp [mixedReferenceCosineFiveOuterPhase, mixedReferenceCosineFiveOuterFrequency,
      mixedReferenceCosineFiveIdealSineMode, Real.sin_add, Real.sin_pi_div_four,
      Real.cos_pi_div_four]

/-- The corresponding outer-phase derivatives give the intended limiting
cosine reference rows. -/
theorem mixedReferenceCosineFiveIdealCosineMode_eq_outerPhaseLimit
    (k : Fin 5) (x : ℝ) :
    Real.cos (mixedReferenceCosineFiveOuterPhase k +
      mixedReferenceCosineFiveOuterFrequency k * x) =
      mixedReferenceCosineFiveIdealCosineMode k x := by
  fin_cases k <;>
    simp [mixedReferenceCosineFiveOuterPhase, mixedReferenceCosineFiveOuterFrequency,
      mixedReferenceCosineFiveIdealCosineMode, Real.cos_add, Real.sin_pi_div_four,
      Real.cos_pi_div_four]

/-- At Taylor degree one, the literal frozen sine feature of the raw witness
is already its intended Fourier sine column. -/
theorem outerWeightMatrixEnvironmentFrozenHiddenTaylorSineFeature_mixedReferenceCosineFiveWitness
    {epsilon : ℝ} (hepsilon : epsilon ≠ 0) (k : Fin 5) (x : ℝ) :
    outerWeightMatrixEnvironmentFrozenHiddenTaylorSineFeature 5 1 1
        (outerWeightMatrixEnvironmentTuple 5 1 (mixedReferenceCosineFiveWitnessSample epsilon))
        (initializationOuterWeightMatrix 5 1 (mixedReferenceCosineFiveWitnessSample epsilon)) k x =
      mixedReferenceCosineFiveIdealSineMode k x := by
  rw [outerWeightMatrixEnvironmentFrozenHiddenTaylorSineFeature_apply,
    outerPhaseHiddenTaylorCandidate_mixedReferenceCosineFiveWitnessSample_one hepsilon]
  exact mixedReferenceCosineFiveIdealSineMode_eq_outerPhaseLimit k x

/-- At Taylor degree one, the literal frozen cosine feature of the raw witness
is already its intended Fourier cosine row. -/
theorem outerWeightMatrixEnvironmentFrozenHiddenTaylorCosineFeature_mixedReferenceCosineFiveWitness
    {epsilon : ℝ} (hepsilon : epsilon ≠ 0) (k : Fin 5) (x : ℝ) :
    outerWeightMatrixEnvironmentFrozenHiddenTaylorCosineFeature 5 1 1
        (outerWeightMatrixEnvironmentTuple 5 1 (mixedReferenceCosineFiveWitnessSample epsilon))
        (initializationOuterWeightMatrix 5 1 (mixedReferenceCosineFiveWitnessSample epsilon)) k x =
      mixedReferenceCosineFiveIdealCosineMode k x := by
  rw [outerWeightMatrixEnvironmentFrozenHiddenTaylorCosineFeature_apply,
    outerPhaseHiddenTaylorCandidate_mixedReferenceCosineFiveWitnessSample_one hepsilon]
  exact mixedReferenceCosineFiveIdealCosineMode_eq_outerPhaseLimit k x

/-- The common nonzero scalar multiplying the bounded coefficient matrix in
the literal compactified reference-cosine minor. -/
def mixedReferenceCosineFiveRawCoefficientScalar (epsilon : ℝ) : ℝ :=
  Real.sqrt (1 / 3 : ℝ) * (Real.sqrt 5)⁻¹ * (Real.sqrt 5)⁻¹ *
    (Real.cos (mixedReferenceCosineFiveInnerPhase epsilon) * Real.sin epsilon)

/-- Every literal reference-cosine coefficient at the mixed witness factors
into its explicit chord scalar and one bounded Fourier integral. -/
theorem frozenHiddenTaylorConditionalReferenceCosineCompactifiedCoefficient_mixedReferenceCosineFiveWitness
    {epsilon : ℝ} (hepsilon : epsilon ≠ 0) (i k : Fin 5) :
    frozenHiddenTaylorConditionalReferenceCosineCompactifiedCoefficient
        (n := 5) (r := 1) (M := 1) 1 (-1)
        (nonAmplitudeEnvironmentTuple 5 1 (mixedReferenceCosineFiveWitnessSample epsilon)) i k =
      Real.sqrt (1 / 3 : ℝ) * (Real.sqrt 5)⁻¹ * (Real.sqrt 5)⁻¹ *
        (Real.cos (mixedReferenceCosineFiveInnerPhase epsilon) * Real.sin epsilon) *
          ∫ t, mixedReferenceCosineFiveIdealCosineMode i t *
            mixedReferenceCosineFiveIdealSineMode k t *
              mixedReferenceCosineFiveInnerFeature epsilon t ∂normalizedIntervalMeasure := by
  unfold frozenHiddenTaylorConditionalReferenceCosineCompactifiedCoefficient
  simp_rw [outerWeightMatrixEnvironmentFrozenHiddenTaylorCosineFeature_apply_eq_nonAmplitudeEnvironmentLift
      (mixedReferenceCosineFiveWitnessSample epsilon) 1 i,
    outerWeightMatrixEnvironmentFrozenHiddenTaylorCosineFeature_mixedReferenceCosineFiveWitness
      hepsilon i,
    outerWeightMatrixEnvironmentFrozenHiddenTaylorSineFeature_apply_eq_nonAmplitudeEnvironmentLift
      (mixedReferenceCosineFiveWitnessSample epsilon) 1 k,
    outerWeightMatrixEnvironmentFrozenHiddenTaylorSineFeature_mixedReferenceCosineFiveWitness
      hepsilon k,
    nonAmplitudeEnvironmentCompactifiedChordSection_mixedReferenceCosineFiveWitnessSample epsilon]
  rw [show (fun t ↦ mixedReferenceCosineFiveIdealCosineMode i t *
      mixedReferenceCosineFiveIdealSineMode k t *
        ((Real.cos (mixedReferenceCosineFiveInnerPhase epsilon) * Real.sin epsilon) *
          mixedReferenceCosineFiveInnerFeature epsilon t)) =
      fun t ↦ (Real.cos (mixedReferenceCosineFiveInnerPhase epsilon) * Real.sin epsilon) *
        (mixedReferenceCosineFiveIdealCosineMode i t *
          mixedReferenceCosineFiveIdealSineMode k t *
            mixedReferenceCosineFiveInnerFeature epsilon t) by
      funext t
      ring,
    integral_const_mul]
  ring

/-- At degree one and width five, the literal selected reference-cosine minor
is exactly the scalar multiple of the bounded coefficient matrix. -/
theorem frozenHiddenTaylorConditionalReferenceCosineFiveRowMinorMatrix_mixedReferenceCosineFiveWitness
    {epsilon : ℝ} (hepsilon : epsilon ≠ 0) :
    frozenHiddenTaylorConditionalReferenceCosineFiveRowMinorMatrix
        (n := 5) (r := 1) (M := 1)
        (nonAmplitudeEnvironmentTuple 5 1 (mixedReferenceCosineFiveWitnessSample epsilon))
        (nonAmplitudeEnvironmentCompactifiedChordSection 5 1 1 (-1)
          (nonAmplitudeEnvironmentTuple 5 1 (mixedReferenceCosineFiveWitnessSample epsilon)))
        (continuous_nonAmplitudeEnvironmentCompactifiedChordSection 5 1 1 (-1)
          (nonAmplitudeEnvironmentTuple 5 1 (mixedReferenceCosineFiveWitnessSample epsilon))) id =
      mixedReferenceCosineFiveRawCoefficientScalar epsilon •
        mixedReferenceCosineFiveInnerCoefficientMatrix epsilon := by
  ext i k
  unfold frozenHiddenTaylorConditionalReferenceCosineFiveRowMinorMatrix
  simp only [Matrix.submatrix_apply, id_eq]
  rw [frozenHiddenTaylorConditionalAllCosineResidualAnalysisMatrix_apply_eq_compactifiedCoefficient,
    frozenHiddenTaylorConditionalReferenceCosineCompactifiedCoefficient_mixedReferenceCosineFiveWitness
      hepsilon i k]
  simp only [mixedReferenceCosineFiveRawCoefficientScalar,
    mixedReferenceCosineFiveInnerCoefficientMatrix, Matrix.smul_apply, smul_eq_mul]

/-- The raw scalar is nonzero at every positive scale below the chord-sign
threshold. -/
theorem mixedReferenceCosineFiveRawCoefficientScalar_ne_zero
    {epsilon : ℝ} (hepsilon : 0 < epsilon) (hepsilon_small : epsilon < Real.pi / 4) :
    mixedReferenceCosineFiveRawCoefficientScalar epsilon ≠ 0 := by
  have hsqrt_three : Real.sqrt (1 / 3 : ℝ) ≠ 0 :=
    (Real.sqrt_pos.2 (by norm_num)).ne'
  have hsqrt_five : Real.sqrt 5 ≠ 0 := (Real.sqrt_pos.2 (by norm_num)).ne'
  unfold mixedReferenceCosineFiveRawCoefficientScalar
  have hleft : Real.sqrt (1 / 3 : ℝ) * (Real.sqrt 5)⁻¹ * (Real.sqrt 5)⁻¹ ≠ 0 := by
    exact mul_ne_zero (mul_ne_zero hsqrt_three (inv_ne_zero hsqrt_five))
      (inv_ne_zero hsqrt_five)
  exact mul_ne_zero hleft
    (mixedReferenceCosineFiveChordScalar_pos hepsilon hepsilon_small).ne'

/-- The literal selected coefficient matrix is nonsingular at every scale
where the bounded coefficient matrix is nonsingular. -/
theorem det_frozenHiddenTaylorConditionalReferenceCosineFiveRowMinorMatrix_mixedReferenceCosineFiveWitness_ne_zero
    {epsilon : ℝ} (hepsilon : 0 < epsilon) (hepsilon_small : epsilon < Real.pi / 4)
    (hcoefficient : (mixedReferenceCosineFiveInnerCoefficientMatrix epsilon).det ≠ 0) :
    (frozenHiddenTaylorConditionalReferenceCosineFiveRowMinorMatrix
      (n := 5) (r := 1) (M := 1)
      (nonAmplitudeEnvironmentTuple 5 1 (mixedReferenceCosineFiveWitnessSample epsilon))
      (nonAmplitudeEnvironmentCompactifiedChordSection 5 1 1 (-1)
        (nonAmplitudeEnvironmentTuple 5 1 (mixedReferenceCosineFiveWitnessSample epsilon)))
      (continuous_nonAmplitudeEnvironmentCompactifiedChordSection 5 1 1 (-1)
        (nonAmplitudeEnvironmentTuple 5 1 (mixedReferenceCosineFiveWitnessSample epsilon))) id).det ≠ 0 := by
  rw [frozenHiddenTaylorConditionalReferenceCosineFiveRowMinorMatrix_mixedReferenceCosineFiveWitness
    (ne_of_gt hepsilon), Matrix.det_smul]
  exact mul_ne_zero
    (pow_ne_zero _ (mixedReferenceCosineFiveRawCoefficientScalar_ne_zero hepsilon hepsilon_small))
    hcoefficient

/-- The literal five-row Gram determinant is positive at such a scale. -/
theorem det_frozenHiddenTaylorConditionalReferenceCosineFiveRowMinorGram_mixedReferenceCosineFiveWitness_pos
    {epsilon : ℝ} (hepsilon : 0 < epsilon) (hepsilon_small : epsilon < Real.pi / 4)
    (hcoefficient : (mixedReferenceCosineFiveInnerCoefficientMatrix epsilon).det ≠ 0) :
    0 < (frozenHiddenTaylorConditionalReferenceCosineFiveRowMinorGram
      (n := 5) (r := 1) (M := 1)
      (nonAmplitudeEnvironmentTuple 5 1 (mixedReferenceCosineFiveWitnessSample epsilon))
      (nonAmplitudeEnvironmentCompactifiedChordSection 5 1 1 (-1)
        (nonAmplitudeEnvironmentTuple 5 1 (mixedReferenceCosineFiveWitnessSample epsilon)))
      (continuous_nonAmplitudeEnvironmentCompactifiedChordSection 5 1 1 (-1)
        (nonAmplitudeEnvironmentTuple 5 1 (mixedReferenceCosineFiveWitnessSample epsilon))) id).det := by
  rw [frozenHiddenTaylorConditionalReferenceCosineFiveRowMinorGram, Matrix.det_mul,
    Matrix.det_transpose]
  exact mul_self_pos.mpr
    (det_frozenHiddenTaylorConditionalReferenceCosineFiveRowMinorMatrix_mixedReferenceCosineFiveWitness_ne_zero
      hepsilon hepsilon_small hcoefficient)

/-- The mixed sample has a genuine positive literal width-five minor at one
small positive scale. -/
theorem exists_mixedReferenceCosineFiveWitness_positive_literal_minor :
    ∃ epsilon : ℝ, 0 < epsilon ∧ epsilon < Real.pi / 4 ∧
      epsilon + Real.pi / 4 < 1 ∧
        0 < (frozenHiddenTaylorConditionalReferenceCosineFiveRowMinorGram
          (n := 5) (r := 1) (M := 1)
          (nonAmplitudeEnvironmentTuple 5 1 (mixedReferenceCosineFiveWitnessSample epsilon))
          (nonAmplitudeEnvironmentCompactifiedChordSection 5 1 1 (-1)
            (nonAmplitudeEnvironmentTuple 5 1 (mixedReferenceCosineFiveWitnessSample epsilon)))
          (continuous_nonAmplitudeEnvironmentCompactifiedChordSection 5 1 1 (-1)
            (nonAmplitudeEnvironmentTuple 5 1 (mixedReferenceCosineFiveWitnessSample epsilon))) id).det := by
  obtain ⟨epsilon, hepsilon, hepsilon_small, hepsilon_phase, hcoefficient⟩ :=
    exists_mixedReferenceCosineFiveInnerCoefficientMatrix_det_ne_zero
  refine ⟨epsilon, hepsilon, hepsilon_small, hepsilon_phase, ?_⟩
  exact det_frozenHiddenTaylorConditionalReferenceCosineFiveRowMinorGram_mixedReferenceCosineFiveWitness_pos
    hepsilon hepsilon_small hcoefficient

/-- The mixed witness lies in the support interior of the initialized
non-amplitude law and therefore gives a positive-probability adaptive base
minor event at width five.  It is not a width-uniform mass estimate. -/
theorem exists_pos_measure_mixedReferenceCosineFiveAdaptiveMinorEvent :
    ∃ delta > 0,
      0 < ((initializationProbabilitySpace 5 1 :
        Measure (InitializationCoordinate 5 1 → ℝ)).map (nonAmplitudeEnvironmentTuple 5 1))
        (frozenHiddenTaylorConditionalReferenceCosineAdaptiveFiveRowMinorDetEvent
          (n := 5) (r := 1) (M := 1) 1 (-1) delta) := by
  obtain ⟨epsilon, hepsilon, hepsilon_small, hepsilon_phase, hminor⟩ :=
    exists_mixedReferenceCosineFiveWitness_positive_literal_minor
  apply exists_pos_measure_map_adaptiveFiveRowMinorDetEvent_of_interior_positive_minor
    (n := 5) (r := 1) (M := 1) (z := mixedReferenceCosineFiveWitnessSample epsilon)
    (by norm_num) (by norm_num) 1 (-1)
  · intro j
    change epsilon ∈ Set.Ioo (-1 : ℝ) 1
    constructor <;> nlinarith [Real.pi_pos, Real.pi_lt_four]
  · intro j
    change Real.pi / 4 + epsilon ∈ Set.Ioo (-1 : ℝ) 1
    constructor <;> nlinarith [Real.pi_pos]
  · intro j
    fin_cases j <;>
      simp [mixedReferenceCosineFiveWitnessSample, mixedReferenceCosineFiveOuterPhase,
        Set.mem_Ioo] <;>
      first
      | exact Real.pi_pos
      | (constructor <;> nlinarith [Real.pi_pos])
  · refine ⟨id, Function.injective_id, ?_⟩
    exact hminor

/-- The same literal witness supplies a compact positive-mass base set with
one adaptive determinant floor.  Its mass is qualitative and width-five only. -/
theorem exists_pos_measure_compact_mixedReferenceCosineFiveAdaptiveMinorEvent :
    ∃ delta > 0, ∃ K : Set (NonAmplitudeEnvironment 5 1), IsCompact K ∧
      0 < ((initializationProbabilitySpace 5 1 :
        Measure (InitializationCoordinate 5 1 → ℝ)).map (nonAmplitudeEnvironmentTuple 5 1)) K ∧
      K ⊆ frozenHiddenTaylorConditionalReferenceCosineAdaptiveFiveRowMinorDetEvent
        (n := 5) (r := 1) (M := 1) 1 (-1) delta := by
  obtain ⟨epsilon, hepsilon, hepsilon_small, hepsilon_phase, hminor⟩ :=
    exists_mixedReferenceCosineFiveWitness_positive_literal_minor
  apply exists_pos_measure_compact_map_adaptiveFiveRowMinorDetEvent_of_interior_positive_minor
    (n := 5) (r := 1) (M := 1) (z := mixedReferenceCosineFiveWitnessSample epsilon)
    (by norm_num) (by norm_num) 1 (-1)
  · intro j
    change epsilon ∈ Set.Ioo (-1 : ℝ) 1
    constructor <;> nlinarith [Real.pi_pos, Real.pi_lt_four]
  · intro j
    change Real.pi / 4 + epsilon ∈ Set.Ioo (-1 : ℝ) 1
    constructor <;> nlinarith [Real.pi_pos]
  · intro j
    fin_cases j <;>
      simp [mixedReferenceCosineFiveWitnessSample, mixedReferenceCosineFiveOuterPhase,
        Set.mem_Ioo] <;>
      first
      | exact Real.pi_pos
      | (constructor <;> nlinarith [Real.pi_pos])
  · refine ⟨id, Function.injective_id, ?_⟩
    exact hminor

end

end MMNNTrain
