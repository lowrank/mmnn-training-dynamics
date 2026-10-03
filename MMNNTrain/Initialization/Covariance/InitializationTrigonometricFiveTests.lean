import MMNNTrain.Initialization.Conditioning.Amplitudes.InitializationAmplitudeFiniteAnalysis
import MMNNTrain.Model.Target.TrigonometricCrossOrthogonality
import MMNNTrain.Model.Target.TrigonometricMeanZero

/-!
An explicit orthonormal five-test family for the initialized residual shell.

The residual small-ball argument only needs five deterministic orthonormal
normalized-`L²` tests; it does not require the polynomial-compression family.
Using the constant function and the first two real Fourier modes reuses the
project's exact interval orthogonality identities and avoids making the
shifted-Legendre orthonormality calculation a prerequisite of this shell.
-/

namespace MMNNTrain

open MeasureTheory ProbabilityTheory

noncomputable section

/-- The constant and first two real Fourier modes, scaled for the normalized
source measure on `[-1, 1]`. -/
def trigonometricFiveTest (j : Fin 5) : ℝ → ℝ :=
  ![fun _ ↦ 1,
    fun x ↦ Real.sqrt 2 * Real.cos (Real.pi * x),
    fun x ↦ Real.sqrt 2 * Real.sin (Real.pi * x),
    fun x ↦ Real.sqrt 2 * Real.cos (Real.pi * 2 * x),
    fun x ↦ Real.sqrt 2 * Real.sin (Real.pi * 2 * x)] j

@[simp] theorem trigonometricFiveTest_zero :
    trigonometricFiveTest 0 = fun _x : ℝ ↦ 1 := rfl

@[simp] theorem trigonometricFiveTest_one :
    trigonometricFiveTest 1 = fun x : ℝ ↦ Real.sqrt 2 * Real.cos (Real.pi * x) := rfl

@[simp] theorem trigonometricFiveTest_two :
    trigonometricFiveTest 2 = fun x : ℝ ↦ Real.sqrt 2 * Real.sin (Real.pi * x) := rfl

@[simp] theorem trigonometricFiveTest_three :
    trigonometricFiveTest 3 = fun x : ℝ ↦ Real.sqrt 2 * Real.cos (Real.pi * 2 * x) := rfl

@[simp] theorem trigonometricFiveTest_four :
    trigonometricFiveTest 4 = fun x : ℝ ↦ Real.sqrt 2 * Real.sin (Real.pi * 2 * x) := rfl

/-- Each fixed trigonometric test is continuous. -/
theorem continuous_trigonometricFiveTest (j : Fin 5) :
    Continuous (trigonometricFiveTest j) := by
  fin_cases j
  · change Continuous (fun _x : ℝ ↦ 1)
    fun_prop
  · change Continuous (fun x : ℝ ↦ Real.sqrt 2 * Real.cos (Real.pi * x))
    fun_prop
  · change Continuous (fun x : ℝ ↦ Real.sqrt 2 * Real.sin (Real.pi * x))
    fun_prop
  · change Continuous (fun x : ℝ ↦ Real.sqrt 2 * Real.cos (Real.pi * 2 * x))
    fun_prop
  · change Continuous (fun x : ℝ ↦ Real.sqrt 2 * Real.sin (Real.pi * 2 * x))
    fun_prop

/-- Each fixed trigonometric test belongs to normalized source `L²`. -/
theorem trigonometricFiveTest_memLpTwo (j : Fin 5) :
    MemLp (trigonometricFiveTest j) 2 normalizedIntervalMeasure := by
  rw [memLp_two_iff_integrable_sq
    (continuous_trigonometricFiveTest j).aestronglyMeasurable]
  rw [normalizedIntervalMeasure]
  exact ((continuous_trigonometricFiveTest j).pow 2).integrableOn_Icc
    |>.smul_measure (by norm_num)

/-- The normalized-`L²` representative of the `j`th trigonometric test. -/
def trigonometricFiveTestL2 (j : Fin 5) : Lp ℝ 2 normalizedIntervalMeasure :=
  (trigonometricFiveTest_memLpTwo j).toLp (trigonometricFiveTest j)

/-- The `L²` trigonometric representative agrees almost everywhere with its
continuous pointwise function. -/
theorem trigonometricFiveTestL2_coeFn_ae (j : Fin 5) :
    trigonometricFiveTestL2 j =ᵐ[normalizedIntervalMeasure] trigonometricFiveTest j :=
  (trigonometricFiveTest_memLpTwo j).coeFn_toLp

/-- The deterministic five-dimensional trigonometric residual-test family. -/
def trigonometricFiveTests : Fin 5 → Lp ℝ 2 normalizedIntervalMeasure :=
  fun j ↦ trigonometricFiveTestL2 j

/-- The same fixed tests for every hidden-response coordinate. -/
def trigonometricFiveResponseTests (r : ℕ) :
    Fin r → Fin 5 → Lp ℝ 2 normalizedIntervalMeasure :=
  fun _ ↦ trigonometricFiveTests

/-- Fixed five-mode Fourier analysis of the initialized amplitude field has
the existing finite-dimensional Gaussian law. -/
theorem initialization_outputAmplitudeVector_hasGaussianLaw_trigonometricFiveAnalysis
    {n r : ℕ} (e : NonAmplitudeEnvironment n r) :
    HasGaussianLaw (fun z ↦
      initialAmplitudeCoefficientPairContinuousLinearMap e trigonometricFiveTests
        (trigonometricFiveResponseTests r)
        (initializationOutputAmplitudeVector n r z))
      (initializationProbabilitySpace n r :
        Measure (InitializationCoordinate n r → ℝ)) :=
  initialization_outputAmplitudeVector_hasGaussianLaw_finiteAnalysis e
    trigonometricFiveTests (trigonometricFiveResponseTests r)

/-- Pairing two trigonometric tests reduces to their pointwise normalized
source integral. -/
private theorem inner_trigonometricFiveTestL2_eq_integral (i j : Fin 5) :
    inner ℝ (trigonometricFiveTestL2 i) (trigonometricFiveTestL2 j) =
      ∫ x, trigonometricFiveTest j x * trigonometricFiveTest i x
        ∂normalizedIntervalMeasure := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [trigonometricFiveTestL2_coeFn_ae i,
    trigonometricFiveTestL2_coeFn_ae j] with x hi hj
  simp only [hi, hj, RCLike.inner_apply, conj_trivial]

private theorem normalized_integral_sqrtTwo_mul_eq_zero (f : ℝ → ℝ)
    (hf : (∫ x, f x ∂normalizedIntervalMeasure) = 0) :
    (∫ x, Real.sqrt 2 * f x ∂normalizedIntervalMeasure) = 0 := by
  rw [integral_const_mul, hf, mul_zero]

private theorem normalized_integral_sqrtTwo_mul_sqrtTwo_eq_zero
    (f g : ℝ → ℝ)
    (hfg : (∫ x, f x * g x ∂normalizedIntervalMeasure) = 0) :
    (∫ x, (Real.sqrt 2 * f x) * (Real.sqrt 2 * g x)
      ∂normalizedIntervalMeasure) = 0 := by
  have hsqrt : Real.sqrt 2 * Real.sqrt 2 = (2 : ℝ) := by
    rw [← sq]
    exact Real.sq_sqrt (by norm_num)
  rw [show (fun x ↦ (Real.sqrt 2 * f x) * (Real.sqrt 2 * g x)) =
      fun x ↦ 2 * (f x * g x) by
        funext x
        rw [show Real.sqrt 2 * f x * (Real.sqrt 2 * g x) =
            (Real.sqrt 2 * Real.sqrt 2) * (f x * g x) by ring, hsqrt],
    integral_const_mul, hfg, mul_zero]

private theorem normalized_integral_sqrtTwo_mul_sq_eq_one (f : ℝ → ℝ)
    (hf : (∫ x, f x ^ 2 ∂normalizedIntervalMeasure) = 1 / 2) :
    (∫ x, (Real.sqrt 2 * f x) ^ 2 ∂normalizedIntervalMeasure) = 1 := by
  have hsqrt : Real.sqrt 2 * Real.sqrt 2 = (2 : ℝ) := by
    rw [← sq]
    exact Real.sq_sqrt (by norm_num)
  rw [show (fun x ↦ (Real.sqrt 2 * f x) ^ 2) = fun x ↦ 2 * f x ^ 2 by
      funext x
      rw [show (Real.sqrt 2 * f x) ^ 2 =
          (Real.sqrt 2 * Real.sqrt 2) * f x ^ 2 by ring, hsqrt],
    integral_const_mul, hf]
  norm_num

private theorem normalized_integral_scaledCos_eq_zero (m : ℕ) (hm : 0 < m) :
    (∫ x, Real.sqrt 2 * Real.cos (Real.pi * (m : ℝ) * x)
      ∂normalizedIntervalMeasure) = 0 := by
  apply normalized_integral_sqrtTwo_mul_eq_zero
  exact normalized_integral_cos_pi_nat_eq_zero m hm

private theorem normalized_integral_scaledSin_eq_zero (m : ℕ) (hm : 0 < m) :
    (∫ x, Real.sqrt 2 * Real.sin (Real.pi * (m : ℝ) * x)
      ∂normalizedIntervalMeasure) = 0 := by
  apply normalized_integral_sqrtTwo_mul_eq_zero
  exact normalized_integral_sin_pi_nat_eq_zero m hm

private theorem normalized_integral_scaledCos_sq_eq_one (m : ℕ) (hm : 0 < m) :
    (∫ x, (Real.sqrt 2 * Real.cos (Real.pi * (m : ℝ) * x)) ^ 2
      ∂normalizedIntervalMeasure) = 1 := by
  apply normalized_integral_sqrtTwo_mul_sq_eq_one
  exact normalized_integral_cos_pi_nat_sq m hm

private theorem normalized_integral_scaledSin_sq_eq_one (m : ℕ) (hm : 0 < m) :
    (∫ x, (Real.sqrt 2 * Real.sin (Real.pi * (m : ℝ) * x)) ^ 2
      ∂normalizedIntervalMeasure) = 1 := by
  apply normalized_integral_sqrtTwo_mul_sq_eq_one
  exact normalized_integral_sin_pi_nat_sq m hm

private theorem normalized_integral_scaledCos_mul_scaledCos_eq_zero
    (m n : ℕ) (hm : 0 < m) (hn : 0 < n) (hmn : m ≠ n) :
    (∫ x, (Real.sqrt 2 * Real.cos (Real.pi * (m : ℝ) * x)) *
      (Real.sqrt 2 * Real.cos (Real.pi * (n : ℝ) * x))
      ∂normalizedIntervalMeasure) = 0 := by
  apply normalized_integral_sqrtTwo_mul_sqrtTwo_eq_zero
  exact normalized_integral_cos_pi_nat_mul_cos_pi_nat_eq_zero m n hm hn hmn

private theorem normalized_integral_scaledSin_mul_scaledSin_eq_zero
    (m n : ℕ) (hm : 0 < m) (hn : 0 < n) (hmn : m ≠ n) :
    (∫ x, (Real.sqrt 2 * Real.sin (Real.pi * (m : ℝ) * x)) *
      (Real.sqrt 2 * Real.sin (Real.pi * (n : ℝ) * x))
      ∂normalizedIntervalMeasure) = 0 := by
  apply normalized_integral_sqrtTwo_mul_sqrtTwo_eq_zero
  exact normalized_integral_sin_pi_nat_mul_sin_pi_nat_eq_zero m n hm hn hmn

private theorem normalized_integral_scaledSin_mul_scaledCos_eq_zero (m n : ℕ) :
    (∫ x, (Real.sqrt 2 * Real.sin (Real.pi * (m : ℝ) * x)) *
      (Real.sqrt 2 * Real.cos (Real.pi * (n : ℝ) * x))
      ∂normalizedIntervalMeasure) = 0 := by
  apply normalized_integral_sqrtTwo_mul_sqrtTwo_eq_zero
  exact normalized_integral_sin_pi_nat_mul_cos_pi_nat_eq_zero m n

private theorem inner_trigonometricFiveTestL2_zero_one :
    inner ℝ (trigonometricFiveTestL2 0) (trigonometricFiveTestL2 1) = 0 := by
  rw [inner_trigonometricFiveTestL2_eq_integral]
  change (∫ x, (Real.sqrt 2 * Real.cos (Real.pi * x)) * 1
    ∂normalizedIntervalMeasure) = 0
  rw [show (fun x ↦ (Real.sqrt 2 * Real.cos (Real.pi * x)) * 1) =
      fun x ↦ Real.sqrt 2 * Real.cos (Real.pi * x) by funext x; ring]
  apply normalized_integral_sqrtTwo_mul_eq_zero
  simpa using normalized_integral_cos_pi_nat_eq_zero 1 (by norm_num)

/-- The five Fourier test representatives are an orthonormal family in the
normalized source `L²` space. -/
theorem orthonormal_trigonometricFiveTests :
    Orthonormal ℝ trigonometricFiveTests := by
  rw [orthonormal_iff_ite]
  intro i j
  change inner ℝ (trigonometricFiveTestL2 i) (trigonometricFiveTestL2 j) =
    if i = j then 1 else 0
  fin_cases i <;> fin_cases j
  · change inner ℝ (trigonometricFiveTestL2 0) (trigonometricFiveTestL2 0) = 1
    rw [inner_trigonometricFiveTestL2_eq_integral]
    change (∫ _x, (1 : ℝ) * 1 ∂normalizedIntervalMeasure) = 1
    simpa using normalized_integral_one
  · exact inner_trigonometricFiveTestL2_zero_one
  · rw [inner_trigonometricFiveTestL2_eq_integral]
    change (∫ x, (Real.sqrt 2 * Real.sin (Real.pi * x)) * 1
      ∂normalizedIntervalMeasure) = 0
    simpa [mul_one] using normalized_integral_scaledSin_eq_zero 1 (by norm_num)
  · rw [inner_trigonometricFiveTestL2_eq_integral]
    change (∫ x, (Real.sqrt 2 * Real.cos (Real.pi * 2 * x)) * 1
      ∂normalizedIntervalMeasure) = 0
    simpa [mul_one] using normalized_integral_scaledCos_eq_zero 2 (by norm_num)
  · rw [inner_trigonometricFiveTestL2_eq_integral]
    change (∫ x, (Real.sqrt 2 * Real.sin (Real.pi * 2 * x)) * 1
      ∂normalizedIntervalMeasure) = 0
    simpa [mul_one] using normalized_integral_scaledSin_eq_zero 2 (by norm_num)
  · rw [inner_trigonometricFiveTestL2_eq_integral]
    change (∫ x, 1 * (Real.sqrt 2 * Real.cos (Real.pi * x))
      ∂normalizedIntervalMeasure) = 0
    simpa using normalized_integral_scaledCos_eq_zero 1 (by norm_num)
  · rw [inner_trigonometricFiveTestL2_eq_integral]
    change (∫ x, (Real.sqrt 2 * Real.cos (Real.pi * x)) *
      (Real.sqrt 2 * Real.cos (Real.pi * x)) ∂normalizedIntervalMeasure) = 1
    simpa [pow_two] using normalized_integral_scaledCos_sq_eq_one 1 (by norm_num)
  · rw [inner_trigonometricFiveTestL2_eq_integral]
    change (∫ x, (Real.sqrt 2 * Real.sin (Real.pi * x)) *
      (Real.sqrt 2 * Real.cos (Real.pi * x)) ∂normalizedIntervalMeasure) = 0
    simpa using normalized_integral_scaledSin_mul_scaledCos_eq_zero 1 1
  · rw [inner_trigonometricFiveTestL2_eq_integral]
    change (∫ x, (Real.sqrt 2 * Real.cos (Real.pi * 2 * x)) *
      (Real.sqrt 2 * Real.cos (Real.pi * x)) ∂normalizedIntervalMeasure) = 0
    simpa using normalized_integral_scaledCos_mul_scaledCos_eq_zero 2 1
      (by norm_num) (by norm_num) (by norm_num)
  · rw [inner_trigonometricFiveTestL2_eq_integral]
    change (∫ x, (Real.sqrt 2 * Real.sin (Real.pi * 2 * x)) *
      (Real.sqrt 2 * Real.cos (Real.pi * x)) ∂normalizedIntervalMeasure) = 0
    simpa using normalized_integral_scaledSin_mul_scaledCos_eq_zero 2 1
  · rw [inner_trigonometricFiveTestL2_eq_integral]
    change (∫ x, 1 * (Real.sqrt 2 * Real.sin (Real.pi * x))
      ∂normalizedIntervalMeasure) = 0
    simpa using normalized_integral_scaledSin_eq_zero 1 (by norm_num)
  · rw [inner_trigonometricFiveTestL2_eq_integral]
    change (∫ x, (Real.sqrt 2 * Real.cos (Real.pi * x)) *
      (Real.sqrt 2 * Real.sin (Real.pi * x)) ∂normalizedIntervalMeasure) = 0
    simpa [mul_comm] using normalized_integral_scaledSin_mul_scaledCos_eq_zero 1 1
  · rw [inner_trigonometricFiveTestL2_eq_integral]
    change (∫ x, (Real.sqrt 2 * Real.sin (Real.pi * x)) *
      (Real.sqrt 2 * Real.sin (Real.pi * x)) ∂normalizedIntervalMeasure) = 1
    simpa [pow_two] using normalized_integral_scaledSin_sq_eq_one 1 (by norm_num)
  · rw [inner_trigonometricFiveTestL2_eq_integral]
    change (∫ x, (Real.sqrt 2 * Real.cos (Real.pi * 2 * x)) *
      (Real.sqrt 2 * Real.sin (Real.pi * x)) ∂normalizedIntervalMeasure) = 0
    simpa [mul_comm] using normalized_integral_scaledSin_mul_scaledCos_eq_zero 1 2
  · rw [inner_trigonometricFiveTestL2_eq_integral]
    change (∫ x, (Real.sqrt 2 * Real.sin (Real.pi * 2 * x)) *
      (Real.sqrt 2 * Real.sin (Real.pi * x)) ∂normalizedIntervalMeasure) = 0
    simpa using normalized_integral_scaledSin_mul_scaledSin_eq_zero 2 1
      (by norm_num) (by norm_num) (by norm_num)
  · rw [inner_trigonometricFiveTestL2_eq_integral]
    change (∫ x, 1 * (Real.sqrt 2 * Real.cos (Real.pi * 2 * x))
      ∂normalizedIntervalMeasure) = 0
    simpa using normalized_integral_scaledCos_eq_zero 2 (by norm_num)
  · rw [inner_trigonometricFiveTestL2_eq_integral]
    change (∫ x, (Real.sqrt 2 * Real.cos (Real.pi * x)) *
      (Real.sqrt 2 * Real.cos (Real.pi * 2 * x)) ∂normalizedIntervalMeasure) = 0
    simpa using normalized_integral_scaledCos_mul_scaledCos_eq_zero 1 2
      (by norm_num) (by norm_num) (by norm_num)
  · rw [inner_trigonometricFiveTestL2_eq_integral]
    change (∫ x, (Real.sqrt 2 * Real.sin (Real.pi * x)) *
      (Real.sqrt 2 * Real.cos (Real.pi * 2 * x)) ∂normalizedIntervalMeasure) = 0
    simpa using normalized_integral_scaledSin_mul_scaledCos_eq_zero 1 2
  · rw [inner_trigonometricFiveTestL2_eq_integral]
    change (∫ x, (Real.sqrt 2 * Real.cos (Real.pi * 2 * x)) *
      (Real.sqrt 2 * Real.cos (Real.pi * 2 * x)) ∂normalizedIntervalMeasure) = 1
    simpa [pow_two] using normalized_integral_scaledCos_sq_eq_one 2 (by norm_num)
  · rw [inner_trigonometricFiveTestL2_eq_integral]
    change (∫ x, (Real.sqrt 2 * Real.sin (Real.pi * 2 * x)) *
      (Real.sqrt 2 * Real.cos (Real.pi * 2 * x)) ∂normalizedIntervalMeasure) = 0
    simpa using normalized_integral_scaledSin_mul_scaledCos_eq_zero 2 2
  · rw [inner_trigonometricFiveTestL2_eq_integral]
    change (∫ x, 1 * (Real.sqrt 2 * Real.sin (Real.pi * 2 * x))
      ∂normalizedIntervalMeasure) = 0
    simpa using normalized_integral_scaledSin_eq_zero 2 (by norm_num)
  · rw [inner_trigonometricFiveTestL2_eq_integral]
    change (∫ x, (Real.sqrt 2 * Real.cos (Real.pi * x)) *
      (Real.sqrt 2 * Real.sin (Real.pi * 2 * x)) ∂normalizedIntervalMeasure) = 0
    simpa [mul_comm] using normalized_integral_scaledSin_mul_scaledCos_eq_zero 2 1
  · rw [inner_trigonometricFiveTestL2_eq_integral]
    change (∫ x, (Real.sqrt 2 * Real.sin (Real.pi * x)) *
      (Real.sqrt 2 * Real.sin (Real.pi * 2 * x)) ∂normalizedIntervalMeasure) = 0
    simpa using normalized_integral_scaledSin_mul_scaledSin_eq_zero 1 2
      (by norm_num) (by norm_num) (by norm_num)
  · rw [inner_trigonometricFiveTestL2_eq_integral]
    change (∫ x, (Real.sqrt 2 * Real.cos (Real.pi * 2 * x)) *
      (Real.sqrt 2 * Real.sin (Real.pi * 2 * x)) ∂normalizedIntervalMeasure) = 0
    simpa [mul_comm] using normalized_integral_scaledSin_mul_scaledCos_eq_zero 2 2
  · rw [inner_trigonometricFiveTestL2_eq_integral]
    change (∫ x, (Real.sqrt 2 * Real.sin (Real.pi * 2 * x)) *
      (Real.sqrt 2 * Real.sin (Real.pi * 2 * x)) ∂normalizedIntervalMeasure) = 1
    simpa [pow_two] using normalized_integral_scaledSin_sq_eq_one 2 (by norm_num)

end

end MMNNTrain
