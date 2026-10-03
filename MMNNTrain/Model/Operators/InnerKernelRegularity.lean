import MMNNTrain.Model.Operators.InnerKernel
import MMNNTrain.Model.Calculus.ResidualRegularity
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
Reusable joint-continuity, arbitrary-order frequency-controlled derivative
jets, and compact-source integrability for the finite inner kernel. These are
qualitative inputs for the exact-kick Sobolev step and later integral-operator
arguments; they make no width or concentration assertion.
-/

namespace MMNNTrain

open MeasureTheory

noncomputable section

/-- The explicit arbitrary-order derivative of one fixed sine feature. -/
def innerFeatureDerivativeJet {n r : ℕ} (fixed : FixedParameters n r)
    (j : Fin n) (q : ℕ) (x : ℝ) : ℝ :=
  fixed.innerFrequency j ^ q * iteratedDeriv q Real.sin
    (fixed.innerFrequency j * x + fixed.innerPhase j)

private theorem iteratedDeriv_affine_sine {n r : ℕ}
    (fixed : FixedParameters n r) (j : Fin n) (q : ℕ) :
    iteratedDeriv q (innerFeature fixed j) = innerFeatureDerivativeJet fixed j q := by
  let w := fixed.innerFrequency j
  let b := fixed.innerPhase j
  funext x
  change iteratedDeriv q (fun t : ℝ => Real.sin (w * t + b)) x =
    w ^ q * iteratedDeriv q Real.sin (w * x + b)
  by_cases hw : w = 0
  · rw [hw]
    cases q with
    | zero => simp
    | succ q => simp [iteratedDeriv_const]
  · have hphase : (fun t : ℝ => Real.sin (w * t + b)) =
        fun t => Real.sin (w * (t + b / w)) := by
      funext t
      congr 1
      field_simp [hw]
    rw [hphase]
    change iteratedDeriv q (fun t : ℝ => Real.sin (w * (t + b / w))) x = _
    rw [iteratedDeriv_comp_add_const (n := q) (f := fun u => Real.sin (w * u))
      (s := b / w)]
    rw [iteratedDeriv_comp_const_mul (n := q) (f := Real.sin) Real.contDiff_sin w]
    field_simp [hw]

/-- Mathlib's iterated derivative of the fixed sine feature agrees with the
explicit arbitrary-order affine-composition jet. -/
theorem iteratedDeriv_innerFeature_eq_derivativeJet {n r : ℕ}
    (fixed : FixedParameters n r) (j : Fin n) (q : ℕ) :
    iteratedDeriv q (innerFeature fixed j) = innerFeatureDerivativeJet fixed j q :=
  iteratedDeriv_affine_sine fixed j q

/-- All arbitrary-order derivatives of a unit-frequency inner sine feature
retain the elementary unit bound. -/
theorem abs_iteratedDeriv_innerFeature_le_one {n r : ℕ}
    (fixed : FixedParameters n r) (j : Fin n) (q : ℕ)
    (hfrequency : |fixed.innerFrequency j| ≤ 1) (x : ℝ) :
    |iteratedDeriv q (innerFeature fixed j) x| ≤ 1 := by
  rw [iteratedDeriv_innerFeature_eq_derivativeJet]
  rw [innerFeatureDerivativeJet, abs_mul, abs_pow]
  exact mul_le_one₀
    (pow_le_one₀ (abs_nonneg _) hfrequency) (abs_nonneg _)
    (Real.abs_iteratedDeriv_sin_le_one q _)

/-- For every positive derivative order, a unit-frequency normalized inner
kernel section has absolute value at most one. -/
theorem abs_iteratedDeriv_innerKernel_le_one_of_unitFrequency {n r : ℕ}
    (fixed : FixedParameters n r) (hn : 0 < n)
    (hfrequency : ∀ j, |fixed.innerFrequency j| ≤ 1) (q : ℕ) (hq : 0 < q)
    (x z : ℝ) :
    |iteratedDeriv q (fun t ↦ innerKernel fixed t z) x| ≤ 1 := by
  have hnReal : 0 < (n : ℝ) := by exact_mod_cast hn
  have hterms : ∀ j ∈ Finset.univ,
      ContDiffAt ℝ q (fun t : ℝ => innerFeature fixed j t * innerFeature fixed j z) x := by
    intro j hj
    change ContDiffAt ℝ q (fun t : ℝ =>
      Real.sin (fixed.innerFrequency j * t + fixed.innerPhase j) * innerFeature fixed j z) x
    fun_prop
  have hformula : iteratedDeriv q (fun t ↦ innerKernel fixed t z) x =
      (1 / (n : ℝ)) * ∑ j,
        iteratedDeriv q (innerFeature fixed j) x * innerFeature fixed j z := by
    change iteratedDeriv q (fun t ↦
      (1 / (n : ℝ)) * (1 + ∑ j,
        innerFeature fixed j t * innerFeature fixed j z)) x = _
    rw [iteratedDeriv_const_mul_field, iteratedDeriv_const_add hq]
    rw [iteratedDeriv_fun_sum hterms]
    simp only [iteratedDeriv_mul_const_field]
  rw [hformula, abs_mul, abs_of_pos (one_div_pos.mpr hnReal)]
  have hterm (j : Fin n) :
      |iteratedDeriv q (innerFeature fixed j) x * innerFeature fixed j z| ≤ 1 := by
    rw [abs_mul]
    exact mul_le_one₀ (abs_iteratedDeriv_innerFeature_le_one fixed j q (hfrequency j) x)
      (abs_nonneg _) (abs_innerFeature_le_one fixed j z)
  have hsum : |∑ j, iteratedDeriv q (innerFeature fixed j) x * innerFeature fixed j z| ≤
      (n : ℝ) := by
    calc
      _ ≤ ∑ j, |iteratedDeriv q (innerFeature fixed j) x * innerFeature fixed j z| :=
        Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _j : Fin n, (1 : ℝ) := Finset.sum_le_sum fun j _ ↦ hterm j
      _ = (n : ℝ) := by simp
  calc
    1 / (n : ℝ) *
        |∑ j, iteratedDeriv q (innerFeature fixed j) x * innerFeature fixed j z| ≤
        (1 / (n : ℝ)) * (n : ℝ) :=
      mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = 1 := by field_simp

/-- The unnormalized inner-feature kernel is jointly continuous in its two
source variables. -/
theorem continuous_innerKernelNumerator_joint {n r : ℕ}
    (fixed : FixedParameters n r) :
    Continuous (fun z : ℝ × ℝ => innerKernelNumerator fixed z.1 z.2) := by
  unfold innerKernelNumerator
  apply continuous_const.add
  exact continuous_finsetSum Finset.univ fun j _ =>
    ((continuous_innerFeature fixed j).comp continuous_fst).mul
      ((continuous_innerFeature fixed j).comp continuous_snd)

/-- The width-normalized inner kernel is jointly continuous in its two
source variables. -/
theorem continuous_innerKernel_joint {n r : ℕ} (fixed : FixedParameters n r) :
    Continuous (fun z : ℝ × ℝ => innerKernel fixed z.1 z.2) := by
  unfold innerKernel
  exact continuous_const.mul (continuous_innerKernelNumerator_joint fixed)

/-- Fixing the second source variable preserves continuity of the numerator
in the first source variable. -/
theorem continuous_innerKernelNumerator_left {n r : ℕ}
    (fixed : FixedParameters n r) (y : ℝ) :
    Continuous (fun x => innerKernelNumerator fixed x y) := by
  simpa only [Function.comp_def, id_eq] using
    (continuous_innerKernelNumerator_joint fixed).comp
      (continuous_id.prodMk continuous_const)

/-- Fixing the first source variable preserves continuity of the numerator
in the second source variable. -/
theorem continuous_innerKernelNumerator_right {n r : ℕ}
    (fixed : FixedParameters n r) (x : ℝ) :
    Continuous (fun y => innerKernelNumerator fixed x y) := by
  simpa only [Function.comp_def, id_eq] using
    (continuous_innerKernelNumerator_joint fixed).comp
      (continuous_const.prodMk continuous_id)

/-- Fixing the second source variable preserves continuity of the normalized
kernel in the first source variable. -/
theorem continuous_innerKernel_left {n r : ℕ} (fixed : FixedParameters n r)
    (y : ℝ) : Continuous (fun x => innerKernel fixed x y) := by
  simpa only [Function.comp_def, id_eq] using
    (continuous_innerKernel_joint fixed).comp
      (continuous_id.prodMk continuous_const)

/-- Fixing the first source variable preserves continuity of the normalized
kernel in the second source variable. -/
theorem continuous_innerKernel_right {n r : ℕ} (fixed : FixedParameters n r)
    (x : ℝ) : Continuous (fun y => innerKernel fixed x y) := by
  simpa only [Function.comp_def, id_eq] using
    (continuous_innerKernel_joint fixed).comp
      (continuous_const.prodMk continuous_id)

/-- For each fixed second argument, the numerator is integrable in the first
source variable for the normalized interval measure. -/
theorem integrable_innerKernelNumerator_left_normalizedIntervalMeasure
    {n r : ℕ} (fixed : FixedParameters n r) (y : ℝ) :
    Integrable (fun x => innerKernelNumerator fixed x y)
      normalizedIntervalMeasure := by
  rw [normalizedIntervalMeasure]
  exact (continuous_innerKernelNumerator_left fixed y).integrableOn_Icc.smul_measure
    (by norm_num)

/-- For each fixed first argument, the numerator is integrable in the second
source variable for the normalized interval measure. -/
theorem integrable_innerKernelNumerator_right_normalizedIntervalMeasure
    {n r : ℕ} (fixed : FixedParameters n r) (x : ℝ) :
    Integrable (fun y => innerKernelNumerator fixed x y)
      normalizedIntervalMeasure := by
  rw [normalizedIntervalMeasure]
  exact (continuous_innerKernelNumerator_right fixed x).integrableOn_Icc.smul_measure
    (by norm_num)

/-- For each fixed second argument, the normalized kernel is integrable in
the first source variable for the normalized interval measure. -/
theorem integrable_innerKernel_left_normalizedIntervalMeasure {n r : ℕ}
    (fixed : FixedParameters n r) (y : ℝ) :
    Integrable (fun x => innerKernel fixed x y) normalizedIntervalMeasure := by
  rw [normalizedIntervalMeasure]
  exact (continuous_innerKernel_left fixed y).integrableOn_Icc.smul_measure
    (by norm_num)

/-- For each fixed first argument, the normalized kernel is integrable in the
second source variable for the normalized interval measure. -/
theorem integrable_innerKernel_right_normalizedIntervalMeasure {n r : ℕ}
    (fixed : FixedParameters n r) (x : ℝ) :
    Integrable (fun y => innerKernel fixed x y) normalizedIntervalMeasure := by
  rw [normalizedIntervalMeasure]
  exact (continuous_innerKernel_right fixed x).integrableOn_Icc.smul_measure
    (by norm_num)

end

end MMNNTrain
