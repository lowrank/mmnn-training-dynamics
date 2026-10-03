import MMNNTrain.Model.Operators.InnerKernelRegularity
import MMNNTrain.Model.Operators.InnerKernelCrossBounds
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
The derivative-valued diagonal section of the compactified inner-kernel chord.

This reusable scaffold supplies the literal diagonal definition from the
manuscript, its interval-average formula, and joint continuity of the
compactified endpoint chart and its finite jet.
-/

namespace MMNNTrain

open MeasureTheory

noncomputable section

/-- The derivative in the first source variable of the finite inner kernel. -/
def innerKernelLeftDerivative {n r : ℕ} (fixed : FixedParameters n r)
    (x z : ℝ) : ℝ :=
  (1 / (n : ℝ)) * ∑ j, (fixed.innerFrequency j *
    Real.cos (fixed.innerFrequency j * x + fixed.innerPhase j)) * innerFeature fixed j z

/-- The finite inner sine feature has its expected first-variable derivative. -/
theorem hasDerivAt_innerFeature {n r : ℕ} (fixed : FixedParameters n r)
    (j : Fin n) (x : ℝ) :
    HasDerivAt (innerFeature fixed j)
      (fixed.innerFrequency j * Real.cos (fixed.innerFrequency j * x + fixed.innerPhase j)) x := by
  have hlinear : HasDerivAt (fun t : ℝ ↦ fixed.innerFrequency j * t + fixed.innerPhase j)
      (fixed.innerFrequency j) x :=
    (hasDerivAt_const_mul (fixed.innerFrequency j)).add_const (fixed.innerPhase j)
  change HasDerivAt (fun t : ℝ ↦ Real.sin (fixed.innerFrequency j * t + fixed.innerPhase j))
    (fixed.innerFrequency j * Real.cos (fixed.innerFrequency j * x + fixed.innerPhase j)) x
  have hsin :=
    (Real.hasDerivAt_sin (fixed.innerFrequency j * x + fixed.innerPhase j)).comp x hlinear
  change HasDerivAt (fun t : ℝ ↦ Real.sin (fixed.innerFrequency j * t + fixed.innerPhase j))
    (Real.cos (fixed.innerFrequency j * x + fixed.innerPhase j) * fixed.innerFrequency j) x at hsin
  simpa [mul_comm] using hsin

/-- The explicit derivative section is the derivative of the kernel in its
first source variable. -/
theorem hasDerivAt_innerKernel_left {n r : ℕ} (fixed : FixedParameters n r)
    (x z : ℝ) :
    HasDerivAt (fun t ↦ innerKernel fixed t z) (innerKernelLeftDerivative fixed x z) x := by
  have hsum : HasDerivAt
      (fun t ↦ ∑ j, innerFeature fixed j t * innerFeature fixed j z)
      (∑ j, (fixed.innerFrequency j *
        Real.cos (fixed.innerFrequency j * x + fixed.innerPhase j)) * innerFeature fixed j z) x := by
    exact HasDerivAt.fun_sum fun j _ ↦
      (hasDerivAt_innerFeature fixed j x).mul_const (innerFeature fixed j z)
  unfold innerKernel innerKernelNumerator innerKernelLeftDerivative
  simpa [Function.comp_def, mul_add] using
    ((hasDerivAt_const (c := (1 : ℝ)) x).add hsum).const_mul (1 / (n : ℝ))

/-- The derivative formula in `deriv` form. -/
theorem deriv_innerKernel_left {n r : ℕ} (fixed : FixedParameters n r) (x z : ℝ) :
    deriv (fun t ↦ innerKernel fixed t z) x = innerKernelLeftDerivative fixed x z :=
  (hasDerivAt_innerKernel_left fixed x z).deriv

/-- The second derivative of the finite inner kernel in its first source
variable, written as a finite trigonometric sum. -/
def innerKernelLeftSecondDerivative {n r : ℕ} (fixed : FixedParameters n r)
    (x z : ℝ) : ℝ :=
  (1 / (n : ℝ)) * ∑ j,
    (-(fixed.innerFrequency j) ^ 2 *
      Real.sin (fixed.innerFrequency j * x + fixed.innerPhase j)) * innerFeature fixed j z

/-- The explicit second-derivative section is the derivative of the first
kernel derivative at every source point, including diagonal chart points. -/
theorem hasDerivAt_innerKernelLeftDerivative_left {n r : ℕ}
    (fixed : FixedParameters n r) (x z : ℝ) :
    HasDerivAt (fun t ↦ innerKernelLeftDerivative fixed t z)
      (innerKernelLeftSecondDerivative fixed x z) x := by
  have hsum : HasDerivAt
      (fun t ↦ ∑ j, (fixed.innerFrequency j *
        Real.cos (fixed.innerFrequency j * t + fixed.innerPhase j)) *
          innerFeature fixed j z)
      (∑ j, (-(fixed.innerFrequency j) ^ 2 *
        Real.sin (fixed.innerFrequency j * x + fixed.innerPhase j)) *
          innerFeature fixed j z) x := by
    apply HasDerivAt.fun_sum
    intro j _
    have hlinear : HasDerivAt
        (fun t : ℝ ↦ fixed.innerFrequency j * t + fixed.innerPhase j)
        (fixed.innerFrequency j) x :=
      (hasDerivAt_const_mul (fixed.innerFrequency j)).add_const (fixed.innerPhase j)
    have hcos :=
      (Real.hasDerivAt_cos (fixed.innerFrequency j * x + fixed.innerPhase j)).comp x hlinear
    have hterm :=
      (hcos.const_mul (fixed.innerFrequency j)).mul_const (innerFeature fixed j z)
    simpa only [Function.comp_def] using hterm.congr_deriv (by ring)
  unfold innerKernelLeftDerivative innerKernelLeftSecondDerivative
  exact hsum.const_mul (1 / (n : ℝ))

#print axioms hasDerivAt_innerKernelLeftDerivative_left

/-- Under unit frequency support, the second kernel derivative has the same
uniform bound as the first. This is the domination input for differentiating
the compactified chord's interval-average formula. -/
theorem abs_innerKernelLeftSecondDerivative_le_one {n r : ℕ}
    (fixed : FixedParameters n r) (hn : 0 < n)
    (hfrequency : ∀ j, |fixed.innerFrequency j| ≤ 1) (x z : ℝ) :
    |innerKernelLeftSecondDerivative fixed x z| ≤ 1 := by
  have hterm (j : Fin n) :
      |(-(fixed.innerFrequency j) ^ 2 *
        Real.sin (fixed.innerFrequency j * x + fixed.innerPhase j)) *
          innerFeature fixed j z| ≤ 1 := by
    rw [abs_mul, abs_mul, abs_neg, abs_pow]
    have hw2 : |fixed.innerFrequency j| ^ 2 ≤ 1 := by
      simpa only [one_pow] using
        pow_le_pow_left₀ (abs_nonneg _) (hfrequency j) 2
    have hws : |fixed.innerFrequency j| ^ 2 *
        |Real.sin (fixed.innerFrequency j * x + fixed.innerPhase j)| ≤ 1 :=
      mul_le_one₀ hw2 (abs_nonneg _) (Real.abs_sin_le_one _)
    calc
      |fixed.innerFrequency j| ^ 2 *
          |Real.sin (fixed.innerFrequency j * x + fixed.innerPhase j)| *
          |innerFeature fixed j z| ≤ 1 * |innerFeature fixed j z| :=
        mul_le_mul_of_nonneg_right hws (abs_nonneg _)
      _ ≤ 1 := by simpa using abs_innerFeature_le_one fixed j z
  have hsum :
      |∑ j, (-(fixed.innerFrequency j) ^ 2 *
        Real.sin (fixed.innerFrequency j * x + fixed.innerPhase j)) *
          innerFeature fixed j z| ≤ (n : ℝ) := by
    calc
      |∑ j, (-(fixed.innerFrequency j) ^ 2 *
          Real.sin (fixed.innerFrequency j * x + fixed.innerPhase j)) *
            innerFeature fixed j z| ≤
          ∑ j, |(-(fixed.innerFrequency j) ^ 2 *
            Real.sin (fixed.innerFrequency j * x + fixed.innerPhase j)) *
              innerFeature fixed j z| := Finset.abs_sum_le_sum_abs _ Finset.univ
      _ ≤ ∑ _j : Fin n, (1 : ℝ) := Finset.sum_le_sum fun j _ ↦ hterm j
      _ = (n : ℝ) := by simp
  have hnReal : 0 < (n : ℝ) := by exact_mod_cast hn
  unfold innerKernelLeftSecondDerivative
  rw [abs_mul]
  calc
    |1 / (n : ℝ)| *
        |∑ j, (-(fixed.innerFrequency j) ^ 2 *
          Real.sin (fixed.innerFrequency j * x + fixed.innerPhase j)) *
            innerFeature fixed j z| ≤ |1 / (n : ℝ)| * (n : ℝ) :=
      mul_le_mul_of_nonneg_left hsum (abs_nonneg _)
    _ = 1 := by
      rw [abs_of_pos (one_div_pos.mpr hnReal)]
      field_simp

#print axioms abs_innerKernelLeftSecondDerivative_le_one

/-- The third left-source derivative of the finite inner kernel. -/
def innerKernelLeftThirdDerivative {n r : ℕ} (fixed : FixedParameters n r)
    (x z : ℝ) : ℝ :=
  (1 / (n : ℝ)) * ∑ j,
    (-(fixed.innerFrequency j) ^ 3 *
      Real.cos (fixed.innerFrequency j * x + fixed.innerPhase j)) * innerFeature fixed j z

/-- The second-derivative section has the explicit third derivative at every source point. -/
theorem hasDerivAt_innerKernelLeftSecondDerivative_left {n r : ℕ}
    (fixed : FixedParameters n r) (x z : ℝ) :
    HasDerivAt (fun t ↦ innerKernelLeftSecondDerivative fixed t z)
      (innerKernelLeftThirdDerivative fixed x z) x := by
  have hsum : HasDerivAt
      (fun t ↦ ∑ j, (-(fixed.innerFrequency j) ^ 2 *
        Real.sin (fixed.innerFrequency j * t + fixed.innerPhase j)) *
          innerFeature fixed j z)
      (∑ j, (-(fixed.innerFrequency j) ^ 3 *
        Real.cos (fixed.innerFrequency j * x + fixed.innerPhase j)) *
          innerFeature fixed j z) x := by
    apply HasDerivAt.fun_sum
    intro j _
    have hlinear : HasDerivAt
        (fun t : ℝ ↦ fixed.innerFrequency j * t + fixed.innerPhase j)
        (fixed.innerFrequency j) x :=
      (hasDerivAt_const_mul (fixed.innerFrequency j)).add_const (fixed.innerPhase j)
    have hsin :=
      (Real.hasDerivAt_sin (fixed.innerFrequency j * x + fixed.innerPhase j)).comp x hlinear
    have hterm :=
      (hsin.const_mul (-(fixed.innerFrequency j) ^ 2)).mul_const (innerFeature fixed j z)
    simpa only [Function.comp_def] using hterm.congr_deriv (by ring)
  unfold innerKernelLeftSecondDerivative innerKernelLeftThirdDerivative
  exact hsum.const_mul (1 / (n : ℝ))

#print axioms hasDerivAt_innerKernelLeftSecondDerivative_left

/-- Unit frequency support also bounds the third left-source derivative by one. -/
theorem abs_innerKernelLeftThirdDerivative_le_one {n r : ℕ}
    (fixed : FixedParameters n r) (hn : 0 < n)
    (hfrequency : ∀ j, |fixed.innerFrequency j| ≤ 1) (x z : ℝ) :
    |innerKernelLeftThirdDerivative fixed x z| ≤ 1 := by
  have hterm (j : Fin n) :
      |(-(fixed.innerFrequency j) ^ 3 *
        Real.cos (fixed.innerFrequency j * x + fixed.innerPhase j)) *
          innerFeature fixed j z| ≤ 1 := by
    rw [abs_mul, abs_mul, abs_neg, abs_pow]
    have hw3 : |fixed.innerFrequency j| ^ 3 ≤ 1 := by
      simpa only [one_pow] using
        pow_le_pow_left₀ (abs_nonneg _) (hfrequency j) 3
    have hwc : |fixed.innerFrequency j| ^ 3 *
        |Real.cos (fixed.innerFrequency j * x + fixed.innerPhase j)| ≤ 1 :=
      mul_le_one₀ hw3 (abs_nonneg _) (Real.abs_cos_le_one _)
    calc
      |fixed.innerFrequency j| ^ 3 *
          |Real.cos (fixed.innerFrequency j * x + fixed.innerPhase j)| *
          |innerFeature fixed j z| ≤ 1 * |innerFeature fixed j z| :=
        mul_le_mul_of_nonneg_right hwc (abs_nonneg _)
      _ ≤ 1 := by simpa using abs_innerFeature_le_one fixed j z
  have hsum :
      |∑ j, (-(fixed.innerFrequency j) ^ 3 *
        Real.cos (fixed.innerFrequency j * x + fixed.innerPhase j)) *
          innerFeature fixed j z| ≤ (n : ℝ) := by
    calc
      |∑ j, (-(fixed.innerFrequency j) ^ 3 *
          Real.cos (fixed.innerFrequency j * x + fixed.innerPhase j)) *
            innerFeature fixed j z| ≤
          ∑ j, |(-(fixed.innerFrequency j) ^ 3 *
            Real.cos (fixed.innerFrequency j * x + fixed.innerPhase j)) *
              innerFeature fixed j z| := Finset.abs_sum_le_sum_abs _ Finset.univ
      _ ≤ ∑ _j : Fin n, (1 : ℝ) := Finset.sum_le_sum fun j _ ↦ hterm j
      _ = (n : ℝ) := by simp
  have hnReal : 0 < (n : ℝ) := by exact_mod_cast hn
  unfold innerKernelLeftThirdDerivative
  rw [abs_mul]
  calc
    |1 / (n : ℝ)| *
        |∑ j, (-(fixed.innerFrequency j) ^ 3 *
          Real.cos (fixed.innerFrequency j * x + fixed.innerPhase j)) *
            innerFeature fixed j z| ≤ |1 / (n : ℝ)| * (n : ℝ) :=
      mul_le_mul_of_nonneg_left hsum (abs_nonneg _)
    _ = 1 := by
      rw [abs_of_pos (one_div_pos.mpr hnReal)]
      field_simp

#print axioms abs_innerKernelLeftThirdDerivative_le_one

/-- The fourth left-source derivative of the finite inner kernel. -/
def innerKernelLeftFourthDerivative {n r : ℕ} (fixed : FixedParameters n r)
    (x z : ℝ) : ℝ :=
  (1 / (n : ℝ)) * ∑ j,
    (fixed.innerFrequency j ^ 4 *
      Real.sin (fixed.innerFrequency j * x + fixed.innerPhase j)) * innerFeature fixed j z

/-- The third-derivative section has the explicit fourth derivative at every source point. -/
theorem hasDerivAt_innerKernelLeftThirdDerivative_left {n r : ℕ}
    (fixed : FixedParameters n r) (x z : ℝ) :
    HasDerivAt (fun t ↦ innerKernelLeftThirdDerivative fixed t z)
      (innerKernelLeftFourthDerivative fixed x z) x := by
  have hsum : HasDerivAt
      (fun t ↦ ∑ j, (-(fixed.innerFrequency j) ^ 3 *
        Real.cos (fixed.innerFrequency j * t + fixed.innerPhase j)) *
          innerFeature fixed j z)
      (∑ j, (fixed.innerFrequency j ^ 4 *
        Real.sin (fixed.innerFrequency j * x + fixed.innerPhase j)) *
          innerFeature fixed j z) x := by
    apply HasDerivAt.fun_sum
    intro j _
    have hlinear : HasDerivAt
        (fun t : ℝ ↦ fixed.innerFrequency j * t + fixed.innerPhase j)
        (fixed.innerFrequency j) x :=
      (hasDerivAt_const_mul (fixed.innerFrequency j)).add_const (fixed.innerPhase j)
    have hcos :=
      (Real.hasDerivAt_cos (fixed.innerFrequency j * x + fixed.innerPhase j)).comp x hlinear
    have hterm :=
      (hcos.const_mul (-(fixed.innerFrequency j) ^ 3)).mul_const (innerFeature fixed j z)
    simpa only [Function.comp_def] using hterm.congr_deriv (by ring)
  unfold innerKernelLeftThirdDerivative innerKernelLeftFourthDerivative
  exact hsum.const_mul (1 / (n : ℝ))

#print axioms hasDerivAt_innerKernelLeftThirdDerivative_left

/-- Unit frequency support bounds the fourth left-source derivative by one. -/
theorem abs_innerKernelLeftFourthDerivative_le_one {n r : ℕ}
    (fixed : FixedParameters n r) (hn : 0 < n)
    (hfrequency : ∀ j, |fixed.innerFrequency j| ≤ 1) (x z : ℝ) :
    |innerKernelLeftFourthDerivative fixed x z| ≤ 1 := by
  have hterm (j : Fin n) :
      |(fixed.innerFrequency j ^ 4 *
        Real.sin (fixed.innerFrequency j * x + fixed.innerPhase j)) *
          innerFeature fixed j z| ≤ 1 := by
    rw [abs_mul, abs_mul, abs_pow]
    have hw4 : |fixed.innerFrequency j| ^ 4 ≤ 1 := by
      simpa only [one_pow] using
        pow_le_pow_left₀ (abs_nonneg _) (hfrequency j) 4
    have hws : |fixed.innerFrequency j| ^ 4 *
        |Real.sin (fixed.innerFrequency j * x + fixed.innerPhase j)| ≤ 1 :=
      mul_le_one₀ hw4 (abs_nonneg _) (Real.abs_sin_le_one _)
    calc
      |fixed.innerFrequency j| ^ 4 *
          |Real.sin (fixed.innerFrequency j * x + fixed.innerPhase j)| *
          |innerFeature fixed j z| ≤ 1 * |innerFeature fixed j z| :=
        mul_le_mul_of_nonneg_right hws (abs_nonneg _)
      _ ≤ 1 := by simpa using abs_innerFeature_le_one fixed j z
  have hsum :
      |∑ j, (fixed.innerFrequency j ^ 4 *
        Real.sin (fixed.innerFrequency j * x + fixed.innerPhase j)) *
          innerFeature fixed j z| ≤ (n : ℝ) := by
    calc
      |∑ j, (fixed.innerFrequency j ^ 4 *
          Real.sin (fixed.innerFrequency j * x + fixed.innerPhase j)) *
            innerFeature fixed j z| ≤
          ∑ j, |(fixed.innerFrequency j ^ 4 *
            Real.sin (fixed.innerFrequency j * x + fixed.innerPhase j)) *
              innerFeature fixed j z| := Finset.abs_sum_le_sum_abs _ Finset.univ
      _ ≤ ∑ _j : Fin n, (1 : ℝ) := Finset.sum_le_sum fun j _ ↦ hterm j
      _ = (n : ℝ) := by simp
  have hnReal : 0 < (n : ℝ) := by exact_mod_cast hn
  unfold innerKernelLeftFourthDerivative
  rw [abs_mul]
  calc
    |1 / (n : ℝ)| *
        |∑ j, (fixed.innerFrequency j ^ 4 *
          Real.sin (fixed.innerFrequency j * x + fixed.innerPhase j)) *
            innerFeature fixed j z| ≤ |1 / (n : ℝ)| * (n : ℝ) :=
      mul_le_mul_of_nonneg_left hsum (abs_nonneg _)
    _ = 1 := by
      rw [abs_of_pos (one_div_pos.mpr hnReal)]
      field_simp

#print axioms abs_innerKernelLeftFourthDerivative_le_one

/-- The explicit second-derivative section is jointly continuous in the
source point and the integration variable. -/
theorem continuous_innerKernelLeftSecondDerivative_joint {n r : ℕ}
    (fixed : FixedParameters n r) :
    Continuous (fun xz : ℝ × ℝ ↦ innerKernelLeftSecondDerivative fixed xz.1 xz.2) := by
  unfold innerKernelLeftSecondDerivative
  apply continuous_const.mul
  exact continuous_finsetSum Finset.univ fun j _ ↦
    ((continuous_const.mul (Real.continuous_sin.comp
      ((continuous_const.mul continuous_fst).add continuous_const))).mul
        ((continuous_innerFeature fixed j).comp continuous_snd))

/-- The derivative section is jointly continuous in its point and integration variables. -/
theorem continuous_innerKernelLeftDerivative_joint {n r : ℕ} (fixed : FixedParameters n r) :
    Continuous (fun xz : ℝ × ℝ ↦ innerKernelLeftDerivative fixed xz.1 xz.2) := by
  unfold innerKernelLeftDerivative
  apply continuous_const.mul
  exact continuous_finsetSum Finset.univ fun j _ ↦
    ((continuous_const.mul (Real.continuous_cos.comp
      ((continuous_const.mul continuous_fst).add continuous_const))).mul
      ((continuous_innerFeature fixed j).comp continuous_snd))

/-- The explicit derivative section is continuous in its second source variable. -/
theorem continuous_innerKernelLeftDerivative_right {n r : ℕ} (fixed : FixedParameters n r)
    (x : ℝ) : Continuous (fun z ↦ innerKernelLeftDerivative fixed x z) := by
  unfold innerKernelLeftDerivative
  apply continuous_const.mul
  exact continuous_finsetSum Finset.univ fun j _ ↦
    continuous_const.mul (continuous_innerFeature fixed j)

/-- Under the unit-frequency event, every derivative section has the uniform
supremum bound used by the compactified chart. -/
theorem abs_innerKernelLeftDerivative_le_one {n r : ℕ} (fixed : FixedParameters n r)
    (hn : 0 < n) (hfrequency : ∀ j, |fixed.innerFrequency j| ≤ 1) (x z : ℝ) :
    |innerKernelLeftDerivative fixed x z| ≤ 1 := by
  have hterm (j : Fin n) :
      |(fixed.innerFrequency j * Real.cos (fixed.innerFrequency j * x + fixed.innerPhase j)) *
          innerFeature fixed j z| ≤ 1 := by
    rw [abs_mul, abs_mul]
    calc
      |fixed.innerFrequency j| * |Real.cos (fixed.innerFrequency j * x + fixed.innerPhase j)| *
          |innerFeature fixed j z| ≤ (1 * 1) * |innerFeature fixed j z| :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul (hfrequency j) (Real.abs_cos_le_one _) (abs_nonneg _) (by norm_num))
          (abs_nonneg _)
      _ ≤ 1 * 1 * 1 :=
        mul_le_mul_of_nonneg_left (abs_innerFeature_le_one fixed j z) (by norm_num)
      _ = 1 := by ring
  have hsum :
      |∑ j, (fixed.innerFrequency j * Real.cos (fixed.innerFrequency j * x + fixed.innerPhase j)) *
          innerFeature fixed j z| ≤ (n : ℝ) := by
    calc
      |∑ j, (fixed.innerFrequency j * Real.cos (fixed.innerFrequency j * x + fixed.innerPhase j)) *
          innerFeature fixed j z| ≤
          ∑ j, |(fixed.innerFrequency j *
            Real.cos (fixed.innerFrequency j * x + fixed.innerPhase j)) * innerFeature fixed j z| :=
        Finset.abs_sum_le_sum_abs _ Finset.univ
      _ ≤ ∑ _j : Fin n, (1 : ℝ) := Finset.sum_le_sum fun j _ ↦ hterm j
      _ = (n : ℝ) := by simp
  have hnReal : 0 < (n : ℝ) := by exact_mod_cast hn
  unfold innerKernelLeftDerivative
  rw [abs_mul]
  calc
    |1 / (n : ℝ)| *
        |∑ j, (fixed.innerFrequency j * Real.cos (fixed.innerFrequency j * x + fixed.innerPhase j)) *
          innerFeature fixed j z| ≤ |1 / (n : ℝ)| * (n : ℝ) :=
      mul_le_mul_of_nonneg_left hsum (abs_nonneg _)
    _ = 1 := by
      rw [abs_of_pos (one_div_pos.mpr hnReal)]
      field_simp

/-- The manuscript's compactified divided difference for a finite inner-kernel
section: a literal quotient off the diagonal and the first derivative on it. -/
def innerKernelCompactifiedChord {n r : ℕ} (fixed : FixedParameters n r)
    (x y z : ℝ) : ℝ :=
  if x = y then innerKernelLeftDerivative fixed x z
  else (innerKernel fixed x z - innerKernel fixed y z) / (x - y)

/-- On the diagonal, the compactified chord is exactly the derivative section. -/
theorem innerKernelCompactifiedChord_eq_derivative {n r : ℕ} (fixed : FixedParameters n r)
    (x z : ℝ) : innerKernelCompactifiedChord fixed x x z = innerKernelLeftDerivative fixed x z := by
  simp [innerKernelCompactifiedChord]

/-- Away from the diagonal, the compactified chord is the ordinary quotient. -/
theorem innerKernelCompactifiedChord_eq_quotient {n r : ℕ} (fixed : FixedParameters n r)
    {x y : ℝ} (hxy : x ≠ y) (z : ℝ) :
    innerKernelCompactifiedChord fixed x y z =
      (innerKernel fixed x z - innerKernel fixed y z) / (x - y) := by
  simp [innerKernelCompactifiedChord, hxy]

/-- Swapping the endpoints does not change a compactified divided difference. -/
theorem innerKernelCompactifiedChord_symm {n r : ℕ} (fixed : FixedParameters n r)
    (x y z : ℝ) :
    innerKernelCompactifiedChord fixed x y z =
      innerKernelCompactifiedChord fixed y x z := by
  by_cases hxy : x = y
  · subst y
    rfl
  · rw [innerKernelCompactifiedChord_eq_quotient fixed hxy,
      innerKernelCompactifiedChord_eq_quotient fixed (Ne.symm hxy)]
    field_simp
    ring

/-- Under the unit-frequency event, every point or compactified chord kernel
section is uniformly bounded by one. -/
theorem abs_innerKernelCompactifiedChord_le_one {n r : ℕ} (fixed : FixedParameters n r)
    (hn : 0 < n) (hfrequency : ∀ j, |fixed.innerFrequency j| ≤ 1) (x y z : ℝ) :
    |innerKernelCompactifiedChord fixed x y z| ≤ 1 := by
  by_cases hxy : x = y
  · subst y
    rw [innerKernelCompactifiedChord_eq_derivative]
    exact abs_innerKernelLeftDerivative_le_one fixed hn hfrequency x z
  · rw [innerKernelCompactifiedChord_eq_quotient fixed hxy, abs_div]
    have hsub := abs_innerKernel_sub_left_le_of_abs_innerFrequency_le_one
      fixed hn x y z hfrequency
    calc
      |innerKernel fixed x z - innerKernel fixed y z| / |x - y| ≤ |x - y| / |x - y| :=
        div_le_div_of_nonneg_right hsub (abs_nonneg _)
      _ = 1 := by
        exact div_self (abs_ne_zero.mpr (sub_ne_zero.mpr hxy))

/-- The compactified chord is the average of the first kernel derivative along
the source segment.  This is the manuscript's removable-singularity identity. -/
theorem innerKernelCompactifiedChord_eq_integral {n r : ℕ} (fixed : FixedParameters n r)
    (x y z : ℝ) :
    innerKernelCompactifiedChord fixed x y z =
      ∫ t in (0 : ℝ)..1, innerKernelLeftDerivative fixed (y + t * (x - y)) z := by
  by_cases hxy : x = y
  · subst x
    simp [innerKernelCompactifiedChord]
  · have hcontinuous : ContinuousOn
        (fun t : ℝ ↦ innerKernelLeftDerivative fixed (y + t * (x - y)) z) (Set.Icc 0 1) := by
      apply Continuous.continuousOn
      have hterm (j : Fin n) : Continuous (fun t : ℝ ↦
          (fixed.innerFrequency j *
            Real.cos (fixed.innerFrequency j * (y + t * (x - y)) + fixed.innerPhase j)) *
              innerFeature fixed j z) := by
        have hphase : Continuous (fun t : ℝ ↦
            fixed.innerFrequency j * (y + t * (x - y)) + fixed.innerPhase j) :=
          (continuous_const.mul
            (continuous_const.add (continuous_id.mul continuous_const))).add continuous_const
        exact (continuous_const.mul (Real.continuous_cos.comp hphase)).mul continuous_const
      unfold innerKernelLeftDerivative
      apply continuous_const.mul
      exact continuous_finsetSum Finset.univ fun j _ ↦ hterm j
    have hcontinuousS : ContinuousOn
        (fun t : ℝ ↦ innerKernelLeftDerivative fixed (y + t • (x - y)) z) (Set.Icc 0 1) := by
      simpa only [smul_eq_mul] using hcontinuous
    have hderiv : ∀ t ∈ Set.Icc (0 : ℝ) 1,
        HasDerivAt (fun u ↦ innerKernel fixed u z)
          (innerKernelLeftDerivative fixed (y + t • (x - y)) z) (y + t • (x - y)) := by
      intro t _
      simpa only [smul_eq_mul] using
        hasDerivAt_innerKernel_left fixed (y + t * (x - y)) z
    have hfundamental :
        (x - y) • ∫ t in (0 : ℝ)..1,
          innerKernelLeftDerivative fixed (y + t • (x - y)) z =
          innerKernel fixed (y + (x - y)) z - innerKernel fixed y z :=
      intervalIntegral.integral_unitInterval_deriv_eq_sub
        (f := fun u ↦ innerKernel fixed u z)
        (f' := fun u ↦ innerKernelLeftDerivative fixed u z)
        (z₀ := y) (z₁ := x - y) hcontinuousS hderiv
    have hscaled :
        (x - y) * ∫ t in (0 : ℝ)..1,
          innerKernelLeftDerivative fixed (y + t * (x - y)) z =
          innerKernel fixed x z - innerKernel fixed y z := by
      have hfundamental' :
          (x - y) * ∫ t in (0 : ℝ)..1,
            innerKernelLeftDerivative fixed (y + t * (x - y)) z =
            innerKernel fixed (y + (x - y)) z - innerKernel fixed y z := by
        simpa only [smul_eq_mul] using hfundamental
      rw [show y + (x - y) = x by ring] at hfundamental'
      exact hfundamental'
    rw [innerKernelCompactifiedChord_eq_quotient fixed hxy]
    apply (div_eq_iff (sub_ne_zero.mpr hxy)).mpr
    calc
      innerKernel fixed x z - innerKernel fixed y z =
          (x - y) * ∫ t in (0 : ℝ)..1,
            innerKernelLeftDerivative fixed (y + t * (x - y)) z := hscaled.symm
      _ = (∫ t in (0 : ℝ)..1,
          innerKernelLeftDerivative fixed (y + t * (x - y)) z) * (x - y) := by ring

/-- The compactified chord is differentiable in its first endpoint even on
the diagonal. Differentiating its interval average introduces the factor `t`
and the uniformly bounded second kernel derivative. -/
theorem hasDerivAt_innerKernelCompactifiedChord_left {n r : ℕ}
    (fixed : FixedParameters n r) (hn : 0 < n)
    (hfrequency : ∀ j, |fixed.innerFrequency j| ≤ 1) (x y z : ℝ) :
    HasDerivAt (fun u ↦ innerKernelCompactifiedChord fixed u y z)
      (∫ t in (0 : ℝ)..1,
        t * innerKernelLeftSecondDerivative fixed (y + t * (x - y)) z) x := by
  let μ : Measure ℝ := volume.restrict (Set.Ioc 0 1)
  let F : ℝ → ℝ → ℝ := fun u t ↦ innerKernelLeftDerivative fixed (y + t * (u - y)) z
  let F' : ℝ → ℝ → ℝ := fun u t ↦
    t * innerKernelLeftSecondDerivative fixed (y + t * (u - y)) z
  have hFcont (u : ℝ) : Continuous (F u) := by
    dsimp [F, innerKernelLeftDerivative]
    fun_prop
  have hF'cont (u : ℝ) : Continuous (F' u) := by
    dsimp [F', innerKernelLeftSecondDerivative]
    fun_prop
  have hF_meas : ∀ᶠ u in nhds x, AEStronglyMeasurable (F u) μ :=
    Filter.Eventually.of_forall fun u ↦ (hFcont u).aestronglyMeasurable
  have hF_int : Integrable (F x) μ := (hFcont x).integrableOn_Ioc
  have hF'_meas : AEStronglyMeasurable (F' x) μ :=
    (hF'cont x).aestronglyMeasurable
  have hbound : ∀ᵐ t ∂μ, ∀ u ∈ (Set.univ : Set ℝ), ‖F' u t‖ ≤ 1 := by
    filter_upwards [self_mem_ae_restrict (measurableSet_Ioc :
      MeasurableSet (Set.Ioc (0 : ℝ) 1))] with t ht u _
    have ht0 : 0 ≤ t := le_of_lt ht.1
    have ht1 : t ≤ 1 := ht.2
    change |t * innerKernelLeftSecondDerivative fixed (y + t * (u - y)) z| ≤ 1
    rw [abs_mul, abs_of_nonneg ht0]
    calc
      t * |innerKernelLeftSecondDerivative fixed (y + t * (u - y)) z| ≤ t * 1 :=
        mul_le_mul_of_nonneg_left
          (abs_innerKernelLeftSecondDerivative_le_one fixed hn hfrequency _ z) ht0
      _ ≤ 1 := by simpa only [mul_one] using ht1
  have hbound_int : Integrable (fun _ : ℝ ↦ (1 : ℝ)) μ :=
    continuous_const.integrableOn_Ioc
  have hdiff : ∀ᵐ t ∂μ, ∀ u ∈ (Set.univ : Set ℝ),
      HasDerivAt (F · t) (F' u t) u :=
    Filter.Eventually.of_forall fun t u _ ↦ by
      have harg : HasDerivAt (fun q : ℝ ↦ y + t * (q - y)) t u := by
        have heq : (fun q : ℝ ↦ y + t * (q - y)) =
            (fun q : ℝ ↦ t * (q - y) + y) := by
          funext q
          ring
        rw [heq]
        simpa only [id_eq, mul_one] using
          (((hasDerivAt_id u).sub_const y).const_mul t).add_const y
      have h :=
        (hasDerivAt_innerKernelLeftDerivative_left fixed (y + t * (u - y)) z).comp u harg
      simpa only [F, F', Function.comp_def] using h.congr_deriv (by ring)
  have hderiv := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := μ) (x₀ := x) (s := Set.univ) (F := F) (F' := F')
    (bound := fun _ ↦ (1 : ℝ)) (by simp) hF_meas hF_int hF'_meas hbound
      hbound_int hdiff).2
  have hrepr (u : ℝ) :
      innerKernelCompactifiedChord fixed u y z = ∫ t, F u t ∂μ := by
    rw [innerKernelCompactifiedChord_eq_integral,
      intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
  rw [show (fun u ↦ innerKernelCompactifiedChord fixed u y z) =
      (fun u ↦ ∫ t, F u t ∂μ) from funext hrepr]
  rw [intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
  exact hderiv

#print axioms hasDerivAt_innerKernelCompactifiedChord_left

private theorem continuous_intervalAverage_of_joint (F : ℝ → ℝ → ℝ)
    (hF : Continuous (fun p : ℝ × ℝ ↦ F p.1 p.2)) :
    Continuous (fun z ↦ ∫ t in (0 : ℝ)..1, F z t) := by
  have hcontinuous : Continuous (fun z : ℝ ↦
      ∫ t in Set.Icc (0 : ℝ) 1, F z t ∂volume) :=
    continuous_parametric_integral_of_continuous hF isCompact_Icc
  convert hcontinuous using 1
  funext z
  rw [intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1),
    ← integral_Icc_eq_integral_Ioc]

/-- For fixed chart endpoints, the first-endpoint derivative is a continuous
source test in the remaining kernel variable. -/
theorem continuous_innerKernelCompactifiedChord_leftDerivative_right {n r : ℕ}
    (fixed : FixedParameters n r) (x y : ℝ) :
    Continuous (fun z ↦ ∫ t in (0 : ℝ)..1,
      t * innerKernelLeftSecondDerivative fixed (y + t * (x - y)) z) := by
  apply continuous_intervalAverage_of_joint
  unfold innerKernelLeftSecondDerivative innerFeature
  fun_prop

#print axioms continuous_innerKernelCompactifiedChord_leftDerivative_right

/-- The pure second-endpoint derivative formula is also a continuous source test. -/
theorem continuous_innerKernelCompactifiedChord_leftSecondDerivative_right {n r : ℕ}
    (fixed : FixedParameters n r) (x y : ℝ) :
    Continuous (fun z ↦ ∫ t in (0 : ℝ)..1,
      t ^ 2 * innerKernelLeftThirdDerivative fixed (y + t * (x - y)) z) := by
  apply continuous_intervalAverage_of_joint
  unfold innerKernelLeftThirdDerivative innerFeature
  fun_prop

/-- The pure third-endpoint derivative formula is a continuous source test. -/
theorem continuous_innerKernelCompactifiedChord_leftThirdDerivative_right {n r : ℕ}
    (fixed : FixedParameters n r) (x y : ℝ) :
    Continuous (fun z ↦ ∫ t in (0 : ℝ)..1,
      t ^ 3 * innerKernelLeftFourthDerivative fixed (y + t * (x - y)) z) := by
  apply continuous_intervalAverage_of_joint
  unfold innerKernelLeftFourthDerivative innerFeature
  fun_prop

/-- The mixed second-order endpoint formula is a continuous source test. -/
theorem continuous_innerKernelCompactifiedChord_mixedSecondDerivative_right {n r : ℕ}
    (fixed : FixedParameters n r) (x y : ℝ) :
    Continuous (fun z ↦ ∫ t in (0 : ℝ)..1,
      (t * (1 - t)) * innerKernelLeftThirdDerivative fixed (y + t * (x - y)) z) := by
  apply continuous_intervalAverage_of_joint
  unfold innerKernelLeftThirdDerivative innerFeature
  fun_prop

/-- The `two first, one second` endpoint formula is a continuous source test. -/
theorem continuous_innerKernelCompactifiedChord_mixedThirdDerivative_left_right {n r : ℕ}
    (fixed : FixedParameters n r) (x y : ℝ) :
    Continuous (fun z ↦ ∫ t in (0 : ℝ)..1,
      (t ^ 2 * (1 - t)) *
        innerKernelLeftFourthDerivative fixed (y + t * (x - y)) z) := by
  apply continuous_intervalAverage_of_joint
  unfold innerKernelLeftFourthDerivative innerFeature
  fun_prop

/-- The `one first, two second` endpoint formula is a continuous source test. -/
theorem continuous_innerKernelCompactifiedChord_mixedThirdDerivative_left_right_right {n r : ℕ}
    (fixed : FixedParameters n r) (x y : ℝ) :
    Continuous (fun z ↦ ∫ t in (0 : ℝ)..1,
      (t * (1 - t) ^ 2) *
        innerKernelLeftFourthDerivative fixed (y + t * (x - y)) z) := by
  apply continuous_intervalAverage_of_joint
  unfold innerKernelLeftFourthDerivative innerFeature
  fun_prop

#print axioms continuous_innerKernelCompactifiedChord_mixedThirdDerivative_left_right_right

private theorem abs_intervalAverage_le_one {f : ℝ → ℝ}
    (hf : ∀ t ∈ Set.Ioc (0 : ℝ) 1, |f t| ≤ 1) :
    |∫ t in (0 : ℝ)..1, f t| ≤ 1 := by
  have hbound : ∀ t ∈ Set.uIoc (0 : ℝ) 1, ‖f t‖ ≤ (1 : ℝ) := by
    intro t ht
    rw [Real.norm_eq_abs]
    exact hf t (by simpa [Set.uIoc] using ht)
  have h := intervalIntegral.norm_integral_le_of_norm_le_const hbound
  simpa only [Real.norm_eq_abs, sub_zero, abs_one, mul_one] using h

private theorem abs_powerWeighted_intervalAverage_le_one {D : ℝ → ℝ} (a b : ℕ)
    (hD : ∀ t ∈ Set.Ioc (0 : ℝ) 1, |D t| ≤ 1) :
    |∫ t in (0 : ℝ)..1, (t ^ a * (1 - t) ^ b) * D t| ≤ 1 := by
  apply abs_intervalAverage_le_one
  intro t ht
  have ht0 : 0 ≤ t := le_of_lt ht.1
  have ht1 : t ≤ 1 := ht.2
  have h1t0 : 0 ≤ 1 - t := by linarith
  have h1t1 : 1 - t ≤ 1 := by linarith
  have ha : t ^ a ≤ 1 := by
    simpa only [one_pow] using pow_le_pow_left₀ ht0 ht1 a
  have hb : (1 - t) ^ b ≤ 1 := by
    simpa only [one_pow] using pow_le_pow_left₀ h1t0 h1t1 b
  have hw : |t ^ a * (1 - t) ^ b| ≤ 1 := by
    rw [abs_mul, abs_of_nonneg (pow_nonneg ht0 _), abs_of_nonneg (pow_nonneg h1t0 _)]
    exact mul_le_one₀ ha (pow_nonneg h1t0 _) hb
  rw [abs_mul]
  exact mul_le_one₀ hw (abs_nonneg _) (hD t ht)

/-- The first endpoint-derivative section is uniformly bounded by one. -/
theorem abs_innerKernelCompactifiedChord_leftDerivative_le_one {n r : ℕ}
    (fixed : FixedParameters n r) (hn : 0 < n)
    (hfrequency : ∀ j, |fixed.innerFrequency j| ≤ 1) (x y z : ℝ) :
    |∫ t in (0 : ℝ)..1,
      t * innerKernelLeftSecondDerivative fixed (y + t * (x - y)) z| ≤ 1 := by
  simpa only [pow_one, pow_zero, mul_one] using
    (abs_powerWeighted_intervalAverage_le_one (D := fun t ↦
      innerKernelLeftSecondDerivative fixed (y + t * (x - y)) z) 1 0
      (fun t _ ↦ abs_innerKernelLeftSecondDerivative_le_one fixed hn hfrequency _ z))

#print axioms abs_innerKernelCompactifiedChord_leftDerivative_le_one

/-- The pure second endpoint-derivative section is uniformly bounded by one. -/
theorem abs_innerKernelCompactifiedChord_leftSecondDerivative_le_one {n r : ℕ}
    (fixed : FixedParameters n r) (hn : 0 < n)
    (hfrequency : ∀ j, |fixed.innerFrequency j| ≤ 1) (x y z : ℝ) :
    |∫ t in (0 : ℝ)..1,
      t ^ 2 * innerKernelLeftThirdDerivative fixed (y + t * (x - y)) z| ≤ 1 := by
  simpa only [pow_zero, mul_one] using
    (abs_powerWeighted_intervalAverage_le_one (D := fun t ↦
      innerKernelLeftThirdDerivative fixed (y + t * (x - y)) z) 2 0
      (fun t _ ↦ abs_innerKernelLeftThirdDerivative_le_one fixed hn hfrequency _ z))

/-- The pure third endpoint-derivative section is uniformly bounded by one. -/
theorem abs_innerKernelCompactifiedChord_leftThirdDerivative_le_one {n r : ℕ}
    (fixed : FixedParameters n r) (hn : 0 < n)
    (hfrequency : ∀ j, |fixed.innerFrequency j| ≤ 1) (x y z : ℝ) :
    |∫ t in (0 : ℝ)..1,
      t ^ 3 * innerKernelLeftFourthDerivative fixed (y + t * (x - y)) z| ≤ 1 := by
  simpa only [pow_zero, mul_one] using
    (abs_powerWeighted_intervalAverage_le_one (D := fun t ↦
      innerKernelLeftFourthDerivative fixed (y + t * (x - y)) z) 3 0
      (fun t _ ↦ abs_innerKernelLeftFourthDerivative_le_one fixed hn hfrequency _ z))

/-- The mixed second endpoint-derivative section is uniformly bounded by one. -/
theorem abs_innerKernelCompactifiedChord_mixedSecondDerivative_le_one {n r : ℕ}
    (fixed : FixedParameters n r) (hn : 0 < n)
    (hfrequency : ∀ j, |fixed.innerFrequency j| ≤ 1) (x y z : ℝ) :
    |∫ t in (0 : ℝ)..1,
      (t * (1 - t)) * innerKernelLeftThirdDerivative fixed (y + t * (x - y)) z| ≤ 1 := by
  simpa only [pow_one] using
    (abs_powerWeighted_intervalAverage_le_one (D := fun t ↦
      innerKernelLeftThirdDerivative fixed (y + t * (x - y)) z) 1 1
      (fun t _ ↦ abs_innerKernelLeftThirdDerivative_le_one fixed hn hfrequency _ z))

/-- The `two first, one second` endpoint derivative is uniformly bounded by one. -/
theorem abs_innerKernelCompactifiedChord_mixedThirdDerivative_left_right_le_one {n r : ℕ}
    (fixed : FixedParameters n r) (hn : 0 < n)
    (hfrequency : ∀ j, |fixed.innerFrequency j| ≤ 1) (x y z : ℝ) :
    |∫ t in (0 : ℝ)..1,
      (t ^ 2 * (1 - t)) *
        innerKernelLeftFourthDerivative fixed (y + t * (x - y)) z| ≤ 1 := by
  simpa only [pow_one] using
    (abs_powerWeighted_intervalAverage_le_one (D := fun t ↦
      innerKernelLeftFourthDerivative fixed (y + t * (x - y)) z) 2 1
      (fun t _ ↦ abs_innerKernelLeftFourthDerivative_le_one fixed hn hfrequency _ z))

/-- The `one first, two second` endpoint derivative is uniformly bounded by one. -/
theorem abs_innerKernelCompactifiedChord_mixedThirdDerivative_left_right_right_le_one
    {n r : ℕ} (fixed : FixedParameters n r) (hn : 0 < n)
    (hfrequency : ∀ j, |fixed.innerFrequency j| ≤ 1) (x y z : ℝ) :
    |∫ t in (0 : ℝ)..1,
      (t * (1 - t) ^ 2) *
        innerKernelLeftFourthDerivative fixed (y + t * (x - y)) z| ≤ 1 := by
  simpa only [pow_one] using
    (abs_powerWeighted_intervalAverage_le_one (D := fun t ↦
      innerKernelLeftFourthDerivative fixed (y + t * (x - y)) z) 1 2
      (fun t _ ↦ abs_innerKernelLeftFourthDerivative_le_one fixed hn hfrequency _ z))

#print axioms abs_innerKernelCompactifiedChord_mixedThirdDerivative_left_right_right_le_one

/-- For fixed chord endpoints, the compactified kernel section is continuous
in its integration variable. -/
theorem continuous_innerKernelCompactifiedChord_right {n r : ℕ}
    (fixed : FixedParameters n r) (x y : ℝ) :
    Continuous (fun z ↦ innerKernelCompactifiedChord fixed x y z) := by
  by_cases hxy : x = y
  · subst y
    simpa [innerKernelCompactifiedChord] using
      continuous_innerKernelLeftDerivative_right fixed x
  · rw [show (fun z ↦ innerKernelCompactifiedChord fixed x y z) =
      fun z ↦ (innerKernel fixed x z - innerKernel fixed y z) / (x - y) by
        funext z
        simp [innerKernelCompactifiedChord, hxy]]
    exact ((continuous_innerKernel_right fixed x).sub (continuous_innerKernel_right fixed y)).div
      continuous_const (fun _ ↦ sub_ne_zero.mpr hxy)

/-- Ten source tests for the compactified chord's endpoint jet through total
order three: `1`, two first, three second, and four third-order components.
Pure derivatives in the second endpoint use the swapped-endpoint formula. -/
def innerKernelCompactifiedChordEndpointJetTest {n r : ℕ}
    (fixed : FixedParameters n r) (x y : ℝ) (j : Fin 10) : ℝ → ℝ :=
  ![fun z ↦ innerKernelCompactifiedChord fixed x y z,
    fun z ↦ ∫ t in (0 : ℝ)..1,
      t * innerKernelLeftSecondDerivative fixed (y + t * (x - y)) z,
    fun z ↦ ∫ t in (0 : ℝ)..1,
      t * innerKernelLeftSecondDerivative fixed (x + t * (y - x)) z,
    fun z ↦ ∫ t in (0 : ℝ)..1,
      t ^ 2 * innerKernelLeftThirdDerivative fixed (y + t * (x - y)) z,
    fun z ↦ ∫ t in (0 : ℝ)..1,
      (t * (1 - t)) * innerKernelLeftThirdDerivative fixed (y + t * (x - y)) z,
    fun z ↦ ∫ t in (0 : ℝ)..1,
      t ^ 2 * innerKernelLeftThirdDerivative fixed (x + t * (y - x)) z,
    fun z ↦ ∫ t in (0 : ℝ)..1,
      t ^ 3 * innerKernelLeftFourthDerivative fixed (y + t * (x - y)) z,
    fun z ↦ ∫ t in (0 : ℝ)..1,
      (t ^ 2 * (1 - t)) * innerKernelLeftFourthDerivative fixed (y + t * (x - y)) z,
    fun z ↦ ∫ t in (0 : ℝ)..1,
      (t * (1 - t) ^ 2) * innerKernelLeftFourthDerivative fixed (y + t * (x - y)) z,
    fun z ↦ ∫ t in (0 : ℝ)..1,
      t ^ 3 * innerKernelLeftFourthDerivative fixed (x + t * (y - x)) z] j

/-- Every component of the ten-test endpoint jet is a continuous source test. -/
theorem continuous_innerKernelCompactifiedChordEndpointJetTest {n r : ℕ}
    (fixed : FixedParameters n r) (x y : ℝ) (j : Fin 10) :
    Continuous (innerKernelCompactifiedChordEndpointJetTest fixed x y j) := by
  fin_cases j
  · simpa [innerKernelCompactifiedChordEndpointJetTest] using
      continuous_innerKernelCompactifiedChord_right fixed x y
  · simpa [innerKernelCompactifiedChordEndpointJetTest] using
      continuous_innerKernelCompactifiedChord_leftDerivative_right fixed x y
  · simpa [innerKernelCompactifiedChordEndpointJetTest] using
      continuous_innerKernelCompactifiedChord_leftDerivative_right fixed y x
  · simpa [innerKernelCompactifiedChordEndpointJetTest] using
      continuous_innerKernelCompactifiedChord_leftSecondDerivative_right fixed x y
  · simpa [innerKernelCompactifiedChordEndpointJetTest] using
      continuous_innerKernelCompactifiedChord_mixedSecondDerivative_right fixed x y
  · simpa [innerKernelCompactifiedChordEndpointJetTest] using
      continuous_innerKernelCompactifiedChord_leftSecondDerivative_right fixed y x
  · simpa [innerKernelCompactifiedChordEndpointJetTest] using
      continuous_innerKernelCompactifiedChord_leftThirdDerivative_right fixed x y
  · simpa [innerKernelCompactifiedChordEndpointJetTest] using
      continuous_innerKernelCompactifiedChord_mixedThirdDerivative_left_right fixed x y
  · simpa [innerKernelCompactifiedChordEndpointJetTest] using
      continuous_innerKernelCompactifiedChord_mixedThirdDerivative_left_right_right fixed x y
  · simpa [innerKernelCompactifiedChordEndpointJetTest] using
      continuous_innerKernelCompactifiedChord_leftThirdDerivative_right fixed y x

/-- Unit frequency support gives every component of the ten-test endpoint jet
the same width-free absolute bound. -/
theorem abs_innerKernelCompactifiedChordEndpointJetTest_le_one {n r : ℕ}
    (fixed : FixedParameters n r) (hn : 0 < n)
    (hfrequency : ∀ j, |fixed.innerFrequency j| ≤ 1)
    (x y : ℝ) (j : Fin 10) (z : ℝ) :
    |innerKernelCompactifiedChordEndpointJetTest fixed x y j z| ≤ 1 := by
  fin_cases j
  · simpa [innerKernelCompactifiedChordEndpointJetTest] using
      abs_innerKernelCompactifiedChord_le_one fixed hn hfrequency x y z
  · simpa [innerKernelCompactifiedChordEndpointJetTest] using
      abs_innerKernelCompactifiedChord_leftDerivative_le_one fixed hn hfrequency x y z
  · simpa [innerKernelCompactifiedChordEndpointJetTest] using
      abs_innerKernelCompactifiedChord_leftDerivative_le_one fixed hn hfrequency y x z
  · simpa [innerKernelCompactifiedChordEndpointJetTest] using
      abs_innerKernelCompactifiedChord_leftSecondDerivative_le_one fixed hn hfrequency x y z
  · simpa [innerKernelCompactifiedChordEndpointJetTest] using
      abs_innerKernelCompactifiedChord_mixedSecondDerivative_le_one fixed hn hfrequency x y z
  · simpa [innerKernelCompactifiedChordEndpointJetTest] using
      abs_innerKernelCompactifiedChord_leftSecondDerivative_le_one fixed hn hfrequency y x z
  · simpa [innerKernelCompactifiedChordEndpointJetTest] using
      abs_innerKernelCompactifiedChord_leftThirdDerivative_le_one fixed hn hfrequency x y z
  · simpa [innerKernelCompactifiedChordEndpointJetTest] using
      abs_innerKernelCompactifiedChord_mixedThirdDerivative_left_right_le_one
        fixed hn hfrequency x y z
  · simpa [innerKernelCompactifiedChordEndpointJetTest] using
      abs_innerKernelCompactifiedChord_mixedThirdDerivative_left_right_right_le_one
        fixed hn hfrequency x y z
  · simpa [innerKernelCompactifiedChordEndpointJetTest] using
      abs_innerKernelCompactifiedChord_leftThirdDerivative_le_one fixed hn hfrequency y x z

#print axioms abs_innerKernelCompactifiedChordEndpointJetTest_le_one

/-- The ten-test endpoint jet has pointwise squared energy at most ten. -/
theorem sum_sq_innerKernelCompactifiedChordEndpointJetTest_le_ten {n r : ℕ}
    (fixed : FixedParameters n r) (hn : 0 < n)
    (hfrequency : ∀ j, |fixed.innerFrequency j| ≤ 1) (x y z : ℝ) :
    (∑ j : Fin 10, (innerKernelCompactifiedChordEndpointJetTest fixed x y j z) ^ 2) ≤ 10 := by
  calc
    _ ≤ ∑ _j : Fin 10, (1 : ℝ) := Finset.sum_le_sum fun j _ ↦ by
      have h := abs_innerKernelCompactifiedChordEndpointJetTest_le_one
        fixed hn hfrequency x y j z
      have hsq := pow_le_pow_left₀ (abs_nonneg _) h 2
      simpa only [sq_abs, one_pow] using hsq
    _ = 10 := by simp

#print axioms sum_sq_innerKernelCompactifiedChordEndpointJetTest_le_ten

/-- The ten-test endpoint jet has normalized-source integrated squared energy
at most ten under unit frequency support. -/
theorem integral_sum_sq_innerKernelCompactifiedChordEndpointJetTest_le_ten {n r : ℕ}
    (fixed : FixedParameters n r) (hn : 0 < n)
    (hfrequency : ∀ j, |fixed.innerFrequency j| ≤ 1) (x y : ℝ) :
    (∫ z, ∑ j : Fin 10,
      (innerKernelCompactifiedChordEndpointJetTest fixed x y j z) ^ 2
        ∂normalizedIntervalMeasure) ≤ 10 := by
  let _ : IsFiniteMeasure normalizedIntervalMeasure :=
    ⟨by rw [normalizedIntervalMeasure_univ]; norm_num⟩
  let F : ℝ → ℝ := fun z ↦ ∑ j : Fin 10,
    (innerKernelCompactifiedChordEndpointJetTest fixed x y j z) ^ 2
  have hFcont : Continuous F := by
    dsimp [F]
    apply continuous_finsetSum Finset.univ
    intro j _
    exact (continuous_innerKernelCompactifiedChordEndpointJetTest fixed x y j).pow 2
  have hFint : Integrable F normalizedIntervalMeasure := by
    refine Integrable.of_bound hFcont.aestronglyMeasurable 10 ?_
    filter_upwards with z
    rw [Real.norm_eq_abs, abs_of_nonneg]
    · exact sum_sq_innerKernelCompactifiedChordEndpointJetTest_le_ten
        fixed hn hfrequency x y z
    · exact Finset.sum_nonneg fun j _ ↦ sq_nonneg _
  change (∫ z, F z ∂normalizedIntervalMeasure) ≤ 10
  calc
    (∫ z, F z ∂normalizedIntervalMeasure) ≤
        ∫ _z : ℝ, (10 : ℝ) ∂normalizedIntervalMeasure :=
      integral_mono hFint (integrable_const _) fun z ↦
        sum_sq_innerKernelCompactifiedChordEndpointJetTest_le_ten
          fixed hn hfrequency x y z
    _ = 10 := by simp [integral_const, measureReal_def, normalizedIntervalMeasure_univ]

#print axioms integral_sum_sq_innerKernelCompactifiedChordEndpointJetTest_le_ten

/-- The second endpoint derivative follows from symmetry of the compactified chord. -/
theorem hasDerivAt_innerKernelCompactifiedChord_right {n r : ℕ}
    (fixed : FixedParameters n r) (hn : 0 < n)
    (hfrequency : ∀ j, |fixed.innerFrequency j| ≤ 1) (x y z : ℝ) :
    HasDerivAt (fun u ↦ innerKernelCompactifiedChord fixed x u z)
      (∫ t in (0 : ℝ)..1,
        t * innerKernelLeftSecondDerivative fixed (x + t * (y - x)) z) y := by
  have hfun : (fun u ↦ innerKernelCompactifiedChord fixed x u z) =
      (fun u ↦ innerKernelCompactifiedChord fixed u x z) := by
    funext u
    exact innerKernelCompactifiedChord_symm fixed x u z
  rw [hfun]
  exact hasDerivAt_innerKernelCompactifiedChord_left fixed hn hfrequency y x z

#print axioms hasDerivAt_innerKernelCompactifiedChord_right

/-- The first-endpoint derivative of the compactified chord is itself differentiable.
The formula remains valid at coincident endpoints. -/
theorem hasDerivAt_innerKernelCompactifiedChord_leftDerivative {n r : ℕ}
    (fixed : FixedParameters n r) (hn : 0 < n)
    (hfrequency : ∀ j, |fixed.innerFrequency j| ≤ 1) (x y z : ℝ) :
    HasDerivAt
      (fun u ↦ deriv (fun v ↦ innerKernelCompactifiedChord fixed v y z) u)
      (∫ t in (0 : ℝ)..1,
        t ^ 2 * innerKernelLeftThirdDerivative fixed (y + t * (x - y)) z) x := by
  let μ : Measure ℝ := volume.restrict (Set.Ioc 0 1)
  let F : ℝ → ℝ → ℝ := fun u t ↦
    t * innerKernelLeftSecondDerivative fixed (y + t * (u - y)) z
  let F' : ℝ → ℝ → ℝ := fun u t ↦
    t ^ 2 * innerKernelLeftThirdDerivative fixed (y + t * (u - y)) z
  have hFcont (u : ℝ) : Continuous (F u) := by
    dsimp [F, innerKernelLeftSecondDerivative]
    fun_prop
  have hF'cont (u : ℝ) : Continuous (F' u) := by
    dsimp [F', innerKernelLeftThirdDerivative]
    fun_prop
  have hF_meas : ∀ᶠ u in nhds x, AEStronglyMeasurable (F u) μ :=
    Filter.Eventually.of_forall fun u ↦ (hFcont u).aestronglyMeasurable
  have hF_int : Integrable (F x) μ := (hFcont x).integrableOn_Ioc
  have hF'_meas : AEStronglyMeasurable (F' x) μ :=
    (hF'cont x).aestronglyMeasurable
  have hbound : ∀ᵐ t ∂μ, ∀ u ∈ (Set.univ : Set ℝ), ‖F' u t‖ ≤ 1 := by
    filter_upwards [self_mem_ae_restrict (measurableSet_Ioc :
      MeasurableSet (Set.Ioc (0 : ℝ) 1))] with t ht u _
    have ht0 : 0 ≤ t := le_of_lt ht.1
    have ht1 : t ≤ 1 := ht.2
    have htsq : t ^ 2 ≤ 1 := by nlinarith
    change |t ^ 2 * innerKernelLeftThirdDerivative fixed (y + t * (u - y)) z| ≤ 1
    rw [abs_mul, abs_of_nonneg (sq_nonneg t)]
    exact mul_le_one₀ htsq (abs_nonneg _)
      (abs_innerKernelLeftThirdDerivative_le_one fixed hn hfrequency _ z)
  have hbound_int : Integrable (fun _ : ℝ ↦ (1 : ℝ)) μ :=
    continuous_const.integrableOn_Ioc
  have hdiff : ∀ᵐ t ∂μ, ∀ u ∈ (Set.univ : Set ℝ),
      HasDerivAt (F · t) (F' u t) u :=
    Filter.Eventually.of_forall fun t u _ ↦ by
      have harg : HasDerivAt (fun q : ℝ ↦ y + t * (q - y)) t u := by
        have heq : (fun q : ℝ ↦ y + t * (q - y)) =
            (fun q : ℝ ↦ t * (q - y) + y) := by
          funext q
          ring
        rw [heq]
        simpa only [id_eq, mul_one] using
          (((hasDerivAt_id u).sub_const y).const_mul t).add_const y
      have h :=
        (hasDerivAt_innerKernelLeftSecondDerivative_left fixed (y + t * (u - y)) z).comp
          u harg
      simpa only [F, F', Function.comp_def] using
        (h.const_mul t).congr_deriv (by ring)
  have hderiv := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := μ) (x₀ := x) (s := Set.univ) (F := F) (F' := F')
    (bound := fun _ ↦ (1 : ℝ)) (by simp) hF_meas hF_int hF'_meas hbound
      hbound_int hdiff).2
  have hrepr (u : ℝ) :
      deriv (fun v ↦ innerKernelCompactifiedChord fixed v y z) u = ∫ t, F u t ∂μ := by
    rw [(hasDerivAt_innerKernelCompactifiedChord_left fixed hn hfrequency u y z).deriv,
      intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
  rw [show (fun u ↦ deriv (fun v ↦ innerKernelCompactifiedChord fixed v y z) u) =
      (fun u ↦ ∫ t, F u t ∂μ) from funext hrepr]
  rw [intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
  exact hderiv

#print axioms hasDerivAt_innerKernelCompactifiedChord_leftDerivative

/-- The compactified chord has a third derivative in its first endpoint, including on the
diagonal. It is the interval average of the fourth kernel derivative with weight `t³`. -/
theorem hasDerivAt_innerKernelCompactifiedChord_leftSecondDerivative {n r : ℕ}
    (fixed : FixedParameters n r) (hn : 0 < n)
    (hfrequency : ∀ j, |fixed.innerFrequency j| ≤ 1) (x y z : ℝ) :
    HasDerivAt
      (fun u ↦ deriv
        (fun w ↦ deriv (fun v ↦ innerKernelCompactifiedChord fixed v y z) w) u)
      (∫ t in (0 : ℝ)..1,
        t ^ 3 * innerKernelLeftFourthDerivative fixed (y + t * (x - y)) z) x := by
  let μ : Measure ℝ := volume.restrict (Set.Ioc 0 1)
  let F : ℝ → ℝ → ℝ := fun u t ↦
    t ^ 2 * innerKernelLeftThirdDerivative fixed (y + t * (u - y)) z
  let F' : ℝ → ℝ → ℝ := fun u t ↦
    t ^ 3 * innerKernelLeftFourthDerivative fixed (y + t * (u - y)) z
  have hFcont (u : ℝ) : Continuous (F u) := by
    dsimp [F, innerKernelLeftThirdDerivative]
    fun_prop
  have hF'cont (u : ℝ) : Continuous (F' u) := by
    dsimp [F', innerKernelLeftFourthDerivative]
    fun_prop
  have hF_meas : ∀ᶠ u in nhds x, AEStronglyMeasurable (F u) μ :=
    Filter.Eventually.of_forall fun u ↦ (hFcont u).aestronglyMeasurable
  have hF_int : Integrable (F x) μ := (hFcont x).integrableOn_Ioc
  have hF'_meas : AEStronglyMeasurable (F' x) μ :=
    (hF'cont x).aestronglyMeasurable
  have hbound : ∀ᵐ t ∂μ, ∀ u ∈ (Set.univ : Set ℝ), ‖F' u t‖ ≤ 1 := by
    filter_upwards [self_mem_ae_restrict (measurableSet_Ioc :
      MeasurableSet (Set.Ioc (0 : ℝ) 1))] with t ht u _
    have ht0 : 0 ≤ t := le_of_lt ht.1
    have ht1 : t ≤ 1 := ht.2
    have htcube : t ^ 3 ≤ 1 := by
      simpa only [one_pow] using pow_le_pow_left₀ ht0 ht1 3
    change |t ^ 3 * innerKernelLeftFourthDerivative fixed (y + t * (u - y)) z| ≤ 1
    rw [abs_mul, abs_of_nonneg (pow_nonneg ht0 _)]
    exact mul_le_one₀ htcube (abs_nonneg _)
      (abs_innerKernelLeftFourthDerivative_le_one fixed hn hfrequency _ z)
  have hbound_int : Integrable (fun _ : ℝ ↦ (1 : ℝ)) μ :=
    continuous_const.integrableOn_Ioc
  have hdiff : ∀ᵐ t ∂μ, ∀ u ∈ (Set.univ : Set ℝ),
      HasDerivAt (F · t) (F' u t) u :=
    Filter.Eventually.of_forall fun t u _ ↦ by
      have harg : HasDerivAt (fun q : ℝ ↦ y + t * (q - y)) t u := by
        have heq : (fun q : ℝ ↦ y + t * (q - y)) =
            (fun q : ℝ ↦ t * (q - y) + y) := by
          funext q
          ring
        rw [heq]
        simpa only [id_eq, mul_one] using
          (((hasDerivAt_id u).sub_const y).const_mul t).add_const y
      have h :=
        (hasDerivAt_innerKernelLeftThirdDerivative_left fixed (y + t * (u - y)) z).comp
          u harg
      simpa only [F, F', Function.comp_def] using
        (h.const_mul (t ^ 2)).congr_deriv (by ring)
  have hderiv := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := μ) (x₀ := x) (s := Set.univ) (F := F) (F' := F')
    (bound := fun _ ↦ (1 : ℝ)) (by simp) hF_meas hF_int hF'_meas hbound
      hbound_int hdiff).2
  have hrepr (u : ℝ) :
      deriv (fun w ↦ deriv (fun v ↦ innerKernelCompactifiedChord fixed v y z) w) u =
        ∫ t, F u t ∂μ := by
    rw [(hasDerivAt_innerKernelCompactifiedChord_leftDerivative fixed hn hfrequency u y z).deriv,
      intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
  rw [show (fun u ↦ deriv
      (fun w ↦ deriv (fun v ↦ innerKernelCompactifiedChord fixed v y z) w) u) =
      (fun u ↦ ∫ t, F u t ∂μ) from funext hrepr]
  rw [intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
  exact hderiv

#print axioms hasDerivAt_innerKernelCompactifiedChord_leftSecondDerivative

/-- The pure second-endpoint second derivative is the swapped first-endpoint formula. -/
theorem hasDerivAt_innerKernelCompactifiedChord_rightDerivative {n r : ℕ}
    (fixed : FixedParameters n r) (hn : 0 < n)
    (hfrequency : ∀ j, |fixed.innerFrequency j| ≤ 1) (x y z : ℝ) :
    HasDerivAt
      (fun u ↦ deriv (fun v ↦ innerKernelCompactifiedChord fixed x v z) u)
      (∫ t in (0 : ℝ)..1,
        t ^ 2 * innerKernelLeftThirdDerivative fixed (x + t * (y - x)) z) y := by
  have hfun : (fun v ↦ innerKernelCompactifiedChord fixed x v z) =
      (fun v ↦ innerKernelCompactifiedChord fixed v x z) := by
    funext v
    exact innerKernelCompactifiedChord_symm fixed x v z
  rw [hfun]
  exact hasDerivAt_innerKernelCompactifiedChord_leftDerivative fixed hn hfrequency y x z

#print axioms hasDerivAt_innerKernelCompactifiedChord_rightDerivative

/-- The pure second-endpoint third derivative is the swapped first-endpoint formula. -/
theorem hasDerivAt_innerKernelCompactifiedChord_rightSecondDerivative {n r : ℕ}
    (fixed : FixedParameters n r) (hn : 0 < n)
    (hfrequency : ∀ j, |fixed.innerFrequency j| ≤ 1) (x y z : ℝ) :
    HasDerivAt
      (fun u ↦ deriv
        (fun w ↦ deriv (fun v ↦ innerKernelCompactifiedChord fixed x v z) w) u)
      (∫ t in (0 : ℝ)..1,
        t ^ 3 * innerKernelLeftFourthDerivative fixed (x + t * (y - x)) z) y := by
  have hfun : (fun v ↦ innerKernelCompactifiedChord fixed x v z) =
      (fun v ↦ innerKernelCompactifiedChord fixed v x z) := by
    funext v
    exact innerKernelCompactifiedChord_symm fixed x v z
  rw [hfun]
  exact hasDerivAt_innerKernelCompactifiedChord_leftSecondDerivative fixed hn hfrequency y x z

#print axioms hasDerivAt_innerKernelCompactifiedChord_rightSecondDerivative

/-- Differentiating the first-endpoint derivative in the second endpoint gives the
mixed second derivative, including on the diagonal. -/
theorem hasDerivAt_innerKernelCompactifiedChord_leftDerivative_right {n r : ℕ}
    (fixed : FixedParameters n r) (hn : 0 < n)
    (hfrequency : ∀ j, |fixed.innerFrequency j| ≤ 1) (x y z : ℝ) :
    HasDerivAt
      (fun u ↦ deriv (fun v ↦ innerKernelCompactifiedChord fixed v u z) x)
      (∫ t in (0 : ℝ)..1,
        (t * (1 - t)) * innerKernelLeftThirdDerivative fixed (y + t * (x - y)) z) y := by
  let μ : Measure ℝ := volume.restrict (Set.Ioc 0 1)
  let F : ℝ → ℝ → ℝ := fun u t ↦
    t * innerKernelLeftSecondDerivative fixed (u + t * (x - u)) z
  let F' : ℝ → ℝ → ℝ := fun u t ↦
    (t * (1 - t)) * innerKernelLeftThirdDerivative fixed (u + t * (x - u)) z
  have hFcont (u : ℝ) : Continuous (F u) := by
    dsimp [F, innerKernelLeftSecondDerivative]
    fun_prop
  have hF'cont (u : ℝ) : Continuous (F' u) := by
    dsimp [F', innerKernelLeftThirdDerivative]
    fun_prop
  have hF_meas : ∀ᶠ u in nhds y, AEStronglyMeasurable (F u) μ :=
    Filter.Eventually.of_forall fun u ↦ (hFcont u).aestronglyMeasurable
  have hF_int : Integrable (F y) μ := (hFcont y).integrableOn_Ioc
  have hF'_meas : AEStronglyMeasurable (F' y) μ :=
    (hF'cont y).aestronglyMeasurable
  have hbound : ∀ᵐ t ∂μ, ∀ u ∈ (Set.univ : Set ℝ), ‖F' u t‖ ≤ 1 := by
    filter_upwards [self_mem_ae_restrict (measurableSet_Ioc :
      MeasurableSet (Set.Ioc (0 : ℝ) 1))] with t ht u _
    have ht0 : 0 ≤ t := le_of_lt ht.1
    have ht1 : t ≤ 1 := ht.2
    have hfac0 : 0 ≤ t * (1 - t) := mul_nonneg ht0 (by linarith)
    have hfac1 : t * (1 - t) ≤ 1 :=
      mul_le_one₀ ht1 (by linarith) (by linarith)
    change |(t * (1 - t)) * innerKernelLeftThirdDerivative fixed (u + t * (x - u)) z| ≤ 1
    rw [abs_mul, abs_of_nonneg hfac0]
    exact mul_le_one₀ hfac1 (abs_nonneg _)
      (abs_innerKernelLeftThirdDerivative_le_one fixed hn hfrequency _ z)
  have hbound_int : Integrable (fun _ : ℝ ↦ (1 : ℝ)) μ :=
    continuous_const.integrableOn_Ioc
  have hdiff : ∀ᵐ t ∂μ, ∀ u ∈ (Set.univ : Set ℝ),
      HasDerivAt (F · t) (F' u t) u :=
    Filter.Eventually.of_forall fun t u _ ↦ by
      have harg : HasDerivAt (fun q : ℝ ↦ q + t * (x - q)) (1 - t) u := by
        have heq : (fun q : ℝ ↦ q + t * (x - q)) =
            (fun q : ℝ ↦ (1 - t) * q + t * x) := by
          funext q
          ring
        rw [heq]
        simpa only [id_eq, mul_one] using
          ((hasDerivAt_id u).const_mul (1 - t)).add_const (t * x)
      have h :=
        (hasDerivAt_innerKernelLeftSecondDerivative_left fixed (u + t * (x - u)) z).comp
          u harg
      simpa only [F, F', Function.comp_def] using
        (h.const_mul t).congr_deriv (by ring)
  have hderiv := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := μ) (x₀ := y) (s := Set.univ) (F := F) (F' := F')
    (bound := fun _ ↦ (1 : ℝ)) (by simp) hF_meas hF_int hF'_meas hbound
      hbound_int hdiff).2
  have hrepr (u : ℝ) :
      deriv (fun v ↦ innerKernelCompactifiedChord fixed v u z) x = ∫ t, F u t ∂μ := by
    rw [(hasDerivAt_innerKernelCompactifiedChord_left fixed hn hfrequency x u z).deriv,
      intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
  rw [show (fun u ↦ deriv (fun v ↦ innerKernelCompactifiedChord fixed v u z) x) =
      (fun u ↦ ∫ t, F u t ∂μ) from funext hrepr]
  rw [intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
  exact hderiv

#print axioms hasDerivAt_innerKernelCompactifiedChord_leftDerivative_right

/-- The second first-endpoint derivative can be differentiated in the second endpoint,
yielding an order-three mixed chord derivative even on the diagonal. -/
theorem hasDerivAt_innerKernelCompactifiedChord_leftSecondDerivative_right {n r : ℕ}
    (fixed : FixedParameters n r) (hn : 0 < n)
    (hfrequency : ∀ j, |fixed.innerFrequency j| ≤ 1) (x y z : ℝ) :
    HasDerivAt
      (fun u ↦ deriv
        (fun w ↦ deriv (fun v ↦ innerKernelCompactifiedChord fixed v u z) w) x)
      (∫ t in (0 : ℝ)..1,
        (t ^ 2 * (1 - t)) *
          innerKernelLeftFourthDerivative fixed (y + t * (x - y)) z) y := by
  let μ : Measure ℝ := volume.restrict (Set.Ioc 0 1)
  let F : ℝ → ℝ → ℝ := fun u t ↦
    t ^ 2 * innerKernelLeftThirdDerivative fixed (u + t * (x - u)) z
  let F' : ℝ → ℝ → ℝ := fun u t ↦
    (t ^ 2 * (1 - t)) * innerKernelLeftFourthDerivative fixed (u + t * (x - u)) z
  have hFcont (u : ℝ) : Continuous (F u) := by
    dsimp [F, innerKernelLeftThirdDerivative]
    fun_prop
  have hF'cont (u : ℝ) : Continuous (F' u) := by
    dsimp [F', innerKernelLeftFourthDerivative]
    fun_prop
  have hF_meas : ∀ᶠ u in nhds y, AEStronglyMeasurable (F u) μ :=
    Filter.Eventually.of_forall fun u ↦ (hFcont u).aestronglyMeasurable
  have hF_int : Integrable (F y) μ := (hFcont y).integrableOn_Ioc
  have hF'_meas : AEStronglyMeasurable (F' y) μ :=
    (hF'cont y).aestronglyMeasurable
  have hbound : ∀ᵐ t ∂μ, ∀ u ∈ (Set.univ : Set ℝ), ‖F' u t‖ ≤ 1 := by
    filter_upwards [self_mem_ae_restrict (measurableSet_Ioc :
      MeasurableSet (Set.Ioc (0 : ℝ) 1))] with t ht u _
    have ht0 : 0 ≤ t := le_of_lt ht.1
    have ht1 : t ≤ 1 := ht.2
    have htsq : t ^ 2 ≤ 1 := by
      simpa only [one_pow] using pow_le_pow_left₀ ht0 ht1 2
    have hfac0 : 0 ≤ t ^ 2 * (1 - t) := mul_nonneg (sq_nonneg t) (by linarith)
    have hfac1 : t ^ 2 * (1 - t) ≤ 1 :=
      mul_le_one₀ htsq (by linarith) (by linarith)
    change |(t ^ 2 * (1 - t)) *
      innerKernelLeftFourthDerivative fixed (u + t * (x - u)) z| ≤ 1
    rw [abs_mul, abs_of_nonneg hfac0]
    exact mul_le_one₀ hfac1 (abs_nonneg _)
      (abs_innerKernelLeftFourthDerivative_le_one fixed hn hfrequency _ z)
  have hbound_int : Integrable (fun _ : ℝ ↦ (1 : ℝ)) μ :=
    continuous_const.integrableOn_Ioc
  have hdiff : ∀ᵐ t ∂μ, ∀ u ∈ (Set.univ : Set ℝ),
      HasDerivAt (F · t) (F' u t) u :=
    Filter.Eventually.of_forall fun t u _ ↦ by
      have harg : HasDerivAt (fun q : ℝ ↦ q + t * (x - q)) (1 - t) u := by
        have heq : (fun q : ℝ ↦ q + t * (x - q)) =
            (fun q : ℝ ↦ (1 - t) * q + t * x) := by
          funext q
          ring
        rw [heq]
        simpa only [id_eq, mul_one] using
          ((hasDerivAt_id u).const_mul (1 - t)).add_const (t * x)
      have h :=
        (hasDerivAt_innerKernelLeftThirdDerivative_left fixed (u + t * (x - u)) z).comp
          u harg
      simpa only [F, F', Function.comp_def] using
        (h.const_mul (t ^ 2)).congr_deriv (by ring)
  have hderiv := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := μ) (x₀ := y) (s := Set.univ) (F := F) (F' := F')
    (bound := fun _ ↦ (1 : ℝ)) (by simp) hF_meas hF_int hF'_meas hbound
      hbound_int hdiff).2
  have hrepr (u : ℝ) :
      deriv (fun w ↦ deriv (fun v ↦ innerKernelCompactifiedChord fixed v u z) w) x =
        ∫ t, F u t ∂μ := by
    rw [(hasDerivAt_innerKernelCompactifiedChord_leftDerivative fixed hn hfrequency x u z).deriv,
      intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
  rw [show (fun u ↦ deriv
      (fun w ↦ deriv (fun v ↦ innerKernelCompactifiedChord fixed v u z) w) x) =
      (fun u ↦ ∫ t, F u t ∂μ) from funext hrepr]
  rw [intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
  exact hderiv

#print axioms hasDerivAt_innerKernelCompactifiedChord_leftSecondDerivative_right

/-- Differentiating the mixed second derivative once more in the second endpoint
gives the complementary order-three mixed chord derivative. -/
theorem hasDerivAt_innerKernelCompactifiedChord_leftDerivative_rightDerivative {n r : ℕ}
    (fixed : FixedParameters n r) (hn : 0 < n)
    (hfrequency : ∀ j, |fixed.innerFrequency j| ≤ 1) (x y z : ℝ) :
    HasDerivAt
      (fun u ↦ deriv
        (fun q ↦ deriv (fun v ↦ innerKernelCompactifiedChord fixed v q z) x) u)
      (∫ t in (0 : ℝ)..1,
        (t * (1 - t) ^ 2) *
          innerKernelLeftFourthDerivative fixed (y + t * (x - y)) z) y := by
  let μ : Measure ℝ := volume.restrict (Set.Ioc 0 1)
  let F : ℝ → ℝ → ℝ := fun u t ↦
    (t * (1 - t)) * innerKernelLeftThirdDerivative fixed (u + t * (x - u)) z
  let F' : ℝ → ℝ → ℝ := fun u t ↦
    (t * (1 - t) ^ 2) * innerKernelLeftFourthDerivative fixed (u + t * (x - u)) z
  have hFcont (u : ℝ) : Continuous (F u) := by
    dsimp [F, innerKernelLeftThirdDerivative]
    fun_prop
  have hF'cont (u : ℝ) : Continuous (F' u) := by
    dsimp [F', innerKernelLeftFourthDerivative]
    fun_prop
  have hF_meas : ∀ᶠ u in nhds y, AEStronglyMeasurable (F u) μ :=
    Filter.Eventually.of_forall fun u ↦ (hFcont u).aestronglyMeasurable
  have hF_int : Integrable (F y) μ := (hFcont y).integrableOn_Ioc
  have hF'_meas : AEStronglyMeasurable (F' y) μ :=
    (hF'cont y).aestronglyMeasurable
  have hbound : ∀ᵐ t ∂μ, ∀ u ∈ (Set.univ : Set ℝ), ‖F' u t‖ ≤ 1 := by
    filter_upwards [self_mem_ae_restrict (measurableSet_Ioc :
      MeasurableSet (Set.Ioc (0 : ℝ) 1))] with t ht u _
    have ht0 : 0 ≤ t := le_of_lt ht.1
    have ht1 : t ≤ 1 := ht.2
    have h1t0 : 0 ≤ 1 - t := by linarith
    have h1t1 : 1 - t ≤ 1 := by linarith
    have hsq : (1 - t) ^ 2 ≤ 1 := by
      simpa only [one_pow] using pow_le_pow_left₀ h1t0 h1t1 2
    have hfac0 : 0 ≤ t * (1 - t) ^ 2 := mul_nonneg ht0 (sq_nonneg _)
    have hfac1 : t * (1 - t) ^ 2 ≤ 1 :=
      mul_le_one₀ ht1 (sq_nonneg _) hsq
    change |(t * (1 - t) ^ 2) *
      innerKernelLeftFourthDerivative fixed (u + t * (x - u)) z| ≤ 1
    rw [abs_mul, abs_of_nonneg hfac0]
    exact mul_le_one₀ hfac1 (abs_nonneg _)
      (abs_innerKernelLeftFourthDerivative_le_one fixed hn hfrequency _ z)
  have hbound_int : Integrable (fun _ : ℝ ↦ (1 : ℝ)) μ :=
    continuous_const.integrableOn_Ioc
  have hdiff : ∀ᵐ t ∂μ, ∀ u ∈ (Set.univ : Set ℝ),
      HasDerivAt (F · t) (F' u t) u :=
    Filter.Eventually.of_forall fun t u _ ↦ by
      have harg : HasDerivAt (fun q : ℝ ↦ q + t * (x - q)) (1 - t) u := by
        have heq : (fun q : ℝ ↦ q + t * (x - q)) =
            (fun q : ℝ ↦ (1 - t) * q + t * x) := by
          funext q
          ring
        rw [heq]
        simpa only [id_eq, mul_one] using
          ((hasDerivAt_id u).const_mul (1 - t)).add_const (t * x)
      have h :=
        (hasDerivAt_innerKernelLeftThirdDerivative_left fixed (u + t * (x - u)) z).comp
          u harg
      simpa only [F, F', Function.comp_def] using
        (h.const_mul (t * (1 - t))).congr_deriv (by ring)
  have hderiv := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := μ) (x₀ := y) (s := Set.univ) (F := F) (F' := F')
    (bound := fun _ ↦ (1 : ℝ)) (by simp) hF_meas hF_int hF'_meas hbound
      hbound_int hdiff).2
  have hrepr (u : ℝ) :
      deriv (fun q ↦ deriv (fun v ↦ innerKernelCompactifiedChord fixed v q z) x) u =
        ∫ t, F u t ∂μ := by
    rw [(hasDerivAt_innerKernelCompactifiedChord_leftDerivative_right fixed hn hfrequency x u z).deriv,
      intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
  rw [show (fun u ↦ deriv
      (fun q ↦ deriv (fun v ↦ innerKernelCompactifiedChord fixed v q z) x) u) =
      (fun u ↦ ∫ t, F u t ∂μ) from funext hrepr]
  rw [intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
  exact hderiv

#print axioms hasDerivAt_innerKernelCompactifiedChord_leftDerivative_rightDerivative

end

end MMNNTrain

namespace MMNNTrain

open MeasureTheory

noncomputable section

/-- The compactified chord is jointly continuous in its two chord endpoints
and its source variable. -/
theorem continuous_innerKernelCompactifiedChord_joint {n r : ℕ} (fixed : FixedParameters n r) :
    Continuous (fun xyz : ℝ × ℝ × ℝ ↦
      innerKernelCompactifiedChord fixed xyz.1 xyz.2.1 xyz.2.2) := by
  have hx : Continuous (fun pt : (ℝ × ℝ × ℝ) × ℝ ↦ pt.1.1) :=
    continuous_fst.comp continuous_fst
  have hy : Continuous (fun pt : (ℝ × ℝ × ℝ) × ℝ ↦ pt.1.2.1) :=
    continuous_fst.comp (continuous_snd.comp continuous_fst)
  have hz : Continuous (fun pt : (ℝ × ℝ × ℝ) × ℝ ↦ pt.1.2.2) :=
    continuous_snd.comp (continuous_snd.comp continuous_fst)
  have ht : Continuous (fun pt : (ℝ × ℝ × ℝ) × ℝ ↦ pt.2) := continuous_snd
  have hfirst : Continuous (fun pt : (ℝ × ℝ × ℝ) × ℝ ↦
      pt.1.2.1 + pt.2 * (pt.1.1 - pt.1.2.1)) :=
    hy.add (ht.mul (hx.sub hy))
  have hjoint : Continuous (fun pt : (ℝ × ℝ × ℝ) × ℝ ↦
      innerKernelLeftDerivative fixed (pt.1.2.1 + pt.2 * (pt.1.1 - pt.1.2.1)) pt.1.2.2) :=
    by
      unfold innerKernelLeftDerivative
      apply continuous_const.mul
      exact continuous_finsetSum Finset.univ fun j _ ↦
        ((continuous_const.mul (Real.continuous_cos.comp
          ((continuous_const.mul hfirst).add continuous_const))).mul
          ((continuous_innerFeature fixed j).comp hz))
  have hrestricted : Continuous (fun xyz : ℝ × ℝ × ℝ ↦
      ∫ t in Set.Icc (0 : ℝ) 1,
        innerKernelLeftDerivative fixed (xyz.2.1 + t * (xyz.1 - xyz.2.1)) xyz.2.2) :=
    continuous_parametric_integral_of_continuous hjoint isCompact_Icc
  apply hrestricted.congr
  intro xyz
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
  exact (innerKernelCompactifiedChord_eq_integral fixed xyz.1 xyz.2.1 xyz.2.2).symm

private theorem continuous_intervalAverage_joint (F : (ℝ × ℝ × ℝ) → ℝ → ℝ)
    (hF : Continuous (fun p : (ℝ × ℝ × ℝ) × ℝ ↦ F p.1 p.2)) :
    Continuous (fun xyz : ℝ × ℝ × ℝ ↦ ∫ t in (0 : ℝ)..1, F xyz t) := by
  have hcontinuous : Continuous (fun xyz : ℝ × ℝ × ℝ ↦
      ∫ t in Set.Icc (0 : ℝ) 1, F xyz t ∂volume) :=
    continuous_parametric_integral_of_continuous hF isCompact_Icc
  convert hcontinuous using 1
  funext xyz
  rw [intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1),
    ← integral_Icc_eq_integral_Ioc]

private theorem continuous_innerKernelLeftThirdDerivative_joint {n r : ℕ}
    (fixed : FixedParameters n r) :
    Continuous (fun xz : ℝ × ℝ ↦ innerKernelLeftThirdDerivative fixed xz.1 xz.2) := by
  unfold innerKernelLeftThirdDerivative
  apply continuous_const.mul
  exact continuous_finsetSum Finset.univ fun j _ ↦
    ((continuous_const.mul (Real.continuous_cos.comp
      ((continuous_const.mul continuous_fst).add continuous_const))).mul
        ((continuous_innerFeature fixed j).comp continuous_snd))

private theorem continuous_innerKernelLeftFourthDerivative_joint {n r : ℕ}
    (fixed : FixedParameters n r) :
    Continuous (fun xz : ℝ × ℝ ↦ innerKernelLeftFourthDerivative fixed xz.1 xz.2) := by
  unfold innerKernelLeftFourthDerivative
  apply continuous_const.mul
  exact continuous_finsetSum Finset.univ fun j _ ↦
    ((continuous_const.mul (Real.continuous_sin.comp
      ((continuous_const.mul continuous_fst).add continuous_const))).mul
        ((continuous_innerFeature fixed j).comp continuous_snd))

private theorem continuous_weightedKernelDerivative_joint (D : ℝ → ℝ → ℝ)
    (hD : Continuous (fun xz : ℝ × ℝ ↦ D xz.1 xz.2))
    (w : ℝ → ℝ) (hw : Continuous w) :
    Continuous (fun xyz : ℝ × ℝ × ℝ ↦ ∫ t in (0 : ℝ)..1,
      w t * D (xyz.2.1 + t * (xyz.1 - xyz.2.1)) xyz.2.2) := by
  apply continuous_intervalAverage_joint
  have harg : Continuous (fun p : (ℝ × ℝ × ℝ) × ℝ ↦
      (p.1.2.1 + p.2 * (p.1.1 - p.1.2.1), p.1.2.2)) := by
    fun_prop
  exact (hw.comp continuous_snd).mul (hD.comp harg)

/-- All ten endpoint-jet source tests are jointly continuous in both chart
endpoints and the remaining source variable. -/
theorem continuous_innerKernelCompactifiedChordEndpointJetTest_joint {n r : ℕ}
    (fixed : FixedParameters n r) (j : Fin 10) :
    Continuous (fun xyz : ℝ × ℝ × ℝ ↦
      innerKernelCompactifiedChordEndpointJetTest fixed xyz.1 xyz.2.1 j xyz.2.2) := by
  fin_cases j
  · simpa [innerKernelCompactifiedChordEndpointJetTest] using
      continuous_innerKernelCompactifiedChord_joint fixed
  · simpa [innerKernelCompactifiedChordEndpointJetTest] using
      (continuous_weightedKernelDerivative_joint
        (innerKernelLeftSecondDerivative fixed)
        (continuous_innerKernelLeftSecondDerivative_joint fixed)
        (fun t ↦ t) continuous_id)
  · simpa [innerKernelCompactifiedChordEndpointJetTest, Function.comp_def] using
      (continuous_weightedKernelDerivative_joint
        (innerKernelLeftSecondDerivative fixed)
        (continuous_innerKernelLeftSecondDerivative_joint fixed)
        (fun t ↦ t) continuous_id).comp
        (by fun_prop : Continuous (fun xyz : ℝ × ℝ × ℝ ↦ (xyz.2.1, xyz.1, xyz.2.2)))
  · simpa [innerKernelCompactifiedChordEndpointJetTest] using
      (continuous_weightedKernelDerivative_joint
        (innerKernelLeftThirdDerivative fixed)
        (continuous_innerKernelLeftThirdDerivative_joint fixed)
        (fun t ↦ t ^ 2) (continuous_id.pow 2))
  · simpa [innerKernelCompactifiedChordEndpointJetTest] using
      (continuous_weightedKernelDerivative_joint
        (innerKernelLeftThirdDerivative fixed)
        (continuous_innerKernelLeftThirdDerivative_joint fixed)
        (fun t ↦ t * (1 - t))
        (continuous_id.mul (continuous_const.sub continuous_id)))
  · simpa [innerKernelCompactifiedChordEndpointJetTest, Function.comp_def] using
      (continuous_weightedKernelDerivative_joint
        (innerKernelLeftThirdDerivative fixed)
        (continuous_innerKernelLeftThirdDerivative_joint fixed)
        (fun t ↦ t ^ 2) (continuous_id.pow 2)).comp
        (by fun_prop : Continuous (fun xyz : ℝ × ℝ × ℝ ↦ (xyz.2.1, xyz.1, xyz.2.2)))
  · simpa [innerKernelCompactifiedChordEndpointJetTest] using
      (continuous_weightedKernelDerivative_joint
        (innerKernelLeftFourthDerivative fixed)
        (continuous_innerKernelLeftFourthDerivative_joint fixed)
        (fun t ↦ t ^ 3) (continuous_id.pow 3))
  · simpa [innerKernelCompactifiedChordEndpointJetTest] using
      (continuous_weightedKernelDerivative_joint
        (innerKernelLeftFourthDerivative fixed)
        (continuous_innerKernelLeftFourthDerivative_joint fixed)
        (fun t ↦ t ^ 2 * (1 - t))
        ((continuous_id.pow 2).mul (continuous_const.sub continuous_id)))
  · simpa [innerKernelCompactifiedChordEndpointJetTest] using
      (continuous_weightedKernelDerivative_joint
        (innerKernelLeftFourthDerivative fixed)
        (continuous_innerKernelLeftFourthDerivative_joint fixed)
        (fun t ↦ t * (1 - t) ^ 2)
        (continuous_id.mul ((continuous_const.sub continuous_id).pow 2)))
  · simpa [innerKernelCompactifiedChordEndpointJetTest, Function.comp_def] using
      (continuous_weightedKernelDerivative_joint
        (innerKernelLeftFourthDerivative fixed)
        (continuous_innerKernelLeftFourthDerivative_joint fixed)
        (fun t ↦ t ^ 3) (continuous_id.pow 3)).comp
        (by fun_prop : Continuous (fun xyz : ℝ × ℝ × ℝ ↦ (xyz.2.1, xyz.1, xyz.2.2)))

#print axioms continuous_innerKernelCompactifiedChordEndpointJetTest_joint

end

end MMNNTrain
