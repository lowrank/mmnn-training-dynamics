import MMNNTrain.InnerKernelRegularity
import MMNNTrain.InnerKernelCrossBounds
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
The derivative-valued diagonal section of the compactified inner-kernel chord.

This module supplies the literal diagonal definition from the manuscript.  It
does not yet prove joint continuity of the two-parameter chart; that requires
the interval-average identity recorded as a later analytic task.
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

end

end MMNNTrain
