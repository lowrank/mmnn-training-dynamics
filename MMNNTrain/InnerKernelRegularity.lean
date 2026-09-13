import MMNNTrain.InnerKernel
import MMNNTrain.ResidualRegularity

/-!
Joint continuity and compact-source integrability for the finite inner
kernel.  These facts are qualitative inputs for the later integral-operator
arguments; they make no width or concentration assertion.
-/

namespace MMNNTrain

open MeasureTheory

noncomputable section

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
