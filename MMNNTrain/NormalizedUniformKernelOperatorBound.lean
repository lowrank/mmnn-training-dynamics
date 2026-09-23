import MMNNTrain.NormalizedIntegralBounds
import Mathlib.MeasureTheory.Function.L2Space

/-!
# Uniform kernel bounds on normalized source `L²`

On the probability measure used for the source interval, a uniform bound on
an integral kernel controls both its action on every `L²` vector and the norm
of any operator represented by that kernel.  This is the normalized-measure
Schur estimate needed to turn a uniform empirical/population kernel event into
an operator comparison.
-/

namespace MMNNTrain

open MeasureTheory Set
open scoped ENNReal

noncomputable section

private instance : IsFiniteMeasure normalizedIntervalMeasure := ⟨by
  rw [normalizedIntervalMeasure_univ]
  norm_num⟩

private abbrev sourceL2 := Lp ℝ 2 normalizedIntervalMeasure

/-- An almost-everywhere uniformly bounded measurable kernel section acts on
normalized source `L²` with the same pointwise bound. -/
theorem abs_integral_kernel_mul_le_of_ae_uniform_bound
    (D : ℝ → ℝ → ℝ) {epsilon : ℝ} (hepsilon : 0 ≤ epsilon)
    (hDmeas : ∀ x, AEStronglyMeasurable (D x) normalizedIntervalMeasure)
    (x : ℝ)
    (hDbound : ∀ᵐ y ∂normalizedIntervalMeasure, |D x y| ≤ epsilon)
    (f : sourceL2) :
    |∫ y, D x y * f y ∂normalizedIntervalMeasure| ≤ epsilon * ‖f‖ := by
  have hDmem : MemLp (D x) 2 normalizedIntervalMeasure := by
    apply MemLp.of_bound (hDmeas x) epsilon
    filter_upwards [hDbound] with y hy
    simpa only [Real.norm_eq_abs] using hy
  let d : sourceL2 := hDmem.toLp (D x)
  have hdcoe : d =ᵐ[normalizedIntervalMeasure] D x := hDmem.coeFn_toLp
  have hdnorm : ‖d‖ ≤ epsilon := by
    have h := Lp.norm_le_of_ae_bound (p := (2 : ℝ≥0∞)) hepsilon
      (f := d) (by
        filter_upwards [hdcoe, hDbound] with y hy hbound
        rw [hy, Real.norm_eq_abs]
        exact hbound)
    simpa [d, normalizedIntervalMeasure_univ, measureUnivNNReal] using h
  have hint : (∫ y, D x y * f y ∂normalizedIntervalMeasure) = inner ℝ d f := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hdcoe] with y hy
    rw [hy, Real.inner_apply]
  rw [hint]
  exact (abs_real_inner_le_norm d f).trans
    (mul_le_mul_of_nonneg_right hdnorm (norm_nonneg f))

/-- Pointwise uniform-bound specialization of the preceding estimate. -/
theorem abs_integral_kernel_mul_le_of_uniform_bound
    (D : ℝ → ℝ → ℝ) {epsilon : ℝ} (hepsilon : 0 ≤ epsilon)
    (hDmeas : ∀ x, AEStronglyMeasurable (D x) normalizedIntervalMeasure)
    (hDbound : ∀ x y, |D x y| ≤ epsilon)
    (f : sourceL2) (x : ℝ) :
    |∫ y, D x y * f y ∂normalizedIntervalMeasure| ≤ epsilon * ‖f‖ :=
  abs_integral_kernel_mul_le_of_ae_uniform_bound D hepsilon hDmeas
    x (Filter.Eventually.of_forall fun y => hDbound x y) f

/-- If the difference of two bounded operators is represented by a uniformly
bounded measurable kernel, its action has the same `L²` bound. -/
theorem norm_sub_apply_le_of_uniform_kernel_bound
    (A B : sourceL2 →L[ℝ] sourceL2) (D : ℝ → ℝ → ℝ)
    {epsilon : ℝ} (hepsilon : 0 ≤ epsilon)
    (hDmeas : ∀ x, AEStronglyMeasurable (D x) normalizedIntervalMeasure)
    (hDbound : ∀ x y, |D x y| ≤ epsilon)
    (hAction : ∀ f : sourceL2,
      (A - B) f =ᵐ[normalizedIntervalMeasure]
        fun x => ∫ y, D x y * f y ∂normalizedIntervalMeasure)
    (f : sourceL2) :
    ‖(A - B) f‖ ≤ epsilon * ‖f‖ := by
  have hpoint : ∀ᵐ x ∂normalizedIntervalMeasure,
      ‖((A - B) f) x‖ ≤ epsilon * ‖f‖ := by
    filter_upwards [hAction f] with x hx
    rw [hx, Real.norm_eq_abs]
    exact abs_integral_kernel_mul_le_of_uniform_bound
      D hepsilon hDmeas hDbound f x
  have h := Lp.norm_le_of_ae_bound (p := (2 : ℝ≥0∞))
    (mul_nonneg hepsilon (norm_nonneg f)) hpoint
  simpa [normalizedIntervalMeasure_univ, measureUnivNNReal] using h

/-- Almost-everywhere uniform kernel control is sufficient for the `L²`
action bound. -/
theorem norm_sub_apply_le_of_ae_uniform_kernel_bound
    (A B : sourceL2 →L[ℝ] sourceL2) (D : ℝ → ℝ → ℝ)
    {epsilon : ℝ} (hepsilon : 0 ≤ epsilon)
    (hDmeas : ∀ x, AEStronglyMeasurable (D x) normalizedIntervalMeasure)
    (hDbound : ∀ᵐ x ∂normalizedIntervalMeasure,
      ∀ᵐ y ∂normalizedIntervalMeasure, |D x y| ≤ epsilon)
    (hAction : ∀ f : sourceL2,
      (A - B) f =ᵐ[normalizedIntervalMeasure]
        fun x => ∫ y, D x y * f y ∂normalizedIntervalMeasure)
    (f : sourceL2) :
    ‖(A - B) f‖ ≤ epsilon * ‖f‖ := by
  have hpoint : ∀ᵐ x ∂normalizedIntervalMeasure,
      ‖((A - B) f) x‖ ≤ epsilon * ‖f‖ := by
    filter_upwards [hAction f, hDbound] with x hx hxb
    rw [hx, Real.norm_eq_abs]
    exact abs_integral_kernel_mul_le_of_ae_uniform_bound
      D hepsilon hDmeas x hxb f
  have h := Lp.norm_le_of_ae_bound (p := (2 : ℝ≥0∞))
    (mul_nonneg hepsilon (norm_nonneg f)) hpoint
  simpa [normalizedIntervalMeasure_univ, measureUnivNNReal] using h

/-- Uniform kernel discrepancy implies the corresponding operator-norm
discrepancy on normalized source `L²`. -/
theorem norm_sub_le_of_uniform_kernel_bound
    (A B : sourceL2 →L[ℝ] sourceL2) (D : ℝ → ℝ → ℝ)
    {epsilon : ℝ} (hepsilon : 0 ≤ epsilon)
    (hDmeas : ∀ x, AEStronglyMeasurable (D x) normalizedIntervalMeasure)
    (hDbound : ∀ x y, |D x y| ≤ epsilon)
    (hAction : ∀ f : sourceL2,
      (A - B) f =ᵐ[normalizedIntervalMeasure]
        fun x => ∫ y, D x y * f y ∂normalizedIntervalMeasure) :
    ‖A - B‖ ≤ epsilon := by
  apply ContinuousLinearMap.opNorm_le_bound _ hepsilon
  intro f
  exact norm_sub_apply_le_of_uniform_kernel_bound
    A B D hepsilon hDmeas hDbound hAction f

/-- Almost-everywhere uniform kernel discrepancy implies operator-norm
discrepancy. -/
theorem norm_sub_le_of_ae_uniform_kernel_bound
    (A B : sourceL2 →L[ℝ] sourceL2) (D : ℝ → ℝ → ℝ)
    {epsilon : ℝ} (hepsilon : 0 ≤ epsilon)
    (hDmeas : ∀ x, AEStronglyMeasurable (D x) normalizedIntervalMeasure)
    (hDbound : ∀ᵐ x ∂normalizedIntervalMeasure,
      ∀ᵐ y ∂normalizedIntervalMeasure, |D x y| ≤ epsilon)
    (hAction : ∀ f : sourceL2,
      (A - B) f =ᵐ[normalizedIntervalMeasure]
        fun x => ∫ y, D x y * f y ∂normalizedIntervalMeasure) :
    ‖A - B‖ ≤ epsilon := by
  apply ContinuousLinearMap.opNorm_le_bound _ hepsilon
  intro f
  exact norm_sub_apply_le_of_ae_uniform_kernel_bound
    A B D hepsilon hDmeas hDbound hAction f

/-- A bound on the physical source square is enough because the normalized
source measure is supported on `[-1,1]`. -/
theorem norm_sub_le_of_uniform_kernel_bound_on_sourceIcc
    (A B : sourceL2 →L[ℝ] sourceL2) (D : ℝ → ℝ → ℝ)
    {epsilon : ℝ} (hepsilon : 0 ≤ epsilon)
    (hDmeas : ∀ x, AEStronglyMeasurable (D x) normalizedIntervalMeasure)
    (hDbound : ∀ x ∈ Icc (-1 : ℝ) 1, ∀ y ∈ Icc (-1 : ℝ) 1,
      |D x y| ≤ epsilon)
    (hAction : ∀ f : sourceL2,
      (A - B) f =ᵐ[normalizedIntervalMeasure]
        fun x => ∫ y, D x y * f y ∂normalizedIntervalMeasure) :
    ‖A - B‖ ≤ epsilon := by
  have hsource : ∀ᵐ x ∂normalizedIntervalMeasure, x ∈ Icc (-1 : ℝ) 1 := by
    rw [normalizedIntervalMeasure]
    exact Measure.ae_smul_measure (ae_restrict_mem measurableSet_Icc)
      (1 / 2 : ENNReal)
  apply norm_sub_le_of_ae_uniform_kernel_bound A B D hepsilon hDmeas
  · filter_upwards [hsource] with x hx
    filter_upwards [hsource] with y hy
    exact hDbound x hx y hy
  · exact hAction

end

end MMNNTrain
