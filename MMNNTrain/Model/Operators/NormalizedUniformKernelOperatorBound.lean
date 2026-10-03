import MMNNTrain.Model.Target.NormalizedIntegralBounds
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Prod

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

/-- The squared norm of a canonical `L²` representative is the integral of
the pointwise squared norm. -/
private theorem norm_toLp_sq_eq_integral_norm_sq
    {α E : Type*} [MeasurableSpace α] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {μ : Measure α} {u : α → E}
    (hu : MemLp u 2 μ) :
    ‖hu.toLp u‖ ^ 2 = ∫ x, ‖u x‖ ^ 2 ∂μ := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hu.coeFn_toLp] with x hx
  rw [hx, real_inner_self_eq_norm_sq]

/-- The squared norm of an `L²` scalar function is its integrated square. -/
private theorem norm_sq_eq_integral_sq_lp
    {α : Type*} [MeasurableSpace α] {μ : Measure α} (u : Lp ℝ 2 μ) :
    ‖u‖ ^ 2 = ∫ x, u x ^ 2 ∂μ := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  apply integral_congr_ae
  filter_upwards with x
  rw [Real.inner_apply]
  ring

/-- An `L²` kernel paired against an `L²` vector has an `L²`-represented
integral action whose norm is at most the product of the two `L²` norms.

The measurable kernel hypothesis, together with second-countability and
measurability of open sets in `E`, is used to obtain strongly measurable
sections of the chosen pointwise kernel; its product `MemLp` hypothesis then
gives sectionwise `L²` integrability almost everywhere. `SFinite μ` is the Fubini assumption
for the outer integral, while `SFinite ν` supports the section/Fubini
decomposition. The action itself is only required to be represented by an
element of `L²`, avoiding an unnecessary separate construction of that
element in applications. -/
theorem norm_L2_integral_inner_kernel_le
    {α β E : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSpace E] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [SecondCountableTopology E]
    [OpensMeasurableSpace E]
    {μ : Measure α} {ν : Measure β} [SFinite μ] [SFinite ν]
    (K : α × β → E) (hKmeas : Measurable K)
    (hK : MemLp K 2 (μ.prod ν)) (f : β → E) (hf : MemLp f 2 ν)
    (g : Lp ℝ 2 μ)
    (hAction : g =ᵐ[μ] fun x ↦ ∫ y, inner ℝ (K (x, y)) (f y) ∂ν) :
    ‖g‖ ≤ ‖hK.toLp K‖ * ‖hf.toLp f‖ := by
  let kernelEnergy : α → ℝ := fun x ↦ ∫ y, ‖K (x, y)‖ ^ 2 ∂ν
  let vectorEnergy : ℝ := ∫ y, ‖f y‖ ^ 2 ∂ν
  have hKernelSq : Integrable (fun z : α × β ↦ ‖K z‖ ^ 2) (μ.prod ν) :=
    (memLp_two_iff_integrable_sq_norm hK.1).mp hK
  have hKernelSections : ∀ᵐ x ∂μ,
      Integrable (fun y ↦ ‖K (x, y)‖ ^ 2) ν := by
    exact ((integrable_prod_iff hKernelSq.aestronglyMeasurable).mp hKernelSq).1
  have hKernelEnergyIntegrable : Integrable kernelEnergy μ := by
    simpa [kernelEnergy] using hKernelSq.integral_prod_left
  have hKernelEnergyFubini :
      (∫ x, kernelEnergy x ∂μ) = ∫ z, ‖K z‖ ^ 2 ∂(μ.prod ν) := by
    simpa [kernelEnergy] using (integral_prod (fun z : α × β ↦ ‖K z‖ ^ 2) hKernelSq).symm
  have hVectorEnergyNonneg : 0 ≤ vectorEnergy := by
    dsimp [vectorEnergy]
    exact integral_nonneg fun y ↦ sq_nonneg ‖f y‖
  have hKernelEnergyNonneg (x : α) : 0 ≤ kernelEnergy x := by
    dsimp [kernelEnergy]
    exact integral_nonneg fun y ↦ sq_nonneg ‖K (x, y)‖
  have hRowBound : ∀ᵐ x ∂μ,
      |∫ y, inner ℝ (K (x, y)) (f y) ∂ν| ≤
        Real.sqrt (kernelEnergy x) * Real.sqrt vectorEnergy := by
    filter_upwards [hKernelSections] with x hx
    have hKxMeas : Measurable (fun y ↦ K (x, y)) :=
      hKmeas.comp measurable_prodMk_left
    have hKx : MemLp (fun y ↦ K (x, y)) 2 ν :=
      (memLp_two_iff_integrable_sq_norm hKxMeas.aestronglyMeasurable).2 hx
    let KxL2 : Lp E 2 ν := hKx.toLp (fun y ↦ K (x, y))
    let fL2 : Lp E 2 ν := hf.toLp f
    have hInnerL2Integrable :
        Integrable (fun y ↦ inner ℝ (KxL2 y) (fL2 y)) ν :=
      L2.integrable_inner KxL2 fL2
    have hInnerAE :
        (fun y ↦ inner ℝ (K (x, y)) (f y)) =ᵐ[ν]
          fun y ↦ inner ℝ (KxL2 y) (fL2 y) := by
      filter_upwards [hKx.coeFn_toLp.symm, hf.coeFn_toLp.symm] with y hyK hyf
      rw [hyK, hyf]
    have hInnerIntegrable :
        Integrable (fun y ↦ inner ℝ (K (x, y)) (f y)) ν :=
      hInnerL2Integrable.congr hInnerAE.symm
    have hProductIntegrable :
        Integrable (fun y ↦ ‖K (x, y)‖ * ‖f y‖) ν :=
      hKx.norm.integrable_mul hf.norm
    have hKxHolder : MemLp (fun y ↦ K (x, y)) (ENNReal.ofReal (2 : ℝ)) ν := by
      simpa using hKx
    have hfHolder : MemLp f (ENNReal.ofReal (2 : ℝ)) ν := by
      simpa using hf
    have hHolder :=
      integral_mul_norm_le_Lp_mul_Lq Real.HolderConjugate.two_two hKxHolder hfHolder
    calc
      |∫ y, inner ℝ (K (x, y)) (f y) ∂ν| =
          ‖∫ y, inner ℝ (K (x, y)) (f y) ∂ν‖ := (Real.norm_eq_abs _).symm
      _ ≤ ∫ y, ‖inner ℝ (K (x, y)) (f y)‖ ∂ν := norm_integral_le_integral_norm _
      _ ≤ ∫ y, ‖K (x, y)‖ * ‖f y‖ ∂ν := by
        apply integral_mono_ae hInnerIntegrable.norm hProductIntegrable
        exact Filter.Eventually.of_forall fun y ↦ norm_inner_le_norm _ _
      _ ≤ Real.sqrt (kernelEnergy x) * Real.sqrt vectorEnergy := by
        simpa [kernelEnergy, vectorEnergy, Real.rpow_natCast, Real.sqrt_eq_rpow] using hHolder
  have hRowSqBound : ∀ᵐ x ∂μ,
      (∫ y, inner ℝ (K (x, y)) (f y) ∂ν) ^ 2 ≤ kernelEnergy x * vectorEnergy := by
    filter_upwards [hRowBound] with x hx
    have hnonneg : 0 ≤ Real.sqrt (kernelEnergy x) * Real.sqrt vectorEnergy :=
      mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    have hsq := (sq_le_sq₀ (abs_nonneg _) hnonneg).mpr hx
    simpa only [sq_abs, mul_pow, Real.sq_sqrt (hKernelEnergyNonneg x),
      Real.sq_sqrt hVectorEnergyNonneg] using hsq
  have hActionSqBound : ∀ᵐ x ∂μ,
      g x ^ 2 ≤ kernelEnergy x * vectorEnergy := by
    filter_upwards [hAction, hRowSqBound] with x hxAction hxBound
    rw [hxAction]
    exact hxBound
  have hgMemLp : MemLp g 2 μ := Lp.memLp g
  have hActionSqIntegrable : Integrable (fun x ↦ g x ^ 2) μ := hgMemLp.integrable_sq
  have hBoundSqIntegrable :
      Integrable (fun x ↦ kernelEnergy x * vectorEnergy) μ :=
    hKernelEnergyIntegrable.mul_const vectorEnergy
  have hIntegralSqBound :
      (∫ x, g x ^ 2 ∂μ) ≤ ∫ x, kernelEnergy x * vectorEnergy ∂μ :=
    integral_mono_ae hActionSqIntegrable hBoundSqIntegrable hActionSqBound
  have hKernelNormSq : ‖hK.toLp K‖ ^ 2 = ∫ z, ‖K z‖ ^ 2 ∂(μ.prod ν) :=
    norm_toLp_sq_eq_integral_norm_sq hK
  have hVectorNormSq : ‖hf.toLp f‖ ^ 2 = vectorEnergy := by
    simpa [vectorEnergy] using norm_toLp_sq_eq_integral_norm_sq hf
  have hActionNormSq : ‖g‖ ^ 2 = ∫ x, g x ^ 2 ∂μ :=
    norm_sq_eq_integral_sq_lp g
  have hSquared : ‖g‖ ^ 2 ≤ (‖hK.toLp K‖ * ‖hf.toLp f‖) ^ 2 := by
    calc
      ‖g‖ ^ 2 = ∫ x, g x ^ 2 ∂μ := hActionNormSq
      _ ≤ ∫ x, kernelEnergy x * vectorEnergy ∂μ := hIntegralSqBound
      _ = (∫ x, kernelEnergy x ∂μ) * vectorEnergy := by
        rw [integral_mul_const]
      _ = (∫ z, ‖K z‖ ^ 2 ∂(μ.prod ν)) * vectorEnergy := by
        rw [hKernelEnergyFubini]
      _ = (‖hK.toLp K‖ ^ 2) * (‖hf.toLp f‖ ^ 2) := by
        rw [← hKernelNormSq, ← hVectorNormSq]
      _ = (‖hK.toLp K‖ * ‖hf.toLp f‖) ^ 2 := by ring
  exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mp
    hSquared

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
