import MMNNTrain.Model.Analysis.BoundedIntervalSobolev10
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Integral.Average
import Mathlib.MeasureTheory.Integral.IntervalIntegral.DistLEIntegral

/-!
The elementary smooth-core embedding needed by the analytic compression
route.

This is deliberately an embedding only for globally `C^10` functions.  It
does not identify a weak Sobolev completion with pointwise representatives,
and it does not prove that the actual strict-complement field is bounded in
this norm.  The latter remains the analytic tail theorem needed by the main
argument.
-/

namespace MMNNTrain

open MeasureTheory Set

noncomputable section

/-- On the normalized source probability space, the `L¹` norm of a real
function is at most its `L²` norm. -/
theorem integral_norm_le_norm_normalizedIntervalL2 (g : ℝ → ℝ)
    (hg : MemLp g 2 normalizedIntervalMeasure) :
    ∫ x, ‖g x‖ ∂normalizedIntervalMeasure ≤ ‖hg.toLp g‖ := by
  let _ : IsProbabilityMeasure normalizedIntervalMeasure :=
    IsProbabilityMeasure.mk normalizedIntervalMeasure_univ
  have hLp : eLpNorm g 1 normalizedIntervalMeasure ≤ eLpNorm g 2 normalizedIntervalMeasure :=
    eLpNorm_le_eLpNorm_of_exponent_le (by norm_num) hg.aestronglyMeasurable
  calc
    ∫ x, ‖g x‖ ∂normalizedIntervalMeasure =
        (eLpNorm g 1 normalizedIntervalMeasure).toReal := by
      rw [integral_norm_eq_lintegral_enorm hg.aestronglyMeasurable,
        ← eLpNorm_one_eq_lintegral_enorm]
    _ ≤ (eLpNorm g 2 normalizedIntervalMeasure).toReal :=
      ENNReal.toReal_mono (by finiteness) hLp
    _ = ‖hg.toLp g‖ := (Lp.norm_toLp g hg).symm

/-- Every normalized-`L²` function has a point in the source interval whose
norm is no larger than its normalized `L²` norm. -/
theorem exists_mem_sourceIcc_norm_le_normalizedIntervalL2 (g : ℝ → ℝ)
    (hg : MemLp g 2 normalizedIntervalMeasure) :
    ∃ x ∈ Icc (-1 : ℝ) 1, ‖g x‖ ≤ ‖hg.toLp g‖ := by
  let _ : IsProbabilityMeasure normalizedIntervalMeasure :=
    IsProbabilityMeasure.mk normalizedIntervalMeasure_univ
  have hOne : MemLp g 1 normalizedIntervalMeasure := hg.mono_exponent (by norm_num)
  have hIntegrable : Integrable (fun x => ‖g x‖) normalizedIntervalMeasure :=
    (memLp_one_iff_integrable.mp hOne).norm
  have hOutside : normalizedIntervalMeasure (Icc (-1 : ℝ) 1)ᶜ = 0 := by
    simp only [normalizedIntervalMeasure, Measure.smul_apply,
      Measure.restrict_apply isClosed_Icc.measurableSet.compl, compl_inter_self, measure_empty,
      smul_zero]
  rcases exists_notMem_null_le_integral hIntegrable hOutside with ⟨x, hx, hxle⟩
  exact ⟨x, by simpa using hx, hxle.trans (integral_norm_le_norm_normalizedIntervalL2 g hg)⟩

/-- The variation of a continuous scalar function on any subinterval of the
source interval is at most twice its normalized `L²` norm. -/
theorem intervalIntegral_norm_le_two_mul_normalizedIntervalL2 (g : ℝ → ℝ)
    (hcontinuous : Continuous g) (hg : MemLp g 2 normalizedIntervalMeasure)
    {a b : ℝ} (ha : -1 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    ∫ x in a..b, ‖g x‖ ≤ 2 * ‖hg.toLp g‖ := by
  have hmono : (∫ x in a..b, ‖g x‖) ≤ ∫ x in (-1 : ℝ)..1, ‖g x‖ :=
    intervalIntegral.integral_mono_interval ha hab hb
      (ae_of_all _ fun x => norm_nonneg (g x)) (hcontinuous.norm.intervalIntegrable _ _)
  have hfull : (∫ x in (-1 : ℝ)..1, ‖g x‖) =
      2 * ∫ x, ‖g x‖ ∂normalizedIntervalMeasure := by
    calc
      ∫ x in (-1 : ℝ)..1, ‖g x‖ = ∫ x in Icc (-1 : ℝ) 1, ‖g x‖ := by
        rw [intervalIntegral.integral_of_le (by norm_num), integral_Icc_eq_integral_Ioc]
      _ = 2 * ∫ x, ‖g x‖ ∂normalizedIntervalMeasure := by
        rw [normalizedIntervalMeasure, integral_smul_measure]
        norm_num
        ring
  calc
    ∫ x in a..b, ‖g x‖ ≤ ∫ x in (-1 : ℝ)..1, ‖g x‖ := hmono
    _ = 2 * ∫ x, ‖g x‖ ∂normalizedIntervalMeasure := hfull
    _ ≤ 2 * ‖hg.toLp g‖ :=
      mul_le_mul_of_nonneg_left (integral_norm_le_norm_normalizedIntervalL2 g hg) (by norm_num)

/-- A derivative of order at most nine has oscillation on the source interval
bounded by twice the normalized `L²` norm of its successor derivative. -/
theorem norm_iteratedDeriv_sub_le_two_mul_normalizedIntervalL2 (f : ℝ → ℝ)
    (hf : ContDiff ℝ 10 f) (m : ℕ) (hm : m + 1 ≤ 10) {a b : ℝ}
    (ha : a ∈ Icc (-1 : ℝ) 1) (hb : b ∈ Icc (-1 : ℝ) 1) :
    ‖iteratedDeriv m f b - iteratedDeriv m f a‖ ≤
      2 * ‖normalizedIntervalIteratedDerivL2 f hf ⟨m + 1, Nat.lt_succ_iff.mpr hm⟩‖ := by
  let hmSmooth : ContDiff ℝ (m + 1) f := hf.of_le (by exact_mod_cast hm)
  have hderiv : Differentiable ℝ (iteratedDeriv m f) :=
    hmSmooth.differentiable_iteratedDeriv' m
  have hnext : Continuous (iteratedDeriv (m + 1) f) :=
    hmSmooth.continuous_iteratedDeriv' (m + 1)
  have hforward : ∀ {a b : ℝ}, a ∈ Icc (-1 : ℝ) 1 → b ∈ Icc (-1 : ℝ) 1 → a ≤ b →
      ‖iteratedDeriv m f b - iteratedDeriv m f a‖ ≤
        2 * ‖normalizedIntervalIteratedDerivL2 f hf ⟨m + 1, Nat.lt_succ_iff.mpr hm⟩‖ := by
    intro u v hu hv huv
    have hftc : ‖iteratedDeriv m f v - iteratedDeriv m f u‖ ≤
        ∫ t in u..v, ‖iteratedDeriv (m + 1) f t‖ := by
      apply norm_sub_le_integral_of_norm_deriv_le_of_le huv
      · exact hderiv.continuous.continuousOn
      · exact hderiv.differentiableOn
      · filter_upwards with t ht
        simp only [← iteratedDeriv_succ]
        exact le_rfl
      · exact hnext.norm.intervalIntegrable _ _
    calc
      ‖iteratedDeriv m f v - iteratedDeriv m f u‖ ≤
          ∫ t in u..v, ‖iteratedDeriv (m + 1) f t‖ := hftc
      _ ≤ 2 * ‖(normalizedInterval_iteratedDeriv_memLpTwo f hf
          ⟨m + 1, Nat.lt_succ_iff.mpr hm⟩).toLp (iteratedDeriv (m + 1) f)‖ :=
        intervalIntegral_norm_le_two_mul_normalizedIntervalL2 (iteratedDeriv (m + 1) f) hnext
          (normalizedInterval_iteratedDeriv_memLpTwo f hf
            ⟨m + 1, Nat.lt_succ_iff.mpr hm⟩) hu.1 huv hv.2
      _ = 2 * ‖normalizedIntervalIteratedDerivL2 f hf
          ⟨m + 1, Nat.lt_succ_iff.mpr hm⟩‖ := by
        rfl
  rcases le_total a b with hab | hba
  · exact hforward ha hb hab
  · have h := hforward hb ha hba
    calc
      ‖iteratedDeriv m f b - iteratedDeriv m f a‖ =
          ‖-(iteratedDeriv m f a - iteratedDeriv m f b)‖ := by
        rw [neg_sub]
      _ = ‖iteratedDeriv m f a - iteratedDeriv m f b‖ := norm_neg _
      _ ≤ 2 * ‖normalizedIntervalIteratedDerivL2 f hf
          ⟨m + 1, Nat.lt_succ_iff.mpr hm⟩‖ := h

/-- The smooth core of the normalized bounded-interval `H^10` space embeds
into `C^8`, with the explicit economical constant three. -/
theorem norm_iteratedDeriv_le_three_mul_normalizedIntervalH10Norm (f : ℝ → ℝ)
    (hf : ContDiff ℝ 10 f) (j : Fin 9) {x : ℝ} (hx : x ∈ Icc (-1 : ℝ) 1) :
    ‖iteratedDeriv j.1 f x‖ ≤ 3 * normalizedIntervalH10Norm f hf := by
  let j0 : Fin 11 := ⟨j.1, by omega⟩
  let j1 : Fin 11 := ⟨j.1 + 1, by omega⟩
  have hmem : MemLp (iteratedDeriv j.1 f) 2 normalizedIntervalMeasure :=
    normalizedInterval_iteratedDeriv_memLpTwo f hf j0
  rcases exists_mem_sourceIcc_norm_le_normalizedIntervalL2 (iteratedDeriv j.1 f) hmem with
    ⟨a, ha, hanchor⟩
  have hanchorLp : ‖iteratedDeriv j.1 f a‖ ≤ ‖normalizedIntervalIteratedDerivL2 f hf j0‖ := by
    simpa only [normalizedIntervalIteratedDerivL2] using hanchor
  have hanchorH : ‖iteratedDeriv j.1 f a‖ ≤ normalizedIntervalH10Norm f hf :=
    hanchorLp.trans (norm_normalizedIntervalIteratedDerivL2_le_normalizedIntervalH10Norm f hf j0)
  have hvariationLp : ‖iteratedDeriv j.1 f x - iteratedDeriv j.1 f a‖ ≤
      2 * ‖normalizedIntervalIteratedDerivL2 f hf j1‖ := by
    simpa only [j1] using
      (norm_iteratedDeriv_sub_le_two_mul_normalizedIntervalL2 f hf j.1 (by omega) ha hx)
  have hvariationH : ‖iteratedDeriv j.1 f x - iteratedDeriv j.1 f a‖ ≤
      2 * normalizedIntervalH10Norm f hf :=
    hvariationLp.trans <| mul_le_mul_of_nonneg_left
      (norm_normalizedIntervalIteratedDerivL2_le_normalizedIntervalH10Norm f hf j1) (by norm_num)
  calc
    ‖iteratedDeriv j.1 f x‖ ≤ ‖iteratedDeriv j.1 f a‖ +
        ‖iteratedDeriv j.1 f x - iteratedDeriv j.1 f a‖ :=
      norm_le_norm_add_norm_sub' _ _
    _ ≤ normalizedIntervalH10Norm f hf + 2 * normalizedIntervalH10Norm f hf :=
      add_le_add hanchorH hvariationH
    _ = 3 * normalizedIntervalH10Norm f hf := by ring

end

end MMNNTrain
