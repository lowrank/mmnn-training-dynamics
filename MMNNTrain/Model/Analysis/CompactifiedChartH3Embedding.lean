import MMNNTrain.Model.Analysis.BoundedIntervalSobolev10Embedding
import Mathlib.MeasureTheory.Function.L2Space

/-!
# Elementary estimates for the two-endpoint chart

These estimates retain the Hilbert-valued norm before integration.  In
particular, their constants do not depend on the dimension of the range.
The full mixed-derivative `H³ → C¹` estimate requires a second application
of the one-dimensional estimate to Hilbert-valued sections.
-/

namespace MMNNTrain

open MeasureTheory Set

noncomputable section

/-- The normalized interval has a point where a Hilbert-valued section is
no larger than its `L²` norm. -/
theorem exists_mem_sourceIcc_norm_le_normalizedIntervalL2_vector
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (g : ℝ → E) (hg : MemLp g 2 normalizedIntervalMeasure) :
    ∃ x ∈ Icc (-1 : ℝ) 1, ‖g x‖ ≤ ‖hg.toLp g‖ := by
  let _ : IsProbabilityMeasure normalizedIntervalMeasure :=
    IsProbabilityMeasure.mk normalizedIntervalMeasure_univ
  have hOne : MemLp g 1 normalizedIntervalMeasure := hg.mono_exponent (by norm_num)
  have hIntegrable : Integrable (fun x ↦ ‖g x‖) normalizedIntervalMeasure :=
    (memLp_one_iff_integrable.mp hOne).norm
  have hOutside : normalizedIntervalMeasure (Icc (-1 : ℝ) 1)ᶜ = 0 := by
    simp only [normalizedIntervalMeasure, Measure.smul_apply,
      Measure.restrict_apply isClosed_Icc.measurableSet.compl, compl_inter_self, measure_empty,
      smul_zero]
  rcases exists_notMem_null_le_integral hIntegrable hOutside with ⟨x, hx, hxle⟩
  have hLp : eLpNorm g 1 normalizedIntervalMeasure ≤ eLpNorm g 2 normalizedIntervalMeasure :=
    eLpNorm_le_eLpNorm_of_exponent_le (by norm_num) hg.aestronglyMeasurable
  have hInt : ∫ x, ‖g x‖ ∂normalizedIntervalMeasure ≤ ‖hg.toLp g‖ := by
    calc
      ∫ x, ‖g x‖ ∂normalizedIntervalMeasure =
          (eLpNorm g 1 normalizedIntervalMeasure).toReal := by
        rw [integral_norm_eq_lintegral_enorm hg.aestronglyMeasurable,
          ← eLpNorm_one_eq_lintegral_enorm]
      _ ≤ (eLpNorm g 2 normalizedIntervalMeasure).toReal :=
        ENNReal.toReal_mono (by finiteness) hLp
      _ = ‖hg.toLp g‖ := (Lp.norm_toLp g hg).symm
  exact ⟨x, by simpa using hx, hxle.trans hInt⟩

/-- The full variation of a continuous vector-valued section is bounded by
twice its normalized `L²` norm. -/
theorem intervalIntegral_norm_le_two_mul_normalizedIntervalL2_vector
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (g : ℝ → E) (hcontinuous : Continuous g)
    (hg : MemLp g 2 normalizedIntervalMeasure)
    {a b : ℝ} (ha : -1 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    ∫ x in a..b, ‖g x‖ ≤ 2 * ‖hg.toLp g‖ := by
  have hmono : (∫ x in a..b, ‖g x‖) ≤ ∫ x in (-1 : ℝ)..1, ‖g x‖ :=
    intervalIntegral.integral_mono_interval ha hab hb
      (ae_of_all _ fun x ↦ norm_nonneg (g x)) (hcontinuous.norm.intervalIntegrable _ _)
  have hfull : (∫ x in (-1 : ℝ)..1, ‖g x‖) =
      2 * ∫ x, ‖g x‖ ∂normalizedIntervalMeasure := by
    calc
      ∫ x in (-1 : ℝ)..1, ‖g x‖ = ∫ x in Icc (-1 : ℝ) 1, ‖g x‖ := by
        rw [intervalIntegral.integral_of_le (by norm_num), integral_Icc_eq_integral_Ioc]
      _ = 2 * ∫ x, ‖g x‖ ∂normalizedIntervalMeasure := by
        rw [normalizedIntervalMeasure, integral_smul_measure]
        norm_num
        ring
  have hInt : ∫ x, ‖g x‖ ∂normalizedIntervalMeasure ≤ ‖hg.toLp g‖ := by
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
  exact hmono.trans (hfull.le.trans (mul_le_mul_of_nonneg_left hInt (by norm_num)))

/-- A dimension-free smooth `H¹ → C⁰` inequality on the normalized interval.
It is the section estimate to be iterated in the two chart coordinates. -/
theorem norm_le_normalizedIntervalL2_add_two_mul_derivL2_vector
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (g : ℝ → E) (hg : ContDiff ℝ 1 g)
    (h0 : MemLp g 2 normalizedIntervalMeasure)
    (h1 : MemLp (deriv g) 2 normalizedIntervalMeasure)
    {x : ℝ} (hx : x ∈ Icc (-1 : ℝ) 1) :
    ‖g x‖ ≤ ‖h0.toLp g‖ + 2 * ‖h1.toLp (deriv g)‖ := by
  rcases exists_mem_sourceIcc_norm_le_normalizedIntervalL2_vector g h0 with
    ⟨a, ha, hanchor⟩
  have hdifferentiable : Differentiable ℝ g := hg.differentiable (by norm_num)
  have hderiv : Continuous (deriv g) := hg.continuous_deriv (by norm_num)
  have hforward : ∀ {u v : ℝ}, u ∈ Icc (-1 : ℝ) 1 → v ∈ Icc (-1 : ℝ) 1 → u ≤ v →
      ‖g v - g u‖ ≤ 2 * ‖h1.toLp (deriv g)‖ := by
    intro u v hu hv huv
    have hftc : ‖g v - g u‖ ≤ ∫ t in u..v, ‖deriv g t‖ := by
      apply norm_sub_le_integral_of_norm_deriv_le_of_le huv
      · exact hg.continuous.continuousOn
      · exact hdifferentiable.differentiableOn
      · filter_upwards with t ht
        exact le_rfl
      · exact hderiv.norm.intervalIntegrable _ _
    exact hftc.trans <|
      intervalIntegral_norm_le_two_mul_normalizedIntervalL2_vector
        (deriv g) hderiv h1 hu.1 huv hv.2
  have hvariation : ‖g x - g a‖ ≤ 2 * ‖h1.toLp (deriv g)‖ := by
    rcases le_total a x with hax | hxa
    · exact hforward ha hx hax
    · calc
        ‖g x - g a‖ = ‖g a - g x‖ := norm_sub_rev _ _
        _ ≤ 2 * ‖h1.toLp (deriv g)‖ := hforward hx ha hxa
  calc
    ‖g x‖ ≤ ‖g a‖ + ‖g x - g a‖ := norm_le_norm_add_norm_sub' _ _
    _ ≤ ‖h0.toLp g‖ + 2 * ‖h1.toLp (deriv g)‖ := add_le_add hanchor hvariation

/-- An iterated, dimension-free rectangle estimate.  The four terms are the
iterated `L²` norms of a field, its two first derivatives, and its mixed
derivative when the section derivatives are identified with those fields.
The section regularity hypotheses are stated explicitly. -/
theorem norm_rectangle_le_iterated_sectionH1
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F Fx : ℝ → ℝ → E)
    (hF : ∀ y, MemLp (fun x ↦ F x y) 2 normalizedIntervalMeasure)
    (hFx : ∀ y, MemLp (fun x ↦ Fx x y) 2 normalizedIntervalMeasure)
    (hFcx : ∀ y, ContDiff ℝ 1 (fun x ↦ F x y))
    (hFdx : ∀ y, deriv (fun x ↦ F x y) = fun x ↦ Fx x y)
    (U V : ℝ → Lp E 2 normalizedIntervalMeasure)
    (hU : ∀ y, U y = (hF y).toLp (fun x ↦ F x y))
    (hV : ∀ y, V y = (hFx y).toLp (fun x ↦ Fx x y))
    (hUcy : ContDiff ℝ 1 U) (hVcy : ContDiff ℝ 1 V)
    (hU0 : MemLp U 2 normalizedIntervalMeasure)
    (hU1 : MemLp (deriv U) 2 normalizedIntervalMeasure)
    (hV0 : MemLp V 2 normalizedIntervalMeasure)
    (hV1 : MemLp (deriv V) 2 normalizedIntervalMeasure)
    {x y : ℝ} (hx : x ∈ Icc (-1 : ℝ) 1) (hy : y ∈ Icc (-1 : ℝ) 1) :
    ‖F x y‖ ≤
      (‖hU0.toLp U‖ + 2 * ‖hU1.toLp (deriv U)‖) +
        2 * (‖hV0.toLp V‖ + 2 * ‖hV1.toLp (deriv V)‖) := by
  have hslice : ‖F x y‖ ≤ ‖U y‖ + 2 * ‖V y‖ := by
    have h := norm_le_normalizedIntervalL2_add_two_mul_derivL2_vector
      (fun x ↦ F x y) (hFcx y) (hF y)
      (by simpa only [hFdx y] using hFx y) hx
    simpa only [hFdx y, hU y, hV y] using h
  have hUb : ‖U y‖ ≤ ‖hU0.toLp U‖ + 2 * ‖hU1.toLp (deriv U)‖ :=
    norm_le_normalizedIntervalL2_add_two_mul_derivL2_vector U hUcy hU0 hU1 hy
  have hVb : ‖V y‖ ≤ ‖hV0.toLp V‖ + 2 * ‖hV1.toLp (deriv V)‖ :=
    norm_le_normalizedIntervalL2_add_two_mul_derivL2_vector V hVcy hV0 hV1 hy
  exact hslice.trans <| add_le_add hUb (mul_le_mul_of_nonneg_left hVb (by norm_num))

/-- The square of the norm of a normalized `L²` section is its integrated
pointwise squared norm.  This is the norm identity used by Fubini when
converting the iterated rectangle estimate into a chart `H³` bound. -/
theorem norm_toLp_sq_eq_integral_norm_sq_normalizedInterval
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (g : ℝ → E) (hg : MemLp g 2 normalizedIntervalMeasure) :
    ‖hg.toLp g‖ ^ 2 = ∫ x, ‖g x‖ ^ 2 ∂normalizedIntervalMeasure := by
  rw [← real_inner_self_eq_norm_sq, MeasureTheory.L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hg.coeFn_toLp] with x hx
  rw [hx, real_inner_self_eq_norm_sq]

/-- Fubini identifies the iterated section norm with the product-chart
`L²` energy.  This avoids summing separate coordinate estimates with a
range-dimension loss. -/
theorem norm_section_toLp_sq_eq_integral_prod_norm_sq
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (F : ℝ → ℝ → E)
    (hF : ∀ y, MemLp (fun x ↦ F x y) 2 normalizedIntervalMeasure)
    (U : ℝ → Lp E 2 normalizedIntervalMeasure)
    (hU : ∀ y, U y = (hF y).toLp (fun x ↦ F x y))
    (hOuter : MemLp U 2 normalizedIntervalMeasure)
    (hProd : Integrable (fun p : ℝ × ℝ ↦ ‖F p.1 p.2‖ ^ 2)
      (normalizedIntervalMeasure.prod normalizedIntervalMeasure)) :
    ‖hOuter.toLp U‖ ^ 2 =
      ∫ p : ℝ × ℝ, ‖F p.1 p.2‖ ^ 2
        ∂normalizedIntervalMeasure.prod normalizedIntervalMeasure := by
  let _ : IsFiniteMeasure normalizedIntervalMeasure :=
    ⟨by rw [normalizedIntervalMeasure_univ]; norm_num⟩
  rw [norm_toLp_sq_eq_integral_norm_sq_normalizedInterval U hOuter]
  have hsection (y : ℝ) : ‖U y‖ ^ 2 =
      ∫ x, ‖F x y‖ ^ 2 ∂normalizedIntervalMeasure := by
    rw [hU y]
    exact norm_toLp_sq_eq_integral_norm_sq_normalizedInterval _ (hF y)
  simp_rw [hsection]
  exact (integral_prod_symm _ hProd).symm

end

end MMNNTrain
