import MMNNTrain.Model.Target.PhaseLaw
import Mathlib.MeasureTheory.Integral.Prod

/-!
The non-adaptive Fubini form of full-period phase averaging.  The functions
`a` and `b` depend only on the first product coordinate, so the phase remains
an independent second coordinate.  This deliberately does not address a
curve selected using that phase or any other adaptive random input.
-/

namespace MMNNTrain

open MeasureTheory

noncomputable section

/-- Full-period phase averaging commutes with integration over an independent
finite base measure. -/
theorem integral_sin_add_mul_sin_add_prod_fullPeriodUniformMeasure
    {α : Type*} [MeasurableSpace α] (μ : Measure α) [IsFiniteMeasure μ]
    (a b : α → ℝ) (ha : Measurable a) (hb : Measurable b) :
    (∫ z : α × ℝ, Real.sin (a z.1 + z.2) * Real.sin (b z.1 + z.2)
      ∂μ.prod fullPeriodUniformMeasure) =
      ∫ u, Real.cos (a u - b u) / 2 ∂μ := by
  let f : α × ℝ → ℝ := fun z =>
    Real.sin (a z.1 + z.2) * Real.sin (b z.1 + z.2)
  have hf_meas : Measurable f := by
    dsimp [f]
    fun_prop
  have hf_integrable : Integrable f (μ.prod fullPeriodUniformMeasure) := by
    apply Integrable.of_bound hf_meas.aestronglyMeasurable 1
    filter_upwards with z
    rw [Real.norm_eq_abs, abs_mul]
    calc
      |Real.sin (a z.1 + z.2)| * |Real.sin (b z.1 + z.2)| ≤
          1 * |Real.sin (b z.1 + z.2)| :=
        mul_le_mul_of_nonneg_right (Real.abs_sin_le_one _) (abs_nonneg _)
      _ ≤ 1 * 1 :=
        mul_le_mul_of_nonneg_left (Real.abs_sin_le_one _) (by norm_num)
      _ = 1 := by norm_num
  calc
    (∫ z : α × ℝ, Real.sin (a z.1 + z.2) * Real.sin (b z.1 + z.2)
      ∂μ.prod fullPeriodUniformMeasure) =
        ∫ u, ∫ φ, f (u, φ) ∂fullPeriodUniformMeasure ∂μ := by
          exact integral_prod f hf_integrable
    _ = ∫ u, Real.cos (a u - b u) / 2 ∂μ := by
      apply integral_congr_ae
      filter_upwards with u
      exact integral_sin_add_mul_sin_add_fullPeriodUniformMeasure (a u) (b u)

/-- Full-period cosine averaging commutes with integration over the same
independent finite base measure. -/
theorem integral_cos_add_mul_cos_add_prod_fullPeriodUniformMeasure
    {α : Type*} [MeasurableSpace α] (μ : Measure α) [IsFiniteMeasure μ]
    (a b : α → ℝ) (ha : Measurable a) (hb : Measurable b) :
    (∫ z : α × ℝ, Real.cos (a z.1 + z.2) * Real.cos (b z.1 + z.2)
      ∂μ.prod fullPeriodUniformMeasure) =
      ∫ u, Real.cos (a u - b u) / 2 ∂μ := by
  let f : α × ℝ → ℝ := fun z =>
    Real.cos (a z.1 + z.2) * Real.cos (b z.1 + z.2)
  have hf_meas : Measurable f := by
    dsimp [f]
    fun_prop
  have hf_integrable : Integrable f (μ.prod fullPeriodUniformMeasure) := by
    apply Integrable.of_bound hf_meas.aestronglyMeasurable 1
    filter_upwards with z
    rw [Real.norm_eq_abs, abs_mul]
    calc
      |Real.cos (a z.1 + z.2)| * |Real.cos (b z.1 + z.2)| ≤
          1 * |Real.cos (b z.1 + z.2)| :=
        mul_le_mul_of_nonneg_right (Real.abs_cos_le_one _) (abs_nonneg _)
      _ ≤ 1 * 1 :=
        mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) (by norm_num)
      _ = 1 := by norm_num
  calc
    (∫ z : α × ℝ, Real.cos (a z.1 + z.2) * Real.cos (b z.1 + z.2)
      ∂μ.prod fullPeriodUniformMeasure) =
        ∫ u, ∫ φ, f (u, φ) ∂fullPeriodUniformMeasure ∂μ := by
          exact integral_prod f hf_integrable
    _ = ∫ u, Real.cos (a u - b u) / 2 ∂μ := by
      apply integral_congr_ae
      filter_upwards with u
      exact integral_cos_add_mul_cos_add_fullPeriodUniformMeasure (a u) (b u)

/-- Full-period mixed cosine-sine averaging commutes with integration over an
independent finite base measure. -/
theorem integral_cos_add_mul_sin_add_prod_fullPeriodUniformMeasure
    {α : Type*} [MeasurableSpace α] (μ : Measure α) [IsFiniteMeasure μ]
    (a b : α → ℝ) (ha : Measurable a) (hb : Measurable b) :
    (∫ z : α × ℝ, Real.cos (a z.1 + z.2) * Real.sin (b z.1 + z.2)
      ∂μ.prod fullPeriodUniformMeasure) =
      ∫ u, Real.sin (b u - a u) / 2 ∂μ := by
  calc
    (∫ z : α × ℝ, Real.cos (a z.1 + z.2) * Real.sin (b z.1 + z.2)
      ∂μ.prod fullPeriodUniformMeasure) =
        ∫ z, Real.sin ((a z.1 + Real.pi / 2) + z.2) *
          Real.sin (b z.1 + z.2) ∂μ.prod fullPeriodUniformMeasure := by
      apply integral_congr_ae
      filter_upwards with z
      rw [show (a z.1 + Real.pi / 2) + z.2 = (a z.1 + z.2) + Real.pi / 2 by ring,
        Real.sin_add_pi_div_two]
    _ = ∫ u, Real.cos ((a u + Real.pi / 2) - b u) / 2 ∂μ :=
      integral_sin_add_mul_sin_add_prod_fullPeriodUniformMeasure μ
        (fun u ↦ a u + Real.pi / 2) b (ha.add_const _) hb
    _ = ∫ u, Real.sin (b u - a u) / 2 ∂μ := by
      apply integral_congr_ae
      filter_upwards with u
      rw [show (a u + Real.pi / 2) - b u = (a u - b u) + Real.pi / 2 by ring,
        Real.cos_add_pi_div_two, show b u - a u = -(a u - b u) by ring,
        Real.sin_neg]

/-- Reversing the mixed factors reverses the phase difference in the averaged
correlation. -/
theorem integral_sin_add_mul_cos_add_prod_fullPeriodUniformMeasure
    {α : Type*} [MeasurableSpace α] (μ : Measure α) [IsFiniteMeasure μ]
    (a b : α → ℝ) (ha : Measurable a) (hb : Measurable b) :
    (∫ z : α × ℝ, Real.sin (a z.1 + z.2) * Real.cos (b z.1 + z.2)
      ∂μ.prod fullPeriodUniformMeasure) =
      ∫ u, Real.sin (a u - b u) / 2 ∂μ := by
  simpa only [mul_comm] using
    (integral_cos_add_mul_sin_add_prod_fullPeriodUniformMeasure μ b a hb ha)

/-- Sine and cosine products have identical full-period correlation after
averaging their common phase. -/
theorem integral_sin_add_mul_sin_add_prod_fullPeriodUniformMeasure_eq_cos
    {α : Type*} [MeasurableSpace α] (μ : Measure α) [IsFiniteMeasure μ]
    (a b : α → ℝ) (ha : Measurable a) (hb : Measurable b) :
    (∫ z : α × ℝ, Real.sin (a z.1 + z.2) * Real.sin (b z.1 + z.2)
      ∂μ.prod fullPeriodUniformMeasure) =
      ∫ z : α × ℝ, Real.cos (a z.1 + z.2) * Real.cos (b z.1 + z.2)
        ∂μ.prod fullPeriodUniformMeasure := by
  rw [integral_sin_add_mul_sin_add_prod_fullPeriodUniformMeasure μ a b ha hb,
    integral_cos_add_mul_cos_add_prod_fullPeriodUniformMeasure μ a b ha hb]

/-- Full-period mixed cosine-sine averaging remains valid after multiplication
by an integrable function of the independent base variable. -/
theorem integral_mul_cos_add_mul_sin_add_prod_fullPeriodUniformMeasure
    {α : Type*} [MeasurableSpace α] (μ : Measure α) [IsFiniteMeasure μ]
    (c a b : α → ℝ) (hc : Integrable c μ) (ha : Measurable a) (hb : Measurable b) :
    (∫ z : α × ℝ, c z.1 * Real.cos (a z.1 + z.2) * Real.sin (b z.1 + z.2)
      ∂μ.prod fullPeriodUniformMeasure) =
      ∫ x, c x * (Real.sin (b x - a x) / 2) ∂μ := by
  let f : α × ℝ → ℝ := fun z ↦
    c z.1 * Real.cos (a z.1 + z.2) * Real.sin (b z.1 + z.2)
  have hcosmeas : Measurable (fun z : α × ℝ ↦ Real.cos (a z.1 + z.2)) := by
    fun_prop
  have hsinmeas : Measurable (fun z : α × ℝ ↦ Real.sin (b z.1 + z.2)) := by
    fun_prop
  have hfmeas : AEStronglyMeasurable f (μ.prod fullPeriodUniformMeasure) := by
    dsimp [f]
    exact (hc.aestronglyMeasurable.comp_fst.mul hcosmeas.aestronglyMeasurable).mul
      hsinmeas.aestronglyMeasurable
  have hcProd : Integrable (fun z : α × ℝ ↦ c z.1)
      (μ.prod fullPeriodUniformMeasure) := hc.comp_fst _
  have hfBound : ∀ᵐ z ∂(μ.prod fullPeriodUniformMeasure), ‖f z‖ ≤ ‖c z.1‖ := by
    filter_upwards with z
    dsimp [f]
    rw [abs_mul, abs_mul]
    have hcos : |Real.cos (a z.1 + z.2)| ≤ 1 :=
      Real.abs_cos_le_one (a z.1 + z.2)
    have hsin : |Real.sin (b z.1 + z.2)| ≤ 1 :=
      Real.abs_sin_le_one (b z.1 + z.2)
    calc
      |c z.1| * |Real.cos (a z.1 + z.2)| * |Real.sin (b z.1 + z.2)| ≤
          |c z.1| * 1 * 1 := by gcongr
      _ = |c z.1| := by ring
  have hf : Integrable f (μ.prod fullPeriodUniformMeasure) :=
    Integrable.mono' hcProd.norm hfmeas hfBound
  have hinner (x : α) :
      ∫ θ, f (x, θ) ∂fullPeriodUniformMeasure =
        c x * ∫ θ, Real.cos (a x + θ) * Real.sin (b x + θ)
          ∂fullPeriodUniformMeasure := by
    rw [show (fun θ ↦ f (x, θ)) =
      fun θ ↦ c x * (Real.cos (a x + θ) * Real.sin (b x + θ)) by
        funext θ
        simp [f, mul_assoc], integral_const_mul]
  calc
    (∫ z : α × ℝ, f z ∂μ.prod fullPeriodUniformMeasure) =
        ∫ x, ∫ θ, f (x, θ) ∂fullPeriodUniformMeasure ∂μ := integral_prod f hf
    _ = ∫ x, c x * (Real.sin (b x - a x) / 2) ∂μ := by
      apply integral_congr_ae
      filter_upwards with x
      rw [hinner x, integral_cos_add_mul_sin_add_fullPeriodUniformMeasure]

end

end MMNNTrain
