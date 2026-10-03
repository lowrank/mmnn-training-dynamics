import MMNNTrain.Model.Analysis.CompactifiedChartH3Embedding
import MMNNTrain.Model.Analysis.ParametricL2IccDerivative
import MMNNTrain.Initialization.Fields.ChordJets.InitializationFrozenHiddenTaylorChordJetMixedPartial

/-!
# The smooth scalar chord jet on the two-endpoint chart

The normalized source `L²` lift is applied to the first chart coordinate,
then differentiated in the second chart coordinate.  This realizes the
iterated Hilbert-valued rectangle estimate for each jet component.
-/

namespace MMNNTrain

open MeasureTheory Set

noncomputable section

/-- A chart field with its first coordinate restricted to the source
interval and the second coordinate retained as the parameter. -/
def chartFieldOnSource (f : ℝ × ℝ → ℝ) : ℝ × Icc (-1 : ℝ) 1 → ℝ :=
  fun p ↦ f (p.2, p.1)

theorem continuous_chartFieldOnSource (f : ℝ × ℝ → ℝ) (hf : Continuous f) :
    Continuous (chartFieldOnSource f) := by
  exact hf.comp (by fun_prop : Continuous (fun p : ℝ × Icc (-1 : ℝ) 1 ↦ ((p.2 : ℝ), p.1)))

/-- Every continuous chart section belongs to normalized source `L²`. -/
theorem chart_section_memLp (f : ℝ × ℝ → ℝ) (hf : Continuous f) (y : ℝ) :
    MemLp (fun x ↦ f (x, y)) 2 normalizedIntervalMeasure := by
  have hcont : Continuous (fun x ↦ f (x, y)) :=
    hf.comp (continuous_id.prodMk continuous_const)
  rw [memLp_two_iff_integrable_sq hcont.aestronglyMeasurable]
  rw [normalizedIntervalMeasure]
  exact (hcont.pow 2).integrableOn_Icc |>.smul_measure (by norm_num)

/-- The compact-source lift agrees with the usual `L²` representative of
each continuous chart section. -/
theorem chart_lift_eq_toLp (f : ℝ × ℝ → ℝ) (hf : Continuous f) (y : ℝ) :
    parametricL2Icc (chartFieldOnSource f) (continuous_chartFieldOnSource f hf) y =
      (chart_section_memLp f hf y).toLp (fun x ↦ f (x, y)) := by
  apply Lp.ext
  have hsource := parametricL2Icc_coeFn_ae_eq_of_eq_on_sourceIcc
    (chartFieldOnSource f) (continuous_chartFieldOnSource f hf)
    (fun y x ↦ f (x, y)) (by intro p x hx; rfl) y
  filter_upwards [hsource, (chart_section_memLp f hf y).coeFn_toLp] with x hx hy
  exact hx.trans hy.symm

/-- A jointly continuous chart field with a jointly continuous right
partial derivative lifts to a `C¹` curve of left-coordinate `L²` sections. -/
theorem contDiff_chart_lift_of_right_derivative
    (f fy : ℝ × ℝ → ℝ) (hf : Continuous f) (hfy : Continuous fy)
    (hderiv : ∀ x y, HasDerivAt (fun t ↦ f (x, t)) (fy (x, y)) y) :
    ContDiff ℝ 1
      (parametricL2Icc (chartFieldOnSource f) (continuous_chartFieldOnSource f hf)) := by
  apply contDiff_parametricL2Icc_of_joint_continuous_partial
    (chartFieldOnSource f) (chartFieldOnSource fy)
    (continuous_chartFieldOnSource f hf) (continuous_chartFieldOnSource fy hfy)
  intro t x
  exact hderiv x t

/-- The derivative of the chart `L²` lift is the lift of the right partial
derivative. -/
theorem deriv_chart_lift_eq_right_derivative
    (f fy : ℝ × ℝ → ℝ) (hf : Continuous f) (hfy : Continuous fy)
    (hderiv : ∀ x y, HasDerivAt (fun t ↦ f (x, t)) (fy (x, y)) y) :
    deriv (parametricL2Icc (chartFieldOnSource f) (continuous_chartFieldOnSource f hf)) =
      parametricL2Icc (chartFieldOnSource fy) (continuous_chartFieldOnSource fy hfy) := by
  exact deriv_parametricL2Icc_of_joint_continuous_partial
    (chartFieldOnSource f) (chartFieldOnSource fy)
    (continuous_chartFieldOnSource f hf) (continuous_chartFieldOnSource fy hfy)
    (by intro t x; exact hderiv x t)

/-- A continuous `L²`-valued chart curve is square-integrable on the
normalized compact parameter interval. -/
theorem chart_curve_memLp {E : Type*} [NormedAddCommGroup E]
    (U : ℝ → E) (hU : Continuous U) :
    MemLp U 2 normalizedIntervalMeasure := by
  rw [memLp_two_iff_integrable_sq_norm hU.aestronglyMeasurable]
  rw [normalizedIntervalMeasure]
  exact (hU.norm.pow 2).integrableOn_Icc |>.smul_measure (by norm_num)

/-- The scalar rectangle estimate for a field with continuous first
derivatives and the indicated mixed derivative.  Each norm on the right is
an iterated normalized chart `L²` norm. -/
theorem norm_chart_field_le_iterated_four_jet_norms
    (f fx fy fxy : ℝ × ℝ → ℝ)
    (hf : Continuous f) (hfx : Continuous fx) (hfy : Continuous fy)
    (hfxy : Continuous fxy)
    (hleft : ∀ x y, HasDerivAt (fun t ↦ f (t, y)) (fx (x, y)) x)
    (hright : ∀ x y, HasDerivAt (fun t ↦ f (x, t)) (fy (x, y)) y)
    (hfxright : ∀ x y, HasDerivAt (fun t ↦ fx (x, t)) (fxy (x, y)) y)
    {x y : ℝ} (hx : x ∈ Icc (-1 : ℝ) 1) (hy : y ∈ Icc (-1 : ℝ) 1) :
    ‖f (x, y)‖ ≤
      (‖(chart_curve_memLp _ (continuous_parametricL2Icc _
        (continuous_chartFieldOnSource f hf))).toLp
          (parametricL2Icc (chartFieldOnSource f) (continuous_chartFieldOnSource f hf))‖ +
        2 * ‖(chart_curve_memLp _ (continuous_parametricL2Icc _
          (continuous_chartFieldOnSource fy hfy))).toLp
          (parametricL2Icc (chartFieldOnSource fy) (continuous_chartFieldOnSource fy hfy))‖) +
        2 * (‖(chart_curve_memLp _ (continuous_parametricL2Icc _
          (continuous_chartFieldOnSource fx hfx))).toLp
          (parametricL2Icc (chartFieldOnSource fx) (continuous_chartFieldOnSource fx hfx))‖ +
        2 * ‖(chart_curve_memLp _ (continuous_parametricL2Icc _
          (continuous_chartFieldOnSource fxy hfxy))).toLp
          (parametricL2Icc (chartFieldOnSource fxy) (continuous_chartFieldOnSource fxy hfxy))‖) := by
  let U := parametricL2Icc (chartFieldOnSource f) (continuous_chartFieldOnSource f hf)
  let V := parametricL2Icc (chartFieldOnSource fx) (continuous_chartFieldOnSource fx hfx)
  let Uy := parametricL2Icc (chartFieldOnSource fy) (continuous_chartFieldOnSource fy hfy)
  let Vy := parametricL2Icc (chartFieldOnSource fxy) (continuous_chartFieldOnSource fxy hfxy)
  have hUcont : Continuous U := continuous_parametricL2Icc _ _
  have hVcont : Continuous V := continuous_parametricL2Icc _ _
  have hUycont : Continuous Uy := continuous_parametricL2Icc _ _
  have hVycont : Continuous Vy := continuous_parametricL2Icc _ _
  have hUderiv : deriv U = Uy := deriv_chart_lift_eq_right_derivative f fy hf hfy hright
  have hVderiv : deriv V = Vy := deriv_chart_lift_eq_right_derivative fx fxy hfx hfxy hfxright
  have hU1 : MemLp (deriv U) 2 normalizedIntervalMeasure := by
    rw [hUderiv]
    exact chart_curve_memLp Uy hUycont
  have hV1 : MemLp (deriv V) 2 normalizedIntervalMeasure := by
    rw [hVderiv]
    exact chart_curve_memLp Vy hVycont
  have hFcx (v : ℝ) : ContDiff ℝ 1 (fun u ↦ f (u, v)) := by
    apply contDiff_one_iff_deriv.mpr
    constructor
    · intro u
      exact (hleft u v).differentiableAt
    · have hderiv : deriv (fun u ↦ f (u, v)) = fun u ↦ fx (u, v) := by
        funext u
        exact (hleft u v).deriv
      rw [hderiv]
      exact hfx.comp (continuous_id.prodMk continuous_const)
  have hFdx (v : ℝ) : deriv (fun u ↦ f (u, v)) = fun u ↦ fx (u, v) := by
    funext u
    exact (hleft u v).deriv
  have hbound := norm_rectangle_le_iterated_sectionH1
    (fun u v ↦ f (u, v)) (fun u v ↦ fx (u, v))
    (fun v ↦ chart_section_memLp f hf v) (fun v ↦ chart_section_memLp fx hfx v)
    hFcx hFdx U V
    (fun v ↦ chart_lift_eq_toLp f hf v) (fun v ↦ chart_lift_eq_toLp fx hfx v)
    (contDiff_chart_lift_of_right_derivative f fy hf hfy hright)
    (contDiff_chart_lift_of_right_derivative fx fxy hfx hfxy hfxright)
    (chart_curve_memLp U hUcont) hU1 (chart_curve_memLp V hVcont) hV1 hx hy
  simpa only [U, V, hUderiv, hVderiv, Uy, Vy] using hbound

/-- The iterated normalized `L²` norm of one continuous chart jet field. -/
def chartJetIteratedL2Norm (f : ℝ × ℝ → ℝ) (hf : Continuous f) : ℝ :=
  ‖(chart_curve_memLp _ (continuous_parametricL2Icc _
    (continuous_chartFieldOnSource f hf))).toLp
      (parametricL2Icc (chartFieldOnSource f) (continuous_chartFieldOnSource f hf))‖

/-- The iterated norm is exactly the product-chart `L²` energy whenever the
continuous squared field has been supplied as an integrable function. -/
theorem chartJetIteratedL2Norm_sq
    (f : ℝ × ℝ → ℝ) (hf : Continuous f)
    (hint : Integrable (fun p : ℝ × ℝ ↦ ‖f p‖ ^ 2)
      (normalizedIntervalMeasure.prod normalizedIntervalMeasure)) :
    chartJetIteratedL2Norm f hf ^ 2 =
      ∫ p : ℝ × ℝ, ‖f p‖ ^ 2
        ∂normalizedIntervalMeasure.prod normalizedIntervalMeasure := by
  exact norm_section_toLp_sq_eq_integral_prod_norm_sq
    (fun x y ↦ f (x, y)) (fun y ↦ chart_section_memLp f hf y)
    (parametricL2Icc (chartFieldOnSource f) (continuous_chartFieldOnSource f hf))
    (fun y ↦ chart_lift_eq_toLp f hf y)
    (chart_curve_memLp _ (continuous_parametricL2Icc _ _)) hint

/-- The base field of a complete ten-component chord jet satisfies the
dimension-free rectangle estimate. -/
theorem norm_chordCoefficientJet3Mixed_zero_le
    (F : Fin 10 → ℝ × ℝ → ℝ) (h : ChordCoefficientJet3Mixed F)
    {x y : ℝ} (hx : x ∈ Icc (-1 : ℝ) 1) (hy : y ∈ Icc (-1 : ℝ) 1) :
    ‖F 0 (x, y)‖ ≤
      (chartJetIteratedL2Norm (F 0) (h.jet3.continuous 0) +
        2 * chartJetIteratedL2Norm (F 2) (h.jet3.continuous 2)) +
      2 * (chartJetIteratedL2Norm (F 1) (h.jet3.continuous 1) +
        2 * chartJetIteratedL2Norm (F 4) (h.jet3.continuous 4)) := by
  exact norm_chart_field_le_iterated_four_jet_norms
    (F 0) (F 1) (F 2) (F 4)
    (h.jet3.continuous 0) (h.jet3.continuous 1)
    (h.jet3.continuous 2) (h.jet3.continuous 4)
    h.jet3.zero_left h.jet3.zero_right h.jet3.one_right hx hy

/-- The first left derivative has the same rectangle bound using jet
components of total order at most three. -/
theorem norm_chordCoefficientJet3Mixed_one_le
    (F : Fin 10 → ℝ × ℝ → ℝ) (h : ChordCoefficientJet3Mixed F)
    {x y : ℝ} (hx : x ∈ Icc (-1 : ℝ) 1) (hy : y ∈ Icc (-1 : ℝ) 1) :
    ‖F 1 (x, y)‖ ≤
      (chartJetIteratedL2Norm (F 1) (h.jet3.continuous 1) +
        2 * chartJetIteratedL2Norm (F 4) (h.jet3.continuous 4)) +
      2 * (chartJetIteratedL2Norm (F 3) (h.jet3.continuous 3) +
        2 * chartJetIteratedL2Norm (F 7) (h.jet3.continuous 7)) := by
  exact norm_chart_field_le_iterated_four_jet_norms
    (F 1) (F 3) (F 4) (F 7)
    (h.jet3.continuous 1) (h.jet3.continuous 3)
    (h.jet3.continuous 4) (h.jet3.continuous 7)
    h.jet3.one_left h.jet3.one_right h.jet3.three_right hx hy

/-- The first right derivative has the same rectangle bound; this is the
branch requiring the completed mixed-partial edge. -/
theorem norm_chordCoefficientJet3Mixed_two_le
    (F : Fin 10 → ℝ × ℝ → ℝ) (h : ChordCoefficientJet3Mixed F)
    {x y : ℝ} (hx : x ∈ Icc (-1 : ℝ) 1) (hy : y ∈ Icc (-1 : ℝ) 1) :
    ‖F 2 (x, y)‖ ≤
      (chartJetIteratedL2Norm (F 2) (h.jet3.continuous 2) +
        2 * chartJetIteratedL2Norm (F 5) (h.jet3.continuous 5)) +
      2 * (chartJetIteratedL2Norm (F 4) (h.jet3.continuous 4) +
        2 * chartJetIteratedL2Norm (F 8) (h.jet3.continuous 8)) := by
  exact norm_chart_field_le_iterated_four_jet_norms
    (F 2) (F 4) (F 5) (F 8)
    (h.jet3.continuous 2) (h.jet3.continuous 4)
    (h.jet3.continuous 5) (h.jet3.continuous 8)
    h.two_left h.jet3.two_right h.jet3.four_right hx hy

/-- The ten normalized chart `L²` components assembled as a Hilbert jet. -/
def chordCoefficientJet3MixedH3Jet
    (F : Fin 10 → ℝ × ℝ → ℝ) (h : ChordCoefficientJet3Mixed F) :
    PiLp 2 (fun _ : Fin 10 ↦ Lp (Lp ℝ 2 normalizedIntervalMeasure) 2
      normalizedIntervalMeasure) :=
  WithLp.toLp 2 (fun j : Fin 10 ↦
    (chart_curve_memLp _ (continuous_parametricL2Icc _
      (continuous_chartFieldOnSource (F j) (h.jet3.continuous j)))).toLp
      (parametricL2Icc (chartFieldOnSource (F j))
        (continuous_chartFieldOnSource (F j) (h.jet3.continuous j))))

/-- The Hilbert `H³` norm of the ten smooth chart-jet components. -/
def chordCoefficientJet3MixedH3Norm
    (F : Fin 10 → ℝ × ℝ → ℝ) (h : ChordCoefficientJet3Mixed F) : ℝ :=
  ‖chordCoefficientJet3MixedH3Jet F h‖

/-- The Hilbert jet norm is the sum of the ten product-chart squared `L²`
energies.  The integrability hypotheses expose the exact Fubini requirement
used in this identity. -/
theorem chordCoefficientJet3MixedH3Norm_sq
    (F : Fin 10 → ℝ × ℝ → ℝ) (h : ChordCoefficientJet3Mixed F)
    (hint : ∀ j : Fin 10, Integrable (fun p : ℝ × ℝ ↦ ‖F j p‖ ^ 2)
      (normalizedIntervalMeasure.prod normalizedIntervalMeasure)) :
    chordCoefficientJet3MixedH3Norm F h ^ 2 =
      ∑ j : Fin 10, ∫ p : ℝ × ℝ, ‖F j p‖ ^ 2
        ∂normalizedIntervalMeasure.prod normalizedIntervalMeasure := by
  calc
    chordCoefficientJet3MixedH3Norm F h ^ 2 =
        ∑ j : Fin 10, chartJetIteratedL2Norm (F j) (h.jet3.continuous j) ^ 2 := by
      simpa only [chordCoefficientJet3MixedH3Norm, chordCoefficientJet3MixedH3Jet,
        chartJetIteratedL2Norm] using
        (PiLp.norm_sq_eq_of_L2
          (fun _ : Fin 10 ↦ Lp (Lp ℝ 2 normalizedIntervalMeasure) 2
            normalizedIntervalMeasure) (chordCoefficientJet3MixedH3Jet F h))
    _ = ∑ j : Fin 10, ∫ p : ℝ × ℝ, ‖F j p‖ ^ 2
          ∂normalizedIntervalMeasure.prod normalizedIntervalMeasure := by
      apply Finset.sum_congr rfl
      intro j hj
      exact chartJetIteratedL2Norm_sq (F j) (h.jet3.continuous j) (hint j)

/-- Every individual chart-jet `L²` component is bounded by the full
Hilbert `H³` jet norm. -/
theorem chartJetIteratedL2Norm_le_chordCoefficientJet3MixedH3Norm
    (F : Fin 10 → ℝ × ℝ → ℝ) (h : ChordCoefficientJet3Mixed F) (j : Fin 10) :
    chartJetIteratedL2Norm (F j) (h.jet3.continuous j) ≤
      chordCoefficientJet3MixedH3Norm F h := by
  simpa only [chordCoefficientJet3MixedH3Norm, chordCoefficientJet3MixedH3Jet,
    chartJetIteratedL2Norm] using
    (PiLp.norm_apply_le (chordCoefficientJet3MixedH3Jet F h) j)

/-- The two-dimensional smooth-core `H³ → C¹` estimate for a complete
scalar chord jet.  The constant nine follows from two applications of the
normalized one-dimensional estimate. -/
theorem chordCoefficientJet3Mixed_H3_to_C1
    (F : Fin 10 → ℝ × ℝ → ℝ) (h : ChordCoefficientJet3Mixed F)
    {x y : ℝ} (hx : x ∈ Icc (-1 : ℝ) 1) (hy : y ∈ Icc (-1 : ℝ) 1) :
    ‖F 0 (x, y)‖ ≤ 9 * chordCoefficientJet3MixedH3Norm F h ∧
    ‖F 1 (x, y)‖ ≤ 9 * chordCoefficientJet3MixedH3Norm F h ∧
    ‖F 2 (x, y)‖ ≤ 9 * chordCoefficientJet3MixedH3Norm F h := by
  have h0 := norm_chordCoefficientJet3Mixed_zero_le F h hx hy
  have h1 := norm_chordCoefficientJet3Mixed_one_le F h hx hy
  have h2 := norm_chordCoefficientJet3Mixed_two_le F h hx hy
  have hb0 := chartJetIteratedL2Norm_le_chordCoefficientJet3MixedH3Norm F h 0
  have hb1 := chartJetIteratedL2Norm_le_chordCoefficientJet3MixedH3Norm F h 1
  have hb2 := chartJetIteratedL2Norm_le_chordCoefficientJet3MixedH3Norm F h 2
  have hb3 := chartJetIteratedL2Norm_le_chordCoefficientJet3MixedH3Norm F h 3
  have hb4 := chartJetIteratedL2Norm_le_chordCoefficientJet3MixedH3Norm F h 4
  have hb5 := chartJetIteratedL2Norm_le_chordCoefficientJet3MixedH3Norm F h 5
  have hb7 := chartJetIteratedL2Norm_le_chordCoefficientJet3MixedH3Norm F h 7
  have hb8 := chartJetIteratedL2Norm_le_chordCoefficientJet3MixedH3Norm F h 8
  constructor
  · linarith
  constructor
  · linarith
  · linarith

end

end MMNNTrain
