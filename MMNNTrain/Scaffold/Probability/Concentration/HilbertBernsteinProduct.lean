import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.OuterMeasure.Basic

/-!
# Finite-product iteration for Hilbert cosh moment bounds

Role: reusable probability/concentration scaffold.
Manuscript support: `MMNN_GD.tex`, `lem: Bern`, finite-product iteration step.
This module is independent of the MMNN architecture and initialization.

This module iterates a one-coordinate cosh-norm moment bound over a finite product
law. It only uses the normed additive structure of the Hilbert space; the analytic
work needed to establish the one-step hypothesis is kept separate.
-/

namespace MMNNTrain

open MeasureTheory
open scoped ENNReal

noncomputable section

/-- The cosh of the norm of a sum of independent coordinate increments. -/
def hilbertBernsteinCoshNormSum {α E : Type*} [NormedAddCommGroup E]
    (t : ℝ) {n : ℕ} (Y : Fin n → α → E) (ω : Fin n → α) : ℝ :=
  Real.cosh (t * ‖∑ i, Y i (ω i)‖)

/-- A uniform one-coordinate cosh-MGF inequality iterates over a finite independent
product law. The conclusion also supplies integrability, so every displayed Bochner
integral is justified. The coordinate constants may vary, giving the sharp product
`∏ i, c i` rather than a common-constant power. -/
theorem hilbertBernstein_coshNormSum_pi_integrable_and_bound
    {α E : Type*} [MeasurableSpace α] [NormedAddCommGroup E]
    [MeasurableSpace E] [BorelSpace E] [MeasurableAdd₂ E]
    (n : ℕ) (μ : Fin n → Measure α) (Y : Fin n → α → E) (c : Fin n → ℝ) (t : ℝ)
    (hμ : ∀ i, IsProbabilityMeasure (μ i)) (ht : 0 ≤ t)
    (hY : ∀ i, Measurable (Y i)) (hc : ∀ i, 0 ≤ c i)
    (hstepInt : ∀ i x, Integrable
      (fun y ↦ Real.cosh (t * ‖x + Y i y‖)) (μ i))
    (hstep : ∀ i x,
      ∫ y, Real.cosh (t * ‖x + Y i y‖) ∂(μ i) ≤ c i * Real.cosh (t * ‖x‖)) :
    Integrable (hilbertBernsteinCoshNormSum t Y) (Measure.pi μ) ∧
      ∫ ω, hilbertBernsteinCoshNormSum t Y ω ∂(Measure.pi μ) ≤ ∏ i, c i := by
  induction n with
  | zero =>
      letI : ∀ i, IsProbabilityMeasure (μ i) := hμ
      constructor
      · simp [hilbertBernsteinCoshNormSum]
      · simp [hilbertBernsteinCoshNormSum]
  | succ n ih =>
      letI : ∀ i, IsProbabilityMeasure (μ i) := hμ
      let μ' : Fin n → Measure α := fun j ↦ μ j.succ
      let Y' : Fin n → α → E := fun j ↦ Y j.succ
      let c' : Fin n → ℝ := fun j ↦ c j.succ
      have hμ' : ∀ j, IsProbabilityMeasure (μ' j) := fun j ↦ hμ j.succ
      have hY' : ∀ j, Measurable (Y' j) := fun j ↦ hY j.succ
      have hc' : ∀ j, 0 ≤ c' j := fun j ↦ hc j.succ
      have hstepInt' : ∀ j x, Integrable
          (fun y ↦ Real.cosh (t * ‖x + Y' j y‖)) (μ' j) := by
        intro j x
        exact hstepInt j.succ x
      have hstep' : ∀ j x,
          ∫ y, Real.cosh (t * ‖x + Y' j y‖) ∂(μ' j) ≤
            c' j * Real.cosh (t * ‖x‖) := by
        intro j x
        exact hstep j.succ x
      have hrest := ih μ' Y' c' hμ' hY' hc' hstepInt' hstep'
      let restSum : (Fin n → α) → E := fun w ↦ ∑ j, Y' j (w j)
      let F : (α × (Fin n → α)) → ℝ := fun p ↦
        Real.cosh (t * ‖Y 0 p.1 + restSum p.2‖)
      have hrestSumMeas : Measurable restSum := by
        dsimp [restSum, Y']
        apply Finset.measurable_sum
        intro j hj
        exact (hY j.succ).comp (measurable_pi_apply j)
      have hsumPairMeas : Measurable (fun p : α × (Fin n → α) ↦
          Y 0 p.1 + restSum p.2) :=
        Measurable.add ((hY 0).comp measurable_fst) (hrestSumMeas.comp measurable_snd)
      have hFmeas : Measurable F := by
        dsimp [F]
        exact Real.continuous_cosh.measurable.comp
          (measurable_const.mul (continuous_norm.measurable.comp hsumPairMeas))
      have hsectionInt (w : Fin n → α) :
          Integrable (fun x : α ↦ F (x, w)) (μ 0) := by
        simpa [F, add_comm] using hstepInt 0 (restSum w)
      have hsectionBound (w : Fin n → α) :
          ∫ x, F (x, w) ∂(μ 0) ≤ c 0 * Real.cosh (t * ‖restSum w‖) := by
        simpa [F, add_comm] using hstep 0 (restSum w)
      have hnormSectionBound (w : Fin n → α) :
          ∫ x, ‖F (x, w)‖ ∂(μ 0) ≤ c 0 * Real.cosh (t * ‖restSum w‖) := by
        calc
          ∫ x, ‖F (x, w)‖ ∂(μ 0) = ∫ x, F (x, w) ∂(μ 0) := by
            apply integral_congr_ae
            filter_upwards with x
            rw [Real.norm_eq_abs, abs_of_pos (Real.cosh_pos _)]
          _ ≤ c 0 * Real.cosh (t * ‖restSum w‖) := hsectionBound w
      have houterMajor : Integrable
          (fun w : Fin n → α ↦ c 0 * Real.cosh (t * ‖restSum w‖)) (Measure.pi μ') := by
        simpa [hilbertBernsteinCoshNormSum, restSum, Y', mul_comm] using
          hrest.1.const_mul (c 0)
      have houterMeas : StronglyMeasurable
          (fun w : Fin n → α ↦ ∫ x, ‖F (x, w)‖ ∂(μ 0)) :=
        hFmeas.stronglyMeasurable.norm.integral_prod_left'
      have houterInt : Integrable
          (fun w : Fin n → α ↦ ∫ x, ‖F (x, w)‖ ∂(μ 0)) (Measure.pi μ') := by
        apply Integrable.mono' houterMajor houterMeas.aestronglyMeasurable
        filter_upwards with w
        rw [Real.norm_eq_abs, abs_of_nonneg
          (integral_nonneg fun x ↦ norm_nonneg (F (x, w)))]
        exact hnormSectionBound w
      have hpairInt : Integrable F ((μ 0).prod (Measure.pi μ')) := by
        apply (integrable_prod_iff' hFmeas.aestronglyMeasurable).2
        constructor
        · filter_upwards with w
          exact hsectionInt w
        · exact houterInt
      have hpairOuterInt : Integrable
          (fun w : Fin n → α ↦ ∫ x, F (x, w) ∂(μ 0)) (Measure.pi μ') :=
        hpairInt.swap.integral_prod_left
      let e : (Fin (n + 1) → α) ≃ᵐ α × (Fin n → α) :=
        MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ α) 0
      have hmp : MeasurePreserving e (Measure.pi μ) ((μ 0).prod (Measure.pi μ')) := by
        simpa [e, μ', Fin.zero_succAbove] using measurePreserving_piFinSuccAbove μ 0
      have hEval (p : α × (Fin n → α)) :
          hilbertBernsteinCoshNormSum t Y (e.symm p) = F p := by
        simp [hilbertBernsteinCoshNormSum, F, restSum, Y', e,
          MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv,
          Fin.sum_univ_succ, Fin.insertNth_zero, Equiv.coe_fn_mk,
          Fin.cons_succ, Fin.zero_succAbove, cast_eq, Fin.cons_zero]
      have hfullInt : Integrable (hilbertBernsteinCoshNormSum t Y) (Measure.pi μ) := by
        rw [← hmp.symm.integrable_comp_emb (MeasurableEquiv.measurableEmbedding _)]
        have hcomp : (fun p ↦ hilbertBernsteinCoshNormSum t Y (e.symm p)) = F := by
          funext p
          exact hEval p
        change Integrable (fun p ↦ hilbertBernsteinCoshNormSum t Y (e.symm p)) _
        rw [hcomp]
        exact hpairInt
      have hpairIntegral :
          ∫ p, F p ∂((μ 0).prod (Measure.pi μ')) =
            ∫ w, ∫ x, F (x, w) ∂(μ 0) ∂(Measure.pi μ') := by
        calc
          ∫ p, F p ∂((μ 0).prod (Measure.pi μ')) =
              ∫ q, F q.swap ∂((Measure.pi μ').prod (μ 0)) :=
            (integral_prod_swap F).symm
          _ = ∫ w, ∫ x, F (x, w) ∂(μ 0) ∂(Measure.pi μ') :=
            integral_prod (fun q ↦ F q.swap) hpairInt.swap
      have houterBound :
          ∫ w, ∫ x, F (x, w) ∂(μ 0) ∂(Measure.pi μ') ≤
            c 0 * ∏ j : Fin n, c j.succ := by
        calc
          ∫ w, ∫ x, F (x, w) ∂(μ 0) ∂(Measure.pi μ') ≤
              ∫ w, c 0 * Real.cosh (t * ‖restSum w‖) ∂(Measure.pi μ') :=
            integral_mono hpairOuterInt (hrest.1.const_mul (c 0)) hsectionBound
          _ = c 0 * ∫ w, Real.cosh (t * ‖restSum w‖) ∂(Measure.pi μ') := by
            rw [integral_const_mul]
          _ ≤ c 0 * ∏ j : Fin n, c j.succ := by
            exact mul_le_mul_of_nonneg_left hrest.2 (hc 0)
      constructor
      · exact hfullInt
      · calc
          ∫ ω, hilbertBernsteinCoshNormSum t Y ω ∂(Measure.pi μ) =
              ∫ p, F p ∂((μ 0).prod (Measure.pi μ')) := by
                rw [← hmp.symm.integral_comp']
                simp_rw [hEval]
          _ = ∫ w, ∫ x, F (x, w) ∂(μ 0) ∂(Measure.pi μ') := hpairIntegral
          _ ≤ c 0 * ∏ j : Fin n, c j.succ := houterBound
          _ = ∏ i : Fin (n + 1), c i := by rw [Fin.prod_univ_succ]

/-- A finite metric net transfers a pointwise norm bound to the whole tube,
with the sharp additive error `L * δ` from an `L`-Lipschitz envelope. The
chosen net representatives are required to lie in the tube so only its local
Lipschitz control is needed. -/
theorem hilbertBernstein_norm_le_of_finiteNet
    {β E I : Type*} [PseudoMetricSpace β] [NormedAddCommGroup E] [Fintype I]
    (f : β → E) (tube : Set β) (net : I → β) {epsilon L delta : ℝ}
    (hL : 0 ≤ L) (hdelta : 0 ≤ delta)
    (hLip : ∀ x ∈ tube, ∀ y ∈ tube, ‖f x - f y‖ ≤ L * dist x y)
    (hcover : ∀ x ∈ tube, ∃ i, net i ∈ tube ∧ dist x (net i) ≤ delta)
    (hnet : ∀ i, ‖f (net i)‖ ≤ epsilon) :
    ∀ x ∈ tube, ‖f x‖ ≤ epsilon + L * delta := by
  intro x hx
  obtain ⟨i, hiTube, hdist⟩ := hcover x hx
  calc
    ‖f x‖ = ‖(f x - f (net i)) + f (net i)‖ := by rw [sub_add_cancel]
    _ ≤ ‖f x - f (net i)‖ + ‖f (net i)‖ := norm_add_le _ _
    _ ≤ L * dist x (net i) + epsilon := add_le_add (hLip x hx (net i) hiTube) (hnet i)
    _ ≤ L * delta + epsilon :=
      add_le_add (mul_le_mul_of_nonneg_left hdist hL) le_rfl
    _ = epsilon + L * delta := by ring

/-- Pointwise tail estimates on a finite net imply a tube-wide norm bound outside
the sum of those tail probabilities, provided the samplewise Lipschitz envelope
is deterministic. No measurability of the tube-wide event is needed for this
outer-measure union bound. -/
theorem hilbertBernstein_measure_compl_uniformNetGoodEvent_le
    {Ω β E I : Type*} [MeasurableSpace Ω] [PseudoMetricSpace β]
    [NormedAddCommGroup E] [Fintype I]
    (μ : Measure Ω) (tube : Set β) (net : I → β) (f : β → Ω → E)
    {epsilon L delta : ℝ} (hL : 0 ≤ L) (hdelta : 0 ≤ delta)
    (hLip : ∀ ω x, x ∈ tube → ∀ y ∈ tube,
      ‖f x ω - f y ω‖ ≤ L * dist x y)
    (hcover : ∀ x ∈ tube, ∃ i, net i ∈ tube ∧ dist x (net i) ≤ delta)
    (tail : I → ℝ≥0∞)
    (htail : ∀ i, μ {ω | epsilon < ‖f (net i) ω‖} ≤ tail i) :
    μ {ω | ∀ x ∈ tube, ‖f x ω‖ ≤ epsilon + L * delta}ᶜ ≤ ∑ i, tail i := by
  let netBad : I → Set Ω := fun i ↦ {ω | epsilon < ‖f (net i) ω‖}
  have hbadSubset :
      {ω | ∀ x ∈ tube, ‖f x ω‖ ≤ epsilon + L * delta}ᶜ ⊆ ⋃ i, netBad i := by
    intro ω hω
    by_contra hnot
    have hnet : ∀ i, ‖f (net i) ω‖ ≤ epsilon := by
      intro i
      by_contra hbad
      apply hnot
      exact Set.mem_iUnion.mpr ⟨i, (lt_of_not_ge hbad)⟩
    apply hω
    exact hilbertBernstein_norm_le_of_finiteNet
      (fun x ↦ f x ω) tube net hL hdelta
      (fun x hx y hy ↦ hLip ω x hx y hy) hcover hnet
  calc
    μ {ω | ∀ x ∈ tube, ‖f x ω‖ ≤ epsilon + L * delta}ᶜ ≤ μ (⋃ i, netBad i) :=
      measure_mono hbadSubset
    _ ≤ ∑ i, μ (netBad i) := measure_iUnion_fintype_le μ netBad
    _ ≤ ∑ i, tail i := Finset.sum_le_sum fun i _ ↦ htail i

end

end MMNNTrain
