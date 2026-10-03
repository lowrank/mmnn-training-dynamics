import MMNNTrain.Model.Calculus.PopulationLoss
import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.Topology.MetricSpace.Bounded

/-!
Uniform domination on the compact parameter/source rectangle used for
population-loss differentiation.  The measure lemma intentionally works from
the defining restricted-and-scaled measure, rather than installing a global
finite-measure instance for the normalized source measure.
-/

namespace MMNNTrain

open MeasureTheory

noncomputable section

/-- Every real constant is integrable for the normalized source measure.
The proof expands the measure into its finite interval restriction and then
uses the standard constant-on-a-finite-set theorem. -/
theorem integrable_const_normalizedIntervalMeasure (C : ℝ) :
    Integrable (fun _ : ℝ => C) normalizedIntervalMeasure := by
  rw [normalizedIntervalMeasure]
  exact (integrableOn_const (μ := volume) (s := Set.Icc (-1 : ℝ) 1)
    (by norm_num [Real.volume_Icc])).smul_measure (by norm_num)

/-- A jointly continuous real function is uniformly norm-bounded on the
compact square `[-1,1] × [-1,1]`. -/
theorem exists_norm_bound_on_unitSquare (F : ℝ → ℝ → ℝ)
    (hF : Continuous (fun p : ℝ × ℝ => F p.1 p.2)) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ t ∈ Set.Icc (-1 : ℝ) 1, ∀ x ∈ Set.Icc (-1 : ℝ) 1, ‖F t x‖ ≤ C := by
  let square : Set (ℝ × ℝ) :=
    Set.Icc (-1 : ℝ) 1 ×ˢ Set.Icc (-1 : ℝ) 1
  have hcompact : IsCompact square := isCompact_Icc.prod isCompact_Icc
  obtain ⟨C, hC⟩ :=
    isBounded_iff_forall_norm_le.mp (hcompact.image hF).isBounded
  refine ⟨C, ?_, ?_⟩
  · have hzero : (0, 0) ∈ square := by
      exact ⟨by norm_num, by norm_num⟩
    exact (norm_nonneg (F 0 0)).trans (hC _ ⟨(0, 0), hzero, rfl⟩)
  · intro t ht x hx
    exact hC _ ⟨(t, x), ⟨ht, hx⟩, rfl⟩

/-- Compact-rectangle continuity supplies the integrable constant domination
needed by the normalized parametric-integral theorem. -/
theorem exists_integrable_const_norm_bound_on_unitSquare (F : ℝ → ℝ → ℝ)
    (hF : Continuous (fun p : ℝ × ℝ => F p.1 p.2)) :
    ∃ C : ℝ, 0 ≤ C ∧ Integrable (fun _ : ℝ => C) normalizedIntervalMeasure ∧
      ∀ t ∈ Set.Icc (-1 : ℝ) 1, ∀ x ∈ Set.Icc (-1 : ℝ) 1, ‖F t x‖ ≤ C := by
  obtain ⟨C, hC_nonneg, hC_bound⟩ := exists_norm_bound_on_unitSquare F hF
  exact ⟨C, hC_nonneg, integrable_const_normalizedIntervalMeasure C, hC_bound⟩

end

end MMNNTrain
