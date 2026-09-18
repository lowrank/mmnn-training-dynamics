import MMNNTrain.InitializationFrozenHiddenTaylorConditionalCovarianceFiniteNetTransport
import MMNNTrain.InitializationFrozenHiddenTaylorConditionalResidualSectionGaussian
import MMNNTrain.FiniteDimensionalUnitNet

/-!
The literal frozen residual section ranges over a fixed finite-dimensional
linear span once the non-amplitude environment and section are frozen.  This
removes the otherwise artificial subspace-approximation premise from the
conditional covariance-net lower form.
-/

namespace MMNNTrain

open MeasureTheory ProbabilityTheory Set

noncomputable section

/-- The frozen residual section belongs to the span of its zero-amplitude
offset and its finitely many standardized-amplitude columns. -/
def frozenHiddenTaylorConditionalResidualSectionSubspace
    (n r M : ℕ) (e : NonAmplitudeEnvironment n r) (target v : ℝ → ℝ)
    (htarget : Continuous target) (hv : Continuous v) :
  Submodule ℝ (Lp ℝ 2 normalizedIntervalMeasure) :=
  Submodule.span ℝ
    ({frozenHiddenTaylorConditionalResidualSectionL2 n r M e 0 target v htarget hv} ∪
      Set.range (frozenHiddenTaylorConditionalSineSectionL2 n r M e v hv))

/-- The frozen residual span is finite-dimensional because its displayed
generating family has one offset and finitely many amplitude columns. -/
theorem finiteDimensional_frozenHiddenTaylorConditionalResidualSectionSubspace
    (n r M : ℕ) (e : NonAmplitudeEnvironment n r) (target v : ℝ → ℝ)
    (htarget : Continuous target) (hv : Continuous v) :
    FiniteDimensional ℝ
      (frozenHiddenTaylorConditionalResidualSectionSubspace n r M e target v htarget hv) := by
  unfold frozenHiddenTaylorConditionalResidualSectionSubspace
  exact FiniteDimensional.span_of_finite ℝ
    ((Set.finite_singleton _).union (Set.finite_range _))

/-- Every positive radius admits a finite unit net of the frozen residual
span.  This is only compactness; it supplies no covariance overlap margin. -/
theorem exists_finite_unit_net_frozenHiddenTaylorConditionalResidualSectionSubspace
    (n r M : ℕ) (e : NonAmplitudeEnvironment n r) (target v : ℝ → ℝ)
    (htarget : Continuous target) (hv : Continuous v) (delta : ℝ) (hdelta : 0 < delta) :
    ∃ (ι : Type) (_ : Fintype ι)
      (net : ι → frozenHiddenTaylorConditionalResidualSectionSubspace n r M e target v htarget hv),
      (∀ i, ‖net i‖ = 1) ∧
        ∀ g : frozenHiddenTaylorConditionalResidualSectionSubspace n r M e target v htarget hv,
          ‖g‖ = 1 → ∃ i, ‖g - net i‖ ≤ delta := by
  let _ : FiniteDimensional ℝ
      (frozenHiddenTaylorConditionalResidualSectionSubspace n r M e target v htarget hv) :=
    finiteDimensional_frozenHiddenTaylorConditionalResidualSectionSubspace
      n r M e target v htarget hv
  exact exists_finite_unit_net_of_finite_dimensional delta hdelta

/-- Every literal residual section lies in its frozen finite-generator span. -/
theorem frozenHiddenTaylorConditionalResidualSectionL2_mem_subspace
    {n r M : ℕ} (hn : n ≠ 0) (e : NonAmplitudeEnvironment n r)
    (xi : InitialAmplitudeEuclideanSpace n) (target v : ℝ → ℝ)
    (htarget : Continuous target) (hv : Continuous v) :
    frozenHiddenTaylorConditionalResidualSectionL2 n r M e xi target v htarget hv ∈
      frozenHiddenTaylorConditionalResidualSectionSubspace n r M e target v htarget hv := by
  rw [frozenHiddenTaylorConditionalResidualSectionL2_eq_offset_add_amplitudeLinearMap
    hn e xi target v htarget hv]
  apply (frozenHiddenTaylorConditionalResidualSectionSubspace n r M e target v htarget hv).add_mem
  · apply Submodule.subset_span
    simp
  · rw [frozenHiddenTaylorConditionalResidualSectionAmplitudeLinearMap_apply]
    apply
      (frozenHiddenTaylorConditionalResidualSectionSubspace n r M e target v htarget hv).smul_mem
    apply
      (frozenHiddenTaylorConditionalResidualSectionSubspace n r M e target v htarget hv).sum_mem
    intro k _
    apply
      (frozenHiddenTaylorConditionalResidualSectionSubspace n r M e target v htarget hv).smul_mem
    apply Submodule.subset_span
    exact Or.inr ⟨k, rfl⟩

/-- The normalized literal residual is still in the same frozen span. -/
theorem normalized_frozenHiddenTaylorConditionalResidualSectionL2_mem_subspace
    {n r M : ℕ} (hn : n ≠ 0) (e : NonAmplitudeEnvironment n r)
    (xi : InitialAmplitudeEuclideanSpace n) (target v : ℝ → ℝ)
    (htarget : Continuous target) (hv : Continuous v) :
    (‖frozenHiddenTaylorConditionalResidualSectionL2 n r M e xi target v htarget hv‖⁻¹ : ℝ) •
        frozenHiddenTaylorConditionalResidualSectionL2 n r M e xi target v htarget hv ∈
      frozenHiddenTaylorConditionalResidualSectionSubspace n r M e target v htarget hv := by
  apply (frozenHiddenTaylorConditionalResidualSectionSubspace n r M e target v htarget hv).smul_mem
  exact frozenHiddenTaylorConditionalResidualSectionL2_mem_subspace
    hn e xi target v htarget hv

/-- A net of the frozen residual span gives a covariance lower form for the
literal amplitude-dependent residual, with no separate approximation class. -/
theorem conditionalCosineCovariance_quadratic_lower_residualSection_of_not_mem_netAmplitudeBadEvent
    {ι : Type*} [Fintype ι] {n r M : ℕ} (hn : n ≠ 0)
    (e : NonAmplitudeEnvironment n r) (target v : ℝ → ℝ)
    (htarget : Continuous target) (hv : Continuous v)
    (net : ι → frozenHiddenTaylorConditionalResidualSectionSubspace n r M e target v htarget hv)
    (B kappa delta : ℝ) (hB : 0 ≤ B) (xi : InitialAmplitudeEuclideanSpace n)
    (hunit : ∀ i, ‖net i‖ = 1)
    (hcover : ∀ g : frozenHiddenTaylorConditionalResidualSectionSubspace n r M e target v
      htarget hv, ‖g‖ = 1 → ∃ i, ‖g - net i‖ ≤ delta)
    (hgood : xi ∉ frozenHiddenTaylorConditionalCosineCovarianceNetAmplitudeBadEvent
      n r M e (fun i ↦ (net i : Lp ℝ 2 normalizedIntervalMeasure)) ((n : ℝ) * kappa) B) :
    (kappa - 2 * B ^ 2 * delta) *
        ‖frozenHiddenTaylorConditionalResidualSectionL2 n r M e xi target v htarget hv‖ ^ 2 ≤
      inner ℝ (frozenHiddenTaylorConditionalStandardizedCosineCovariance n r M e xi
        (frozenHiddenTaylorConditionalResidualSectionL2 n r M e xi target v htarget hv))
        (frozenHiddenTaylorConditionalResidualSectionL2 n r M e xi target v htarget hv) := by
  let U := frozenHiddenTaylorConditionalResidualSectionSubspace n r M e target v htarget hv
  have happrox : ∀ f : Lp ℝ 2 normalizedIntervalMeasure, f ∈ (U : Set _) → ‖f‖ = 1 →
      ∃ g : U, ‖g‖ = 1 ∧ ‖f - (g : Lp ℝ 2 normalizedIntervalMeasure)‖ ≤ 0 := by
    intro f hf hnorm
    refine ⟨⟨f, hf⟩, hnorm, ?_⟩
    simp
  simpa only [mul_zero, sub_zero, U] using
    (conditionalCosineCovariance_quadratic_lower_at_of_normalized_mem_set
      U (U : Set (Lp ℝ 2 normalizedIntervalMeasure)) n r M hn e net B kappa delta 0 hB xi
      hunit hcover happrox hgood
      (frozenHiddenTaylorConditionalResidualSectionL2 n r M e xi target v htarget hv)
      (normalized_frozenHiddenTaylorConditionalResidualSectionL2_mem_subspace
        hn e xi target v htarget hv))

end

end MMNNTrain
