import MMNNTrain.ConditionalKernelTailIntegrationOnEvent

/-!
Finite amplification for environment-dependent fiber events.

The fixed-event kernel amplification API cannot directly be used for an event
whose fiber changes with the exposed environment.  This module supplies the
finite-family analogue of the existing two-pair transport: a pointwise (or
a.e.) product identity for the varying fibers turns uniform one-block bounds
into a `q ^ m` bound after the common environment is integrated out.
-/

namespace MMNNTrain

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

noncomputable section

/-- Environment-dependent fiber events amplify over a finite family once
their conditional probabilities have the displayed product factorization.
The factorization is an explicit premise because it must come from a genuine
conditional product law; this theorem does not silently treat shared
environment data as independent. -/
theorem HasCondDistrib.measure_iInter_preimage_pair_le_measure_map_compl_add_pow_of_ae_factor
    {Ω α Ξ ι : Type*} [MeasurableSpace Ω] [MeasurableSpace α] [MeasurableSpace Ξ]
    [Fintype ι] {β : ι → Type*} [∀ i, MeasurableSpace (β i)]
    {P : Measure Ω} [IsProbabilityMeasure P] {U : Ω → α} {Y : Ω → Ξ}
    {κ : Kernel α Ξ} [IsSFiniteKernel κ] (hcond : HasCondDistrib Y U κ P)
    {F : ∀ i, Ξ → β i} (hF : ∀ i, Measurable (F i))
    {A : Set α} (hA : MeasurableSet A)
    (C : ∀ i, Set (α × β i)) (hC : ∀ i, MeasurableSet (C i))
    {q : ℝ≥0∞}
    (hfactor : ∀ᵐ a ∂P.map U, a ∈ A →
      κ a (⋂ i, F i ⁻¹' (Prod.mk a ⁻¹' C i)) =
        ∏ i, κ a (F i ⁻¹' (Prod.mk a ⁻¹' C i)))
    (hsmall : ∀ i, ∀ᵐ a ∂P.map U, a ∈ A →
      κ a (F i ⁻¹' (Prod.mk a ⁻¹' C i)) ≤ q) :
    P {ω | ∀ i, (U ω, F i (Y ω)) ∈ C i} ≤ P.map U Aᶜ + q ^ Fintype.card ι := by
  let E : Set (α × Ξ) := ⋂ i, (fun p : α × Ξ ↦ (p.1, F i p.2)) ⁻¹' C i
  have hE : MeasurableSet E := by
    dsimp only [E]
    apply MeasurableSet.iInter
    intro i
    exact (hC i).preimage (measurable_fst.prodMk ((hF i).comp measurable_snd))
  have hfiber (a : α) :
      Prod.mk a ⁻¹' E = ⋂ i, F i ⁻¹' (Prod.mk a ⁻¹' C i) := by
    ext y
    simp only [E, Set.mem_preimage, Set.mem_iInter]
  have hsmallAll : ∀ᵐ a ∂P.map U,
      ∀ i, a ∈ A → κ a (F i ⁻¹' (Prod.mk a ⁻¹' C i)) ≤ q := by
    exact ae_all_iff.2 hsmall
  have hkernel : ∀ᵐ a ∂P.map U, a ∈ A → κ a (Prod.mk a ⁻¹' E) ≤ q ^ Fintype.card ι := by
    filter_upwards [hfactor, hsmallAll] with a hfactor hsmallAll ha
    rw [hfiber, hfactor ha]
    calc
      ∏ i, κ a (F i ⁻¹' (Prod.mk a ⁻¹' C i)) ≤ ∏ _ : ι, q := by
        refine Finset.prod_le_prod (fun _ _ ↦ bot_le) ?_
        intro i _
        exact hsmallAll i ha
      _ = q ^ Fintype.card ι := by simp
  have htail := HasCondDistrib.measure_preimage_pair_le_measure_map_compl_add_of_ae_on
    hcond hA hE hkernel
  simpa only [E, Set.mem_iInter, Set.mem_preimage, Set.mem_setOf_eq] using htail

/-- The varying-charge version of finite conditional amplification.  Keeping
the product `∏ i, q i`, rather than replacing every factor by a worst-case
charge, is useful when disjoint anchor blocks use different witnesses or
different compact fibre margins. -/
theorem HasCondDistrib.measure_iInter_preimage_pair_le_measure_map_compl_add_prod_of_ae_factor
    {Ω α Ξ ι : Type*} [MeasurableSpace Ω] [MeasurableSpace α] [MeasurableSpace Ξ]
    [Fintype ι] {β : ι → Type*} [∀ i, MeasurableSpace (β i)]
    {P : Measure Ω} [IsProbabilityMeasure P] {U : Ω → α} {Y : Ω → Ξ}
    {κ : Kernel α Ξ} [IsSFiniteKernel κ] (hcond : HasCondDistrib Y U κ P)
    {F : ∀ i, Ξ → β i} (hF : ∀ i, Measurable (F i))
    {A : Set α} (hA : MeasurableSet A)
    (C : ∀ i, Set (α × β i)) (hC : ∀ i, MeasurableSet (C i))
    {q : ι → ℝ≥0∞}
    (hfactor : ∀ᵐ a ∂P.map U, a ∈ A →
      κ a (⋂ i, F i ⁻¹' (Prod.mk a ⁻¹' C i)) =
        ∏ i, κ a (F i ⁻¹' (Prod.mk a ⁻¹' C i)))
    (hsmall : ∀ i, ∀ᵐ a ∂P.map U, a ∈ A →
      κ a (F i ⁻¹' (Prod.mk a ⁻¹' C i)) ≤ q i) :
    P {ω | ∀ i, (U ω, F i (Y ω)) ∈ C i} ≤ P.map U Aᶜ + ∏ i, q i := by
  let E : Set (α × Ξ) := ⋂ i, (fun p : α × Ξ ↦ (p.1, F i p.2)) ⁻¹' C i
  have hE : MeasurableSet E := by
    dsimp only [E]
    apply MeasurableSet.iInter
    intro i
    exact (hC i).preimage (measurable_fst.prodMk ((hF i).comp measurable_snd))
  have hfiber (a : α) :
      Prod.mk a ⁻¹' E = ⋂ i, F i ⁻¹' (Prod.mk a ⁻¹' C i) := by
    ext y
    simp only [E, Set.mem_preimage, Set.mem_iInter]
  have hsmallAll : ∀ᵐ a ∂P.map U,
      ∀ i, a ∈ A → κ a (F i ⁻¹' (Prod.mk a ⁻¹' C i)) ≤ q i := by
    exact ae_all_iff.2 hsmall
  have hkernel : ∀ᵐ a ∂P.map U, a ∈ A → κ a (Prod.mk a ⁻¹' E) ≤ ∏ i, q i := by
    filter_upwards [hfactor, hsmallAll] with a hfactor hsmallAll ha
    rw [hfiber, hfactor ha]
    refine Finset.prod_le_prod (fun _ _ ↦ bot_le) ?_
    intro i _
    exact hsmallAll i ha
  have htail := HasCondDistrib.measure_preimage_pair_le_measure_map_compl_add_of_ae_on
    hcond hA hE hkernel
  simpa only [E, Set.mem_iInter, Set.mem_preimage, Set.mem_setOf_eq] using htail

end

end MMNNTrain
