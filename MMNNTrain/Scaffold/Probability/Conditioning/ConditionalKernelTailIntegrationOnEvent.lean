import MMNNTrain.Scaffold.Probability.Conditioning.ConditionalKernelTailIntegration

/-!
Conditional-kernel tail integration on a measurable environment event.
This keeps a fiberwise estimate local to a good environment set and charges
the complement, rather than requiring an unrealistically uniform bound.
-/

namespace MMNNTrain

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

noncomputable section

/-- A fiberwise target-event bound valid only on a measurable environment event gives a global
bound after charging the environment complement. -/
theorem HasCondDistrib.measure_preimage_le_measure_map_compl_add_of_forall_on
    {Ω 𝓧 𝓨 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝓧] [MeasurableSpace 𝓨]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → 𝓧} {Y : Ω → 𝓨}
    {κ : Kernel 𝓧 𝓨} [IsSFiniteKernel κ] (h : HasCondDistrib Y X κ P)
    {A : Set 𝓧} {B : Set 𝓨} (hA : MeasurableSet A) (hB : MeasurableSet B) {c : ℝ≥0∞}
    (hκ : ∀ x ∈ A, κ x B ≤ c) :
    P (Y ⁻¹' B) ≤ P.map X Aᶜ + c := by
  let _ : IsProbabilityMeasure (P.map X) :=
    Measure.isProbabilityMeasure_map h.aemeasurable_fst
  have hinter : P {ω | X ω ∈ A ∧ Y ω ∈ B} ≤ c := by
    calc
      P {ω | X ω ∈ A ∧ Y ω ∈ B} ≤ c * P.map X A :=
        HasCondDistrib.measure_inter_preimage_le_mul h hA hB hκ
      _ ≤ c * 1 := by
        gcongr
        exact prob_le_one
      _ = c := mul_one _
  calc
    P (Y ⁻¹' B) ≤ P ({ω | X ω ∈ Aᶜ} ∪ {ω | X ω ∈ A ∧ Y ω ∈ B}) := by
      apply measure_mono
      intro ω hω
      by_cases hAω : X ω ∈ A
      · exact Or.inr ⟨hAω, hω⟩
      · exact Or.inl hAω
    _ ≤ P {ω | X ω ∈ Aᶜ} + P {ω | X ω ∈ A ∧ Y ω ∈ B} := measure_union_le _ _
    _ = P (X ⁻¹' Aᶜ) + P {ω | X ω ∈ A ∧ Y ω ∈ B} := by
      rfl
    _ = P.map X Aᶜ + P {ω | X ω ∈ A ∧ Y ω ∈ B} := by
      rw [Measure.map_apply_of_aemeasurable h.aemeasurable_fst hA.compl]
    _ ≤ P.map X Aᶜ + c := add_le_add (le_refl _) hinter

/-- An almost-everywhere fiberwise target-event bound on a measurable environment event
transports globally after charging the environment complement.  Conditional independence is
inherently almost-everywhere in the environment, so this is the form needed to integrate a
kernel-level product estimate without strengthening it to a false pointwise assertion. -/
theorem HasCondDistrib.measure_preimage_le_measure_map_compl_add_of_ae_on
    {Ω 𝓧 𝓨 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝓧] [MeasurableSpace 𝓨]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → 𝓧} {Y : Ω → 𝓨}
    {κ : Kernel 𝓧 𝓨} [IsSFiniteKernel κ] (h : HasCondDistrib Y X κ P)
    {A : Set 𝓧} {B : Set 𝓨} (hA : MeasurableSet A) (hB : MeasurableSet B) {c : ℝ≥0∞}
    (hκ : ∀ᵐ x ∂P.map X, x ∈ A → κ x B ≤ c) :
    P (Y ⁻¹' B) ≤ P.map X Aᶜ + c := by
  let _ : IsProbabilityMeasure (P.map X) :=
    Measure.isProbabilityMeasure_map h.aemeasurable_fst
  have hinter : P {ω | X ω ∈ A ∧ Y ω ∈ B} ≤ c := by
    calc
      P {ω | X ω ∈ A ∧ Y ω ∈ B} =
          ∫⁻ x in A, κ x B ∂P.map X :=
        HasCondDistrib.measure_inter_preimage_eq_setLIntegral h hA hB
      _ ≤ ∫⁻ _ in A, c ∂P.map X := setLIntegral_mono_ae' hA hκ
      _ = c * P.map X A := setLIntegral_const A c
      _ ≤ c * 1 := by
        gcongr
        exact prob_le_one
      _ = c := mul_one _
  calc
    P (Y ⁻¹' B) ≤ P ({ω | X ω ∈ Aᶜ} ∪ {ω | X ω ∈ A ∧ Y ω ∈ B}) := by
      apply measure_mono
      intro ω hω
      by_cases hAω : X ω ∈ A
      · exact Or.inr ⟨hAω, hω⟩
      · exact Or.inl hAω
    _ ≤ P {ω | X ω ∈ Aᶜ} + P {ω | X ω ∈ A ∧ Y ω ∈ B} := measure_union_le _ _
    _ = P (X ⁻¹' Aᶜ) + P {ω | X ω ∈ A ∧ Y ω ∈ B} := by
      rfl
    _ = P.map X Aᶜ + P {ω | X ω ∈ A ∧ Y ω ∈ B} := by
      rw [Measure.map_apply_of_aemeasurable h.aemeasurable_fst hA.compl]
    _ ≤ P.map X Aᶜ + c := add_le_add (le_refl _) hinter

/-- An almost-everywhere conditional bound for an event whose target fiber depends on the
environment transports globally after charging the environment complement.  Unlike the
fixed-target version, this applies directly to literal covariance or determinant events. -/
theorem HasCondDistrib.measure_preimage_pair_le_measure_map_compl_add_of_ae_on
    {Ω 𝓧 𝓨 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝓧] [MeasurableSpace 𝓨]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → 𝓧} {Y : Ω → 𝓨}
    {κ : Kernel 𝓧 𝓨} [IsSFiniteKernel κ] (h : HasCondDistrib Y X κ P)
    {A : Set 𝓧} {E : Set (𝓧 × 𝓨)} (hA : MeasurableSet A) (hE : MeasurableSet E)
    {c : ℝ≥0∞} (hκ : ∀ᵐ x ∂P.map X, x ∈ A → κ x (Prod.mk x ⁻¹' E) ≤ c) :
    P {ω | (X ω, Y ω) ∈ E} ≤ P.map X Aᶜ + c := by
  let _ : IsProbabilityMeasure (P.map X) :=
    Measure.isProbabilityMeasure_map h.aemeasurable_fst
  let E_A : Set (𝓧 × 𝓨) := {p | p.1 ∈ A ∧ p ∈ E}
  have hEA : MeasurableSet E_A := by
    exact (measurable_fst hA).inter hE
  have hfiber (x : 𝓧) :
      κ x (Prod.mk x ⁻¹' E_A) =
        A.indicator (fun z ↦ κ z (Prod.mk z ⁻¹' E)) x := by
    by_cases hx : x ∈ A
    · rw [Set.indicator_of_mem hx]
      refine congrArg (κ x) ?_
      ext y
      change (x, y) ∈ {p : 𝓧 × 𝓨 | p.1 ∈ A ∧ p ∈ E} ↔ (x, y) ∈ E
      simp [hx]
    · rw [Set.indicator_of_notMem hx]
      have hempty : Prod.mk x ⁻¹' E_A = ∅ := by
        ext y
        change (x, y) ∈ E_A ↔ False
        dsimp only [E_A]
        simp [hx]
      simp [hempty]
  have hinter : P {ω | X ω ∈ A ∧ (X ω, Y ω) ∈ E} ≤ c := by
    calc
      P {ω | X ω ∈ A ∧ (X ω, Y ω) ∈ E} =
          P {ω | (X ω, Y ω) ∈ E_A} := by rfl
      _ = ∫⁻ x, κ x (Prod.mk x ⁻¹' E_A) ∂P.map X :=
        HasCondDistrib.measure_preimage_pair_eq_lintegral h hEA
      _ = ∫⁻ x, A.indicator (fun z ↦ κ z (Prod.mk z ⁻¹' E)) x ∂P.map X := by
        simp_rw [hfiber]
      _ = ∫⁻ x in A, κ x (Prod.mk x ⁻¹' E) ∂P.map X :=
        lintegral_indicator hA _
      _ ≤ ∫⁻ _ in A, c ∂P.map X := setLIntegral_mono_ae' hA hκ
      _ = c * P.map X A := setLIntegral_const A c
      _ ≤ c * 1 := by
        gcongr
        exact prob_le_one
      _ = c := mul_one _
  calc
    P {ω | (X ω, Y ω) ∈ E} ≤
        P ({ω | X ω ∈ Aᶜ} ∪ {ω | X ω ∈ A ∧ (X ω, Y ω) ∈ E}) := by
      apply measure_mono
      intro ω hω
      by_cases hAω : X ω ∈ A
      · exact Or.inr ⟨hAω, hω⟩
      · exact Or.inl hAω
    _ ≤ P {ω | X ω ∈ Aᶜ} + P {ω | X ω ∈ A ∧ (X ω, Y ω) ∈ E} :=
      measure_union_le _ _
    _ = P (X ⁻¹' Aᶜ) + P {ω | X ω ∈ A ∧ (X ω, Y ω) ∈ E} := by rfl
    _ = P.map X Aᶜ + P {ω | X ω ∈ A ∧ (X ω, Y ω) ∈ E} := by
      rw [Measure.map_apply_of_aemeasurable h.aemeasurable_fst hA.compl]
    _ ≤ P.map X Aᶜ + c := add_le_add (le_refl _) hinter

/-- Two environment-dependent fiber events multiply when their conditional
kernel probabilities factor on the good environment set.  This is the
two-block transport needed for disjoint anchor amplification: the two fiber
sets may both vary with the exposed environment, while only the shared
environment complement is charged globally. -/
theorem HasCondDistrib.measure_inter_preimage_pair_le_measure_map_compl_add_mul_of_ae_on
    {Ω 𝓧 𝓨 𝓩 𝓦 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝓧]
    [MeasurableSpace 𝓨] [MeasurableSpace 𝓩] [MeasurableSpace 𝓦]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → 𝓧} {Y : Ω → 𝓨}
    {κ : Kernel 𝓧 𝓨} [IsSFiniteKernel κ] (h : HasCondDistrib Y X κ P)
    {F : 𝓨 → 𝓩} {G : 𝓨 → 𝓦} (hF : Measurable F) (hG : Measurable G)
    {A : Set 𝓧} {C : Set (𝓧 × 𝓩)} {D : Set (𝓧 × 𝓦)}
    (hA : MeasurableSet A) (hC : MeasurableSet C) (hD : MeasurableSet D)
    {q : ℝ≥0∞}
    (hfactor : ∀ᵐ x ∂P.map X, x ∈ A →
      κ x (F ⁻¹' (Prod.mk x ⁻¹' C) ∩ G ⁻¹' (Prod.mk x ⁻¹' D)) =
        κ x (F ⁻¹' (Prod.mk x ⁻¹' C)) * κ x (G ⁻¹' (Prod.mk x ⁻¹' D)))
    (hsmallF : ∀ᵐ x ∂P.map X, x ∈ A → κ x (F ⁻¹' (Prod.mk x ⁻¹' C)) ≤ q)
    (hsmallG : ∀ᵐ x ∂P.map X, x ∈ A → κ x (G ⁻¹' (Prod.mk x ⁻¹' D)) ≤ q) :
    P {ω | (X ω, F (Y ω)) ∈ C ∧ (X ω, G (Y ω)) ∈ D} ≤
      P.map X Aᶜ + q * q := by
  let E : Set (𝓧 × 𝓨) :=
    {p | (p.1, F p.2) ∈ C ∧ (p.1, G p.2) ∈ D}
  have hE : MeasurableSet E := by
    change MeasurableSet
      ((fun p : 𝓧 × 𝓨 ↦ (p.1, F p.2)) ⁻¹' C ∩
        (fun p : 𝓧 × 𝓨 ↦ (p.1, G p.2)) ⁻¹' D)
    exact (hC.preimage (measurable_fst.prodMk (hF.comp measurable_snd))).inter
      (hD.preimage (measurable_fst.prodMk (hG.comp measurable_snd)))
  have hfiber (x : 𝓧) :
      Prod.mk x ⁻¹' E =
        F ⁻¹' (Prod.mk x ⁻¹' C) ∩ G ⁻¹' (Prod.mk x ⁻¹' D) := by
    ext y
    rfl
  have hkernel : ∀ᵐ x ∂P.map X, x ∈ A → κ x (Prod.mk x ⁻¹' E) ≤ q * q := by
    filter_upwards [hfactor, hsmallF, hsmallG] with x hfactor hsmallF hsmallG hx
    rw [hfiber, hfactor hx]
    exact mul_le_mul (hsmallF hx) (hsmallG hx) bot_le bot_le
  have htail := HasCondDistrib.measure_preimage_pair_le_measure_map_compl_add_of_ae_on
    h hA hE hkernel
  simpa only [E, Set.mem_ofPred_eq] using htail

/-- A conditional bound on `A` can be combined with any raw good event whose
points outside a displayed bad set land in `A`.  This localized form avoids
charging the complement of `A` when that complement is already covered by the
outer good-event split. -/
theorem HasCondDistrib.measure_preimage_inter_le_measure_add_of_cover_on
    {Ω 𝓧 𝓨 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝓧] [MeasurableSpace 𝓨]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → 𝓧} {Y : Ω → 𝓨}
    {κ : Kernel 𝓧 𝓨} [IsSFiniteKernel κ] (h : HasCondDistrib Y X κ P)
    {A : Set 𝓧} {B : Set 𝓨} (hA : MeasurableSet A) (hB : MeasurableSet B) {c : ℝ≥0∞}
    (hκ : ∀ x ∈ A, κ x B ≤ c) {good bad : Set Ω}
    (hcover : ∀ ω ∈ good, ω ∈ bad ∨ X ω ∈ A) :
    P (Y ⁻¹' B ∩ good) ≤ P bad + c := by
  let _ : IsProbabilityMeasure (P.map X) :=
    Measure.isProbabilityMeasure_map h.aemeasurable_fst
  have hinter : P {ω | X ω ∈ A ∧ Y ω ∈ B} ≤ c := by
    calc
      P {ω | X ω ∈ A ∧ Y ω ∈ B} ≤ c * P.map X A :=
        HasCondDistrib.measure_inter_preimage_le_mul h hA hB hκ
      _ ≤ c * 1 := by
        gcongr
        exact prob_le_one
      _ = c := mul_one _
  calc
    P (Y ⁻¹' B ∩ good) ≤ P (bad ∪ {ω | X ω ∈ A ∧ Y ω ∈ B}) := by
      apply measure_mono
      intro ω hω
      obtain hbad | hAω := hcover ω hω.2
      · exact Or.inl hbad
      · exact Or.inr ⟨hAω, hω.1⟩
    _ ≤ P bad + P {ω | X ω ∈ A ∧ Y ω ∈ B} := measure_union_le _ _
    _ ≤ P bad + c := add_le_add (le_refl _) hinter

end

end MMNNTrain
