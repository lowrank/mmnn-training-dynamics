import Mathlib.Probability.Independence.Basic
import Mathlib.Probability.Independence.Kernel.IndepFun
import MMNNTrain.Scaffold.Probability.Conditioning.ConditionalKernelTailIntegrationOnEvent

/-!
Finite independent-event amplification.

This is the product estimate needed once disjoint anchor blocks have supplied
independent copies of a measurable failure event.  It deliberately does not
assert that any particular MMNN anchor events are independent: shared
non-amplitude data must be conditioned on before this result is used.
-/

namespace MMNNTrain

open MeasureTheory ProbabilityTheory
open scoped ENNReal

noncomputable section

/-- For a finite independent family, simultaneous membership in events whose
individual probabilities are at most `q` has probability at most `q` to the
number of trials. -/
theorem measure_iInter_preimage_le_pow_card_of_iIndepFun
    {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    {β : ι → Type*} [∀ i, MeasurableSpace (β i)] {μ : Measure Ω}
    {X : ∀ i, Ω → β i} (hX : iIndepFun X μ) (B : ∀ i, Set (β i))
    (hB : ∀ i, MeasurableSet (B i)) {q : ℝ≥0∞}
    (hq : ∀ i, μ (X i ⁻¹' B i) ≤ q) :
    μ (⋂ i, X i ⁻¹' B i) ≤ q ^ Fintype.card ι := by
  have hproduct :
      μ (⋂ i ∈ (Finset.univ : Finset ι), X i ⁻¹' B i) =
        ∏ i : ι, μ (X i ⁻¹' B i) := by
    simpa using hX.measure_inter_preimage_eq_mul (Finset.univ : Finset ι)
      (sets := B) fun i _ ↦ hB i
  calc
    μ (⋂ i, X i ⁻¹' B i) = ∏ i : ι, μ (X i ⁻¹' B i) := by simpa using hproduct
    _ ≤ ∏ _ : ι, q := by
      refine Finset.prod_le_prod (fun _ _ ↦ bot_le) ?_
      intro i _
      exact hq i
    _ = q ^ Fintype.card ι := by simp

/-- The same amplification estimate in the usual `Fin m` indexing form. -/
theorem measure_iInter_preimage_le_pow_of_iIndepFun
    {Ω β : Type*} [MeasurableSpace Ω] [MeasurableSpace β] {m : ℕ}
    {μ : Measure Ω} {X : Fin m → Ω → β} (hX : iIndepFun X μ)
    (B : Fin m → Set β) (hB : ∀ i, MeasurableSet (B i)) {q : ℝ≥0∞}
    (hq : ∀ i, μ (X i ⁻¹' B i) ≤ q) :
    μ (⋂ i, X i ⁻¹' B i) ≤ q ^ m := by
  simpa using measure_iInter_preimage_le_pow_card_of_iIndepFun hX B hB hq

/-- An ordinary independent family remains kernel-independent under any
constant kernel with that family law.  This is the bridge from an explicit
product initialization law to conditional independence after the common
environment has been exposed. -/
theorem kernel_iIndepFun_const_of_iIndepFun
    {α Ω ι : Type*} [MeasurableSpace α] [MeasurableSpace Ω]
    {β : ι → Type*} [∀ i, MeasurableSpace (β i)]
    {ν : Measure α} {μ : Measure Ω} {X : ∀ i, Ω → β i}
    (hX : iIndepFun X μ) :
    Kernel.iIndepFun X (Kernel.const α μ) ν := by
  rw [Kernel.iIndepFun_iff_measure_inter_preimage_eq_mul]
  intro S B hB
  filter_upwards with a
  simpa only [Kernel.const_apply] using hX.measure_inter_preimage_eq_mul S hB

/-- The same amplification estimate after a common environment has been
conditioned on.  The conclusion is almost-everywhere in the environment
because kernel conditional independence is an a.e. statement.  This is the
safe form for disjoint anchor blocks: it does not assert unconditional
independence in the presence of shared non-amplitude data. -/
theorem ae_measure_kernel_iInter_preimage_le_pow_of_iIndepFun
    {α Ω ι : Type*} [MeasurableSpace α] [MeasurableSpace Ω] [Fintype ι]
    {β : ι → Type*} [∀ i, MeasurableSpace (β i)]
    {κ : Kernel α Ω} {μ : Measure α}
    {X : ∀ i, Ω → β i} (hX : Kernel.iIndepFun X κ μ)
    (B : ∀ i, Set (β i)) (hB : ∀ i, MeasurableSet (B i)) {q : ℝ≥0∞}
    (hq : ∀ i, ∀ᵐ a ∂μ, κ a (X i ⁻¹' B i) ≤ q) :
    ∀ᵐ a ∂μ, κ a (⋂ i, X i ⁻¹' B i) ≤ q ^ Fintype.card ι := by
  have hproduct : ∀ᵐ a ∂μ,
      κ a (⋂ i, X i ⁻¹' B i) = ∏ i, κ a (X i ⁻¹' B i) := by
    exact hX.meas_iInter (fun i ↦ ⟨B i, hB i, rfl⟩)
  filter_upwards [hproduct, ae_all_iff.2 hq] with a hproduct hqall
  calc
    κ a (⋂ i, X i ⁻¹' B i) = ∏ i, κ a (X i ⁻¹' B i) := hproduct
    _ ≤ ∏ _ : ι, q := by
      refine Finset.prod_le_prod (fun _ _ ↦ bot_le) ?_
      intro i _
      exact hqall i
    _ = q ^ Fintype.card ι := by simp

/-- A conditional law and conditionally independent fiber blocks turn a uniform
block-failure bound on an environment event into an unconditional amplified
bound.  Both independence and the individual bounds are allowed to hold only
almost everywhere in the exposed environment, as required by kernel
conditional probability. -/
theorem HasCondDistrib.measure_iInter_preimage_comp_le_measure_map_compl_add_pow_of_kernel_iIndepFun
    {Ω α Ξ ι : Type*} [MeasurableSpace Ω] [MeasurableSpace α] [MeasurableSpace Ξ]
    [Fintype ι] {β : ι → Type*} [∀ i, MeasurableSpace (β i)]
    {P : Measure Ω} [IsProbabilityMeasure P] {U : Ω → α} {Y : Ω → Ξ}
    {κ : Kernel α Ξ} [IsSFiniteKernel κ] (hcond : HasCondDistrib Y U κ P)
    {F : ∀ i, Ξ → β i} (hF : ∀ i, Measurable (F i))
    (hindep : Kernel.iIndepFun F κ (P.map U))
    (A : Set α) (hA : MeasurableSet A) (B : ∀ i, Set (β i))
    (hB : ∀ i, MeasurableSet (B i)) {q : ℝ≥0∞}
    (hsmall : ∀ i, ∀ᵐ a ∂P.map U, a ∈ A → κ a (F i ⁻¹' B i) ≤ q) :
    P (⋂ i, (F i ∘ Y) ⁻¹' B i) ≤ P.map U Aᶜ + q ^ Fintype.card ι := by
  have htarget : MeasurableSet (⋂ i, F i ⁻¹' B i) := by
    exact MeasurableSet.iInter fun i ↦ (hB i).preimage (hF i)
  have hproduct : ∀ᵐ a ∂P.map U,
      κ a (⋂ i, F i ⁻¹' B i) = ∏ i, κ a (F i ⁻¹' B i) := by
    exact hindep.meas_iInter (fun i ↦ ⟨B i, hB i, rfl⟩)
  have hsmallAll : ∀ᵐ a ∂P.map U,
      ∀ i, a ∈ A → κ a (F i ⁻¹' B i) ≤ q := by
    exact ae_all_iff.2 hsmall
  have hkernel : ∀ᵐ a ∂P.map U,
      a ∈ A → κ a (⋂ i, F i ⁻¹' B i) ≤ q ^ Fintype.card ι := by
    filter_upwards [hproduct, hsmallAll] with a hproduct hsmallAll ha
    calc
      κ a (⋂ i, F i ⁻¹' B i) = ∏ i, κ a (F i ⁻¹' B i) := hproduct
      _ ≤ ∏ _ : ι, q := by
        refine Finset.prod_le_prod (fun _ _ ↦ bot_le) ?_
        intro i _
        exact hsmallAll i ha
      _ = q ^ Fintype.card ι := by simp
  have hevent : Y ⁻¹' (⋂ i, F i ⁻¹' B i) = ⋂ i, (F i ∘ Y) ⁻¹' B i := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_iInter, Function.comp_apply]
  rw [← hevent]
  exact HasCondDistrib.measure_preimage_le_measure_map_compl_add_of_ae_on
    hcond hA htarget hkernel

end

end MMNNTrain
