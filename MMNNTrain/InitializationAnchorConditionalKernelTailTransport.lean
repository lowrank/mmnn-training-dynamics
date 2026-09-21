import MMNNTrain.ConditionalKernelTailIntegrationOnEvent

/-! Parameter-dependent conditional-tail transport without hidden-score imports. -/

namespace MMNNTrain

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

noncomputable section

/-- A measurable pair event with a fiberwise tail on an exposed good set has a
global tail after charging that set's complement. -/
theorem HasCondDistrib.measure_pair_preimage_le_measure_map_compl_add_of_forall_on_anchor
    {Ω X Y : Type*} [MeasurableSpace Ω] [MeasurableSpace X] [MeasurableSpace Y]
    {P : Measure Ω} [IsProbabilityMeasure P] {f : Ω → X} {g : Ω → Y}
    {κ : Kernel X Y} [IsMarkovKernel κ] (h : HasCondDistrib g f κ P)
    {E : Set X} {T : Set (X × Y)} (hE : MeasurableSet E) (hT : MeasurableSet T)
    {c : ℝ≥0∞} (hκ : ∀ x ∈ E, κ x {y | (x, y) ∈ T} ≤ c) :
    P ((fun ω ↦ (f ω, g ω)) ⁻¹' T) ≤ P.map f Eᶜ + c := by
  change P {ω | (f ω, g ω) ∈ T} ≤ P.map f Eᶜ + c
  exact HasCondDistrib.measure_preimage_pair_le_measure_map_compl_add_of_ae_on
    h hE hT (Filter.Eventually.of_forall fun x hx ↦ hκ x hx)

end

end MMNNTrain
