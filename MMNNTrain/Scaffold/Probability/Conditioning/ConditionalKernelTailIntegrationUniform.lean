import MMNNTrain.Scaffold.Probability.Conditioning.ConditionalKernelTailIntegrationOnEvent

/-!
Uniform conditional-kernel tail integration.
This is the global special case of the environment-event integration lemma.
-/

namespace MMNNTrain

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

noncomputable section

/-- A global conditional-kernel target-event bound transports directly to the
unconditional target-event probability. -/
theorem HasCondDistrib.measure_preimage_le_of_forall
    {Ω 𝓧 𝓨 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝓧] [MeasurableSpace 𝓨]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → 𝓧} {Y : Ω → 𝓨}
    {κ : Kernel 𝓧 𝓨} [IsSFiniteKernel κ] (h : HasCondDistrib Y X κ P)
    {B : Set 𝓨} (hB : MeasurableSet B) {c : ℝ≥0∞} (hκ : ∀ x, κ x B ≤ c) :
    P (Y ⁻¹' B) ≤ c := by
  simpa using HasCondDistrib.measure_preimage_le_measure_map_compl_add_of_forall_on h
    (A := Set.univ) MeasurableSet.univ hB (fun x _ ↦ hκ x)

end

end MMNNTrain
