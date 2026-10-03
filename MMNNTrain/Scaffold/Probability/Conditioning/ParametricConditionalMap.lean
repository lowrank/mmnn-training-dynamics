import Mathlib.Probability.HasCondDistrib

/-!
Conditional distributions of measurable maps which read both a conditioning
variable and a conditionally distributed variable.
-/

namespace ProbabilityTheory

open MeasureTheory

noncomputable section

/-- A measurable map of a conditioning variable and a conditionally
distributed variable has the conditional law obtained by adjoining its
deterministic value to the original kernel and then taking the second
coordinate. -/
theorem HasCondDistrib.parametric_map
    {Ω X Y Z : Type*} [MeasurableSpace Ω] [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSpace Z] {μ : Measure Ω} [SFinite μ] {A : Ω → X} {B : Ω → Y}
    {κ : Kernel X Y} [IsSFiniteKernel κ] (h : HasCondDistrib B A κ μ)
    (F : X × Y → Z) (hF : Measurable F) :
    HasCondDistrib (fun ω ↦ F (A ω, B ω)) A
      ((κ ⊗ₖ Kernel.deterministic F hF).snd) μ := by
  refine HasCondDistrib.snd (Y := fun ω ↦ (B ω, F (A ω, B ω))) ?_
  refine ⟨?_, ?_⟩
  · exact h.aemeasurable_fst.prodMk (h.aemeasurable_snd.prodMk
      (hF.comp_aemeasurable (h.aemeasurable_fst.prodMk h.aemeasurable_snd)))
  · calc
      μ.map (fun ω ↦ (A ω, (B ω, F (A ω, B ω)))) =
          (μ.map (fun ω ↦ (A ω, B ω))).map
            (fun xy ↦ (xy.1, (xy.2, F xy))) := by
              rw [AEMeasurable.map_map_of_aemeasurable (by fun_prop) h.aemeasurable]
              rfl
      _ = (μ.map A ⊗ₘ κ).map (fun xy ↦ (xy.1, (xy.2, F xy))) := by rw [h.map_eq]
      _ = ((μ.map A ⊗ₘ κ) ⊗ₘ Kernel.deterministic F hF).map
          MeasurableEquiv.prodAssoc := by
            rw [Measure.compProd_deterministic hF]
            change (μ.map A ⊗ₘ κ).map (fun xy : X × Y ↦ (xy.1, (xy.2, F xy))) =
              ((μ.map A ⊗ₘ κ).map (fun xy : X × Y ↦ (xy, F xy))).map
                MeasurableEquiv.prodAssoc
            have hdet : Measurable (fun xy : X × Y ↦ (xy, F xy)) := measurable_id.prodMk hF
            rw [Measure.map_map MeasurableEquiv.prodAssoc.measurable hdet]
            rfl
      _ = μ.map A ⊗ₘ (κ ⊗ₖ Kernel.deterministic F hF) := Measure.compProd_assoc'

end

end ProbabilityTheory
