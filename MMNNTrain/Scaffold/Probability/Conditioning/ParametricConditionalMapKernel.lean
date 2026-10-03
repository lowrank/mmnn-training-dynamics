import MMNNTrain.Scaffold.Probability.Conditioning.ParametricConditionalMap

/-!
Fiberwise simplification for the deterministic extension used by
`HasCondDistrib.parametric_map`.
-/

namespace ProbabilityTheory

open MeasureTheory

noncomputable section

namespace Kernel

/-- At a fixed parameter, adjoining a deterministic measurable value and
projecting it out is just pushforward by the corresponding fiber map. -/
theorem compProd_deterministic_snd_apply
    {X Y Z : Type*} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]
    [MeasurableSingletonClass Z] (κ : Kernel X Y) [IsSFiniteKernel κ]
    (F : X × Y → Z) (hF : Measurable F) (x : X) :
    ((κ ⊗ₖ Kernel.deterministic F hF).snd) x =
      (κ x).map (fun y ↦ F (x, y)) := by
  have hFx : Measurable (fun y : Y ↦ F (x, y)) :=
    hF.comp (measurable_const.prodMk measurable_id)
  ext s hs
  rw [Kernel.snd_apply' _ x hs,
    Kernel.compProd_deterministic_apply hF (measurable_snd hs),
    Measure.map_apply hFx hs]
  rfl

end Kernel

end

end ProbabilityTheory
