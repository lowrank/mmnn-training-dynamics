import Mathlib.Probability.HasCondDistrib

/-!
Conditional laws for measurable maps whose parameters are independent of the
random input.  The result is deliberately abstract: a spectral construction
can use it once its environment-dependent map has been proved measurable.
-/

namespace MMNNTrain

open MeasureTheory ProbabilityTheory

noncomputable section

private theorem compProd_id_prod_const_eq_map_prod
    {E A : Type*} [MeasurableSpace E] [MeasurableSpace A]
    (μ : Measure E) (ν : Measure A) [SFinite μ] [SFinite ν] :
    μ ⊗ₘ (Kernel.id ×ₖ Kernel.const E ν) =
      (μ.prod ν).map (fun ea : E × A => (ea.1, (ea.1, ea.2))) := by
  have hduplicate : Measurable (fun ea : E × A => (ea.1, (ea.1, ea.2))) :=
    measurable_fst.prodMk (measurable_fst.prodMk measurable_snd)
  have hpre (s : Set (E × E × A)) (hs : MeasurableSet s) :
      MeasurableSet ((fun ea : E × A => (ea.1, (ea.1, ea.2))) ⁻¹' s) :=
    hduplicate hs
  ext s hs
  rw [Measure.compProd_apply hs, Measure.map_apply (by fun_prop) hs,
    Measure.prod_apply (hpre s hs)]
  simp_rw [Kernel.prod_apply, Kernel.id_apply, Kernel.const_apply]
  simp_rw [Measure.prod_apply (measurable_prodMk_left hs)]
  simp_rw [lintegral_dirac' _
    (measurable_measure_prodMk_left (measurable_prodMk_left hs))]
  apply lintegral_congr
  intro a
  congr 1

/-- Independent measurable variables have the constant conditional law of the second variable. -/
theorem IndepFun.hasCondDistrib_const
    {Ω 𝓧 𝓨 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝓧] [MeasurableSpace 𝓨]
    {μ : Measure Ω} {X : Ω → 𝓧} {Y : Ω → 𝓨} [IsFiniteMeasure μ]
    (hIndependent : IndepFun X Y μ)
    (hX : Measurable X) (hY : Measurable Y) :
    HasCondDistrib Y X (Kernel.const 𝓧 (μ.map Y)) μ := by
  refine ⟨(hX.prodMk hY).aemeasurable, ?_⟩
  change μ.map (fun ω => (X ω, Y ω)) = _
  rw [Measure.compProd_const]
  exact hIndependent.map_prod_eq_prod_map_map hX.aemeasurable hY.aemeasurable

/-- An independent input retains its explicit conditional law after a
measurable transformation which also reads the conditioning parameter. -/
theorem IndepFun.hasCondDistrib_parametric_map
    {Ω E A Y : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    [MeasurableSpace A] [MeasurableSpace Y] {P : Measure Ω}
    [IsFiniteMeasure P] {environment : Ω → E} {input : Ω → A}
    (hIndependent : IndepFun input environment P)
    (hEnvironment : Measurable environment) (hInput : Measurable input)
    (f : E × A → Y) (hf : Measurable f) :
    HasCondDistrib (fun ω => f (environment ω, input ω)) environment
      ((Kernel.id ×ₖ Kernel.const E (P.map input)).map f) P := by
  have hPair : Measurable (fun ω => (environment ω, input ω)) :=
    hEnvironment.prodMk hInput
  refine ⟨(hEnvironment.prodMk (hf.comp hPair)).aemeasurable, ?_⟩
  let g : E × A → E × Y := fun ea => (ea.1, f ea)
  have hg : Measurable g := measurable_fst.prodMk hf
  have hMap :
      P.map (fun ω => (environment ω, f (environment ω, input ω))) =
        (P.map (fun ω => (environment ω, input ω))).map g := by
    rw [Measure.map_map hg hPair]
    rfl
  calc
    P.map (fun ω => (environment ω, f (environment ω, input ω))) =
        (P.map (fun ω => (environment ω, input ω))).map g := hMap
    _ = ((P.map environment).prod (P.map input)).map g := by
      rw [hIndependent.symm.map_prod_eq_prod_map_map hEnvironment.aemeasurable
        hInput.aemeasurable]
    _ = ((P.map environment) ⊗ₘ
        ((Kernel.id ×ₖ Kernel.const E (P.map input)).map f)) := by
      rw [Measure.compProd_map hf, compProd_id_prod_const_eq_map_prod]
      rw [Measure.map_map (by fun_prop) (by fun_prop)]
      rfl

end

end MMNNTrain
