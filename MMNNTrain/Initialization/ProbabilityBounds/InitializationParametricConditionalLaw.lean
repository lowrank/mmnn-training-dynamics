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

private theorem compProd_prodMkRight_eq_prod
    {E X Y : Type*} [MeasurableSpace E] [MeasurableSpace X] [MeasurableSpace Y]
    (κ : Kernel E X) (η : Kernel E Y) [IsSFiniteKernel κ] [IsSFiniteKernel η] :
    κ ⊗ₖ Kernel.prodMkRight X η = κ ×ₖ η := by
  ext e s hs
  rw [Kernel.compProd_apply hs, Kernel.prod_apply, Measure.prod_apply hs]
  rfl

/-- Fiberwise independence upgrades a conditional pair law to a conditional law
of its second coordinate given the environment and first coordinate. -/
theorem HasCondDistrib.snd_given_fst_of_fiber_indep
    {Ω E X Y : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    [MeasurableSpace X] [MeasurableSpace Y] (μ : Measure Ω) [IsFiniteMeasure μ]
    (environment : Ω → E) (pair : Ω → X × Y) (κ : Kernel E (X × Y))
    [IsMarkovKernel κ] (hConditional : HasCondDistrib pair environment κ μ)
    (hIndependent : ∀ e, IndepFun (@Prod.fst X Y) (@Prod.snd X Y) (κ e)) :
    HasCondDistrib (fun ω ↦ (pair ω).snd)
      (fun ω ↦ (environment ω, (pair ω).fst))
      (Kernel.prodMkRight X κ.snd) μ := by
  have hProduct : κ = κ.fst ×ₖ κ.snd := by
    ext e s hs
    have hFiber := (hIndependent e).map_prod_eq_prod_map_map measurable_fst.aemeasurable
      measurable_snd.aemeasurable
    have hId : (fun ω : X × Y ↦ (ω.1, ω.2)) = id := rfl
    rw [hId, Measure.map_id] at hFiber
    have hMeasure : κ e = (κ.fst ×ₖ κ.snd) e := by
      rw [Kernel.prod_apply]
      simpa only [Kernel.fst_apply, Kernel.snd_apply] using hFiber
    exact congrArg (fun m ↦ m s) hMeasure
  have hFactor : κ = κ.fst ⊗ₖ Kernel.prodMkRight X κ.snd :=
    hProduct.trans (compProd_prodMkRight_eq_prod κ.fst κ.snd).symm
  refine HasCondDistrib.of_compProd (κ := κ.fst)
    (η := Kernel.prodMkRight X κ.snd) ?_
  rw [← hFactor]
  exact hConditional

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

/-- Independence of two measurable functions of an input transfers to the law
of that input.  This is the fiberwise transport used when a fixed environment
selects two independent Gaussian spectral components. -/
theorem indepFun_map_of_indepFun_comp
    {Ω A X Y : Type*} [MeasurableSpace Ω] [MeasurableSpace A]
    [MeasurableSpace X] [MeasurableSpace Y] {P : Measure Ω} [IsFiniteMeasure P]
    {input : Ω → A} {f : A → X} {g : A → Y}
    (hinput : Measurable input) (hf : Measurable f) (hg : Measurable g)
    (h : IndepFun (f ∘ input) (g ∘ input) P) :
    IndepFun f g (P.map input) := by
  rw [indepFun_iff_map_prod_eq_prod_map_map hf.aemeasurable hg.aemeasurable]
  rw [Measure.map_map (hf.prodMk hg) hinput, Measure.map_map hf hinput,
    Measure.map_map hg hinput]
  simpa only [Function.comp_def] using
    h.map_prod_eq_prod_map_map (hf.comp hinput).aemeasurable
      (hg.comp hinput).aemeasurable

end

end MMNNTrain
