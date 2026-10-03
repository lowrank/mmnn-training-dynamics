import MMNNTrain.Scaffold.Probability.Conditioning.ConditionalKernelTailIntegrationOnEvent
import MMNNTrain.Scaffold.Probability.Conditioning.ParametricConditionalMapKernel

/-!
Transport of a parameterized conditional band through a conditional law.

A fixed-fiber tail may be centered at a measurable function of the conditioning
variable.  This module turns an interval band around that center into one raw
absolute-deviation event, charging only the complement of the environment set
where the fiberwise band estimate holds.
-/

namespace MMNNTrain

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

noncomputable section

/-- A conditional real-valued band whose endpoints lie inside a measurable
centered interval yields the corresponding unconditional absolute-deviation
bound after charging the bad environment set. -/
theorem HasCondDistrib.measure_preimage_abs_sub_gt_le_of_band_on
    {Ω X : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
    {P : Measure Ω} [IsProbabilityMeasure P] {A : Set X}
    {U : Ω → X} {Y : Ω → ℝ} {κ : Kernel X ℝ} [IsSFiniteKernel κ]
    (h : HasCondDistrib Y U κ P) (hA : MeasurableSet A)
    (center lower upper : X → ℝ) (hcenter : Measurable center) (epsilon : ℝ)
    {c : ℝ≥0∞}
    (hband : ∀ u ∈ A, κ u (Set.Icc (lower u) (upper u))ᶜ ≤ c)
    (hcontain : ∀ u ∈ A,
      center u - epsilon ≤ lower u ∧ upper u ≤ center u + epsilon) :
    P {omega | epsilon < |Y omega - center (U omega)|} ≤ P.map U Aᶜ + c := by
  let F : X × ℝ → ℝ := fun p ↦ p.2 - center p.1
  let B : Set ℝ := {t | epsilon < |t|}
  have hF : Measurable F := by
    dsimp only [F]
    exact measurable_snd.sub (hcenter.comp measurable_fst)
  have hB : MeasurableSet B := by
    change MeasurableSet (abs ⁻¹' Set.Ioi epsilon)
    exact MeasurableSet.preimage measurableSet_Ioi continuous_abs.measurable
  have hkernel (u : X) (hu : u ∈ A) :
      ((κ ⊗ₖ Kernel.deterministic F hF).snd) u B ≤ c := by
    rw [Kernel.compProd_deterministic_snd_apply κ F hF u]
    have hFu : Measurable (fun t : ℝ ↦ F (u, t)) :=
      hF.comp (measurable_const.prodMk measurable_id)
    rw [Measure.map_apply hFu hB]
    have hset : (fun t : ℝ ↦ F (u, t)) ⁻¹' B =
        (Set.Icc (center u - epsilon) (center u + epsilon))ᶜ := by
      ext t
      change epsilon < |t - center u| ↔
        ¬ (center u - epsilon ≤ t ∧ t ≤ center u + epsilon)
      constructor
      · intro ht hinterval
        apply (not_le_of_gt ht)
        apply abs_le.mpr
        constructor <;> linarith [hinterval.1, hinterval.2]
      · intro hinterval
        apply lt_of_not_ge
        intro habs
        apply hinterval
        obtain ⟨habsLower, habsUpper⟩ := abs_le.mp habs
        constructor <;> linarith
    rw [hset]
    refine (measure_mono ?_).trans (hband u hu)
    intro t ht
    simp only [Set.mem_compl_iff, Set.mem_Icc] at ht ⊢
    intro hbandInterval
    apply ht
    obtain ⟨hlower, hupper⟩ := hcontain u hu
    exact ⟨hlower.trans hbandInterval.1, hbandInterval.2.trans hupper⟩
  have hparametric := h.parametric_map F hF
  have hmeasure := HasCondDistrib.measure_preimage_le_measure_map_compl_add_of_forall_on
    hparametric hA hB hkernel
  change P {omega | epsilon < |F (U omega, Y omega)|} ≤ P.map U Aᶜ + c at hmeasure
  simpa only [F] using hmeasure

/-- A conditional tail already centered at a measurable fiberwise function
transports directly after charging the complement of its valid environment. -/
theorem HasCondDistrib.measure_preimage_abs_sub_gt_le_on
    {Ω X : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
    {P : Measure Ω} [IsProbabilityMeasure P] {A : Set X}
    {U : Ω → X} {Y : Ω → ℝ} {κ : Kernel X ℝ} [IsSFiniteKernel κ]
    (h : HasCondDistrib Y U κ P) (hA : MeasurableSet A)
    (center : X → ℝ) (hcenter : Measurable center) (epsilon : ℝ)
    {c : ℝ≥0∞}
    (htail : ∀ u ∈ A, κ u {t | epsilon < |t - center u|} ≤ c) :
    P {omega | epsilon < |Y omega - center (U omega)|} ≤ P.map U Aᶜ + c := by
  let F : X × ℝ → ℝ := fun p ↦ p.2 - center p.1
  let B : Set ℝ := {t | epsilon < |t|}
  have hF : Measurable F := by
    dsimp only [F]
    exact measurable_snd.sub (hcenter.comp measurable_fst)
  have hB : MeasurableSet B := by
    change MeasurableSet (abs ⁻¹' Set.Ioi epsilon)
    exact MeasurableSet.preimage measurableSet_Ioi continuous_abs.measurable
  have hkernel (u : X) (hu : u ∈ A) :
      ((κ ⊗ₖ Kernel.deterministic F hF).snd) u B ≤ c := by
    rw [Kernel.compProd_deterministic_snd_apply κ F hF u]
    have hFu : Measurable (fun t : ℝ ↦ F (u, t)) :=
      hF.comp (measurable_const.prodMk measurable_id)
    rw [Measure.map_apply hFu hB]
    change κ u {t | epsilon < |t - center u|} ≤ c
    exact htail u hu
  have hparametric := h.parametric_map F hF
  have hmeasure := HasCondDistrib.measure_preimage_le_measure_map_compl_add_of_forall_on
    hparametric hA hB hkernel
  change P {omega | epsilon < |F (U omega, Y omega)|} ≤ P.map U Aᶜ + c at hmeasure
  simpa only [F] using hmeasure

/-- The real-valued version of the parameterized conditional-band transport.
Finite conditional kernels permit direct reuse of real Chernoff bounds. -/
theorem HasCondDistrib.measureReal_preimage_abs_sub_gt_le_of_band_on
    {Ω X : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
    {P : Measure Ω} [IsProbabilityMeasure P] {A : Set X}
    {U : Ω → X} {Y : Ω → ℝ} {κ : Kernel X ℝ} [IsFiniteKernel κ]
    (h : HasCondDistrib Y U κ P) (hA : MeasurableSet A)
    (center lower upper : X → ℝ) (hcenter : Measurable center) (epsilon c : ℝ)
    (hc : 0 ≤ c)
    (hband : ∀ u ∈ A, (κ u).real (Set.Icc (lower u) (upper u))ᶜ ≤ c)
    (hcontain : ∀ u ∈ A,
      center u - epsilon ≤ lower u ∧ upper u ≤ center u + epsilon) :
    P.real {omega | epsilon < |Y omega - center (U omega)|} ≤
      (P.map U).real Aᶜ + c := by
  let _ : IsProbabilityMeasure (P.map U) :=
    Measure.isProbabilityMeasure_map h.aemeasurable_fst
  have hkernel (u : X) (hu : u ∈ A) :
      κ u (Set.Icc (lower u) (upper u))ᶜ ≤ ENNReal.ofReal c := by
    rw [ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _) hc]
    exact hband u hu
  have hmeasure := HasCondDistrib.measure_preimage_abs_sub_gt_le_of_band_on h hA
    center lower upper hcenter epsilon hkernel hcontain
  change (P {omega | epsilon < |Y omega - center (U omega)|}).toReal ≤
    (P.map U Aᶜ).toReal + c
  calc
    (P {omega | epsilon < |Y omega - center (U omega)|}).toReal ≤
        (P.map U Aᶜ + ENNReal.ofReal c).toReal :=
      ENNReal.toReal_mono
        (ENNReal.add_ne_top.mpr ⟨measure_ne_top _ _, ENNReal.ofReal_ne_top⟩) hmeasure
    _ = (P.map U Aᶜ).toReal + c := by
      rw [ENNReal.toReal_add (measure_ne_top _ _) ENNReal.ofReal_ne_top,
        ENNReal.toReal_ofReal hc]

/-- The real-valued direct centered-tail transport for finite conditional
kernels. -/
theorem HasCondDistrib.measureReal_preimage_abs_sub_gt_le_on
    {Ω X : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
    {P : Measure Ω} [IsProbabilityMeasure P] {A : Set X}
    {U : Ω → X} {Y : Ω → ℝ} {κ : Kernel X ℝ} [IsFiniteKernel κ]
    (h : HasCondDistrib Y U κ P) (hA : MeasurableSet A)
    (center : X → ℝ) (hcenter : Measurable center) (epsilon c : ℝ) (hc : 0 ≤ c)
    (htail : ∀ u ∈ A, (κ u).real {t | epsilon < |t - center u|} ≤ c) :
    P.real {omega | epsilon < |Y omega - center (U omega)|} ≤
      (P.map U).real Aᶜ + c := by
  let _ : IsProbabilityMeasure (P.map U) :=
    Measure.isProbabilityMeasure_map h.aemeasurable_fst
  have hkernel (u : X) (hu : u ∈ A) :
      κ u {t | epsilon < |t - center u|} ≤ ENNReal.ofReal c := by
    rw [ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _) hc]
    exact htail u hu
  have hmeasure := HasCondDistrib.measure_preimage_abs_sub_gt_le_on h hA
    center hcenter epsilon hkernel
  change (P {omega | epsilon < |Y omega - center (U omega)|}).toReal ≤
    (P.map U Aᶜ).toReal + c
  calc
    (P {omega | epsilon < |Y omega - center (U omega)|}).toReal ≤
        (P.map U Aᶜ + ENNReal.ofReal c).toReal :=
      ENNReal.toReal_mono
        (ENNReal.add_ne_top.mpr ⟨measure_ne_top _ _, ENNReal.ofReal_ne_top⟩) hmeasure
    _ = (P.map U Aᶜ).toReal + c := by
      rw [ENNReal.toReal_add (measure_ne_top _ _) ENNReal.ofReal_ne_top,
        ENNReal.toReal_ofReal hc]

end

end MMNNTrain
