import MMNNTrain.Initialization.Fields.FrozenTaylor.InitializationFrozenHiddenTaylorConditionalResidualSectionAffine
import MMNNTrain.Initialization.Fields.FrozenTaylor.InitializationFrozenHiddenTaylorPhaseContinuity
import MMNNTrain.Initialization.Conditioning.Amplitudes.InitializationNonAmplitudeContinuity
import MMNNTrain.Model.Analysis.ParametricL2Icc

/-!
Continuous `L²` realization of a frozen hidden-Taylor sine section with a
fixed continuous source multiplier.
-/

namespace MMNNTrain

open MeasureTheory

noncomputable section

set_option maxHeartbeats 800000 in
private theorem continuous_uncurry_frozenHiddenTaylorConditionalSineSection_onIcc
    {n r M : ℕ} (v : ℝ → ℝ) (hv : Continuous v) (k : Fin n) :
    Continuous (fun et : NonAmplitudeEnvironment n r × Set.Icc (-1 : ℝ) 1 ↦
      frozenHiddenTaylorConditionalSineSection n r M et.1 v k et.2) := by
  unfold frozenHiddenTaylorConditionalSineSection
  let data := fun e : NonAmplitudeEnvironment n r ↦
    (outerWeightMatrixEnvironmentTuple n r (nonAmplitudeEnvironmentLift n r e),
      initializationOuterWeightMatrix n r (nonAmplitudeEnvironmentLift n r e))
  have hdata : Continuous data := continuous_nonAmplitudeEnvironmentOuterWeightData n r
  have hsine : Continuous (fun et : NonAmplitudeEnvironment n r × Set.Icc (-1 : ℝ) 1 ↦
      outerWeightMatrixEnvironmentFrozenHiddenTaylorSineFeature n r M
        (data et.1).1 (data et.1).2 k et.2) := by
    change Continuous ((fun eat :
      (OuterWeightMatrixEnvironment n r × (Fin n → Fin r → ℝ)) × ℝ ↦
      outerWeightMatrixEnvironmentFrozenHiddenTaylorSineFeature n r M
        eat.1.1 eat.1.2 k eat.2) ∘
      fun et : NonAmplitudeEnvironment n r × Set.Icc (-1 : ℝ) 1 ↦
        (data et.1, (et.2 : ℝ)))
    exact (continuous_uncurry_outerWeightMatrixEnvironmentFrozenHiddenTaylorSineFeature
      n r M k).comp
      ((hdata.comp continuous_fst).prodMk
        (continuous_subtype_val.comp continuous_snd))
  exact hsine.mul (hv.comp (continuous_subtype_val.comp continuous_snd))

private theorem frozenHiddenTaylorConditionalSineSectionL2_eq_parametricL2Icc
    {n r M : ℕ} (v : ℝ → ℝ) (hv : Continuous v) (e : NonAmplitudeEnvironment n r) (k : Fin n) :
    frozenHiddenTaylorConditionalSineSectionL2 n r M e v hv k =
      parametricL2Icc
        (fun et : NonAmplitudeEnvironment n r × Set.Icc (-1 : ℝ) 1 ↦
          frozenHiddenTaylorConditionalSineSection n r M et.1 v k et.2)
        (continuous_uncurry_frozenHiddenTaylorConditionalSineSection_onIcc v hv k) e := by
  rw [Lp.ext_iff]
  filter_upwards [
    frozenHiddenTaylorConditionalSineSectionL2_coeFn_ae n r M e v hv k,
    parametricL2Icc_coeFn_ae_eq_of_eq_on_sourceIcc
      (fun et : NonAmplitudeEnvironment n r × Set.Icc (-1 : ℝ) 1 ↦
        frozenHiddenTaylorConditionalSineSection n r M et.1 v k et.2)
      (continuous_uncurry_frozenHiddenTaylorConditionalSineSection_onIcc v hv k)
      (fun e x ↦ frozenHiddenTaylorConditionalSineSection n r M e v k x)
      (by intro p x hx; rfl) e] with x hsection hlift
  rw [hsection, hlift]

/-- With a fixed continuous source multiplier, a frozen hidden-Taylor sine
section varies continuously in its non-amplitude environment as an `L²` vector. -/
theorem continuous_frozenHiddenTaylorConditionalSineSectionL2
    {n r M : ℕ} (v : ℝ → ℝ) (hv : Continuous v) (k : Fin n) :
    Continuous (fun e : NonAmplitudeEnvironment n r ↦
      frozenHiddenTaylorConditionalSineSectionL2 n r M e v hv k) := by
  have heq : (fun e : NonAmplitudeEnvironment n r ↦
      frozenHiddenTaylorConditionalSineSectionL2 n r M e v hv k) =
      parametricL2Icc
        (fun et : NonAmplitudeEnvironment n r × Set.Icc (-1 : ℝ) 1 ↦
          frozenHiddenTaylorConditionalSineSection n r M et.1 v k et.2)
        (continuous_uncurry_frozenHiddenTaylorConditionalSineSection_onIcc v hv k) := by
    funext e
    exact frozenHiddenTaylorConditionalSineSectionL2_eq_parametricL2Icc v hv e k
  rw [heq]
  exact continuous_parametricL2Icc _
    (continuous_uncurry_frozenHiddenTaylorConditionalSineSection_onIcc v hv k)

end

end MMNNTrain
