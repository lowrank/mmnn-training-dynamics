import MMNNTrain.Initialization.Fields.Score.InitializationCompactifiedChordConditionalAmplitudeEnergy
import MMNNTrain.Initialization.Fields.Score.InitializationEnvironmentDependentCompactifiedChordSectionContinuity
import MMNNTrain.Initialization.Fields.FrozenTaylor.InitializationFrozenHiddenTaylorConditionalResidualSectionAffine
import MMNNTrain.Initialization.Fields.FrozenTaylor.InitializationFrozenHiddenTaylorPhaseContinuity
import MMNNTrain.Initialization.Conditioning.Amplitudes.InitializationNonAmplitudeContinuity
import MMNNTrain.Model.Analysis.ParametricL2Icc

/-!
Joint compact-source continuity of the frozen sine section multiplied by the
environment-selected compactified chord.
-/

namespace MMNNTrain

open MeasureTheory

noncomputable section

private theorem continuous_uncurry_nonAmplitudeEnvironmentCompactifiedChordSection
    (n r : ℕ) (x y : ℝ) :
    Continuous (fun et : NonAmplitudeEnvironment n r × Set.Icc (-1 : ℝ) 1 ↦
      nonAmplitudeEnvironmentCompactifiedChordSection n r x y et.1 et.2) := by
  unfold nonAmplitudeEnvironmentCompactifiedChordSection
  change Continuous ((fun ez : OuterWeightMatrixEnvironment n r × ℝ ↦
    outerWeightMatrixEnvironmentCompactifiedChordSection n r x y ez.1 ez.2) ∘
    fun et : NonAmplitudeEnvironment n r × Set.Icc (-1 : ℝ) 1 ↦
      (outerWeightMatrixEnvironmentTuple n r (nonAmplitudeEnvironmentLift n r et.1),
        (et.2 : ℝ)))
  exact (continuous_uncurry_outerWeightMatrixEnvironmentCompactifiedChordSection n r x y).comp
    ((((continuous_outerWeightMatrixEnvironmentTuple n r).comp
      (continuous_nonAmplitudeEnvironmentLift n r)).comp continuous_fst).prodMk
        (continuous_subtype_val.comp continuous_snd))

set_option maxHeartbeats 800000 in
private theorem continuous_uncurry_frozenHiddenTaylorConditionalChordSineSection
    {n r M : ℕ} (x y : ℝ) (k : Fin n) :
    Continuous (fun et : NonAmplitudeEnvironment n r × Set.Icc (-1 : ℝ) 1 ↦
      frozenHiddenTaylorConditionalSineSection n r M et.1
        (nonAmplitudeEnvironmentCompactifiedChordSection n r x y et.1) k et.2) := by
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
  exact hsine.mul (continuous_uncurry_nonAmplitudeEnvironmentCompactifiedChordSection n r x y)

private theorem frozenHiddenTaylorConditionalChordSineSectionL2_eq_parametricL2Icc
    {n r M : ℕ} (x y : ℝ) (e : NonAmplitudeEnvironment n r) (k : Fin n) :
    frozenHiddenTaylorConditionalSineSectionL2 n r M e
      (nonAmplitudeEnvironmentCompactifiedChordSection n r x y e)
      (continuous_nonAmplitudeEnvironmentCompactifiedChordSection n r x y e) k =
      parametricL2Icc
        (fun et : NonAmplitudeEnvironment n r × Set.Icc (-1 : ℝ) 1 ↦
          frozenHiddenTaylorConditionalSineSection n r M et.1
            (nonAmplitudeEnvironmentCompactifiedChordSection n r x y et.1) k et.2)
        (continuous_uncurry_frozenHiddenTaylorConditionalChordSineSection x y k) e := by
  rw [Lp.ext_iff]
  filter_upwards [
    frozenHiddenTaylorConditionalSineSectionL2_coeFn_ae n r M e
      (nonAmplitudeEnvironmentCompactifiedChordSection n r x y e)
      (continuous_nonAmplitudeEnvironmentCompactifiedChordSection n r x y e) k,
    parametricL2Icc_coeFn_ae_eq_of_eq_on_sourceIcc
      (fun et : NonAmplitudeEnvironment n r × Set.Icc (-1 : ℝ) 1 ↦
        frozenHiddenTaylorConditionalSineSection n r M et.1
          (nonAmplitudeEnvironmentCompactifiedChordSection n r x y et.1) k et.2)
      (continuous_uncurry_frozenHiddenTaylorConditionalChordSineSection x y k)
      (fun e t ↦ frozenHiddenTaylorConditionalSineSection n r M e
        (nonAmplitudeEnvironmentCompactifiedChordSection n r x y e) k t)
      (by intro _ _ _; rfl) e] with t hsection hlift
  rw [hsection, hlift]

/-- The compactified-chord frozen sine section varies continuously in the
non-amplitude environment as a normalized-source `L²` vector. -/
theorem continuous_frozenHiddenTaylorConditionalChordSineSectionL2
    {n r M : ℕ} (x y : ℝ) (k : Fin n) :
    Continuous (fun e : NonAmplitudeEnvironment n r ↦
      frozenHiddenTaylorConditionalSineSectionL2 n r M e
        (nonAmplitudeEnvironmentCompactifiedChordSection n r x y e)
        (continuous_nonAmplitudeEnvironmentCompactifiedChordSection n r x y e) k) := by
  have heq : (fun e : NonAmplitudeEnvironment n r ↦
      frozenHiddenTaylorConditionalSineSectionL2 n r M e
        (nonAmplitudeEnvironmentCompactifiedChordSection n r x y e)
        (continuous_nonAmplitudeEnvironmentCompactifiedChordSection n r x y e) k) =
      parametricL2Icc
        (fun et : NonAmplitudeEnvironment n r × Set.Icc (-1 : ℝ) 1 ↦
          frozenHiddenTaylorConditionalSineSection n r M et.1
            (nonAmplitudeEnvironmentCompactifiedChordSection n r x y et.1) k et.2)
        (continuous_uncurry_frozenHiddenTaylorConditionalChordSineSection x y k) := by
    funext e
    exact frozenHiddenTaylorConditionalChordSineSectionL2_eq_parametricL2Icc x y e k
  rw [heq]
  exact continuous_parametricL2Icc _
    (continuous_uncurry_frozenHiddenTaylorConditionalChordSineSection x y k)

end

end MMNNTrain
