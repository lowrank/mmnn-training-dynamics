import MMNNTrain.Initialization.Fields.FrozenTaylor.InitializationFrozenHiddenTaylorWeightedCosineEnergy
import MMNNTrain.Initialization.Fields.FrozenTaylor.InitializationFrozenHiddenTaylorPhaseContinuity
import MMNNTrain.Initialization.Conditioning.Amplitudes.InitializationNonAmplitudeContinuity
import MMNNTrain.Model.Analysis.ParametricL2Icc

/-!
Continuous `L²` realization of a frozen hidden-Taylor cosine row.
-/

namespace MMNNTrain

open MeasureTheory

noncomputable section

set_option maxHeartbeats 800000 in
private theorem continuous_uncurry_outerWeightMatrixEnvironmentFrozenHiddenTaylorCosineFeature_onIcc
    {n r M : ℕ} (k : Fin n) :
    Continuous (fun eat :
      (OuterWeightMatrixEnvironment n r × (Fin n → Fin r → ℝ)) ×
        (Set.Icc (-1 : ℝ) 1) ↦
      outerWeightMatrixEnvironmentFrozenHiddenTaylorCosineFeature n r M
        eat.1.1 eat.1.2 k eat.2) :=
  (continuous_uncurry_outerWeightMatrixEnvironmentFrozenHiddenTaylorCosineFeature n r M k).comp
    (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))

private theorem outerWeightMatrixEnvironmentFrozenHiddenTaylorCosineFeatureL2_eq_parametricL2Icc
    {n r M : ℕ} (ea : OuterWeightMatrixEnvironment n r × (Fin n → Fin r → ℝ)) (k : Fin n) :
    outerWeightMatrixEnvironmentFrozenHiddenTaylorCosineFeatureL2 n r M ea.1 ea.2 k =
      parametricL2Icc
        (fun eat :
          (OuterWeightMatrixEnvironment n r × (Fin n → Fin r → ℝ)) ×
            (Set.Icc (-1 : ℝ) 1) ↦
          outerWeightMatrixEnvironmentFrozenHiddenTaylorCosineFeature n r M
            eat.1.1 eat.1.2 k eat.2)
        (continuous_uncurry_outerWeightMatrixEnvironmentFrozenHiddenTaylorCosineFeature_onIcc k)
        ea := by
  rw [Lp.ext_iff]
  filter_upwards [
    outerWeightMatrixEnvironmentFrozenHiddenTaylorCosineFeatureL2_coeFn_ae n r M ea.1 ea.2 k,
    parametricL2Icc_coeFn_ae_eq_of_eq_on_sourceIcc
      (fun eat :
        (OuterWeightMatrixEnvironment n r × (Fin n → Fin r → ℝ)) ×
          (Set.Icc (-1 : ℝ) 1) ↦
        outerWeightMatrixEnvironmentFrozenHiddenTaylorCosineFeature n r M
          eat.1.1 eat.1.2 k eat.2)
      (continuous_uncurry_outerWeightMatrixEnvironmentFrozenHiddenTaylorCosineFeature_onIcc k)
      (fun ea t ↦
        outerWeightMatrixEnvironmentFrozenHiddenTaylorCosineFeature n r M ea.1 ea.2 k t)
      (by intro p t ht; rfl) ea] with x hfeature hlift
  rw [hfeature, hlift]

/-- A frozen hidden-Taylor cosine row varies continuously in the exposed
environment and outer matrix as a normalized-source `L²` vector. -/
theorem continuous_outerWeightMatrixEnvironmentFrozenHiddenTaylorCosineFeatureL2
    {n r M : ℕ} (k : Fin n) :
    Continuous (fun ea : OuterWeightMatrixEnvironment n r × (Fin n → Fin r → ℝ) ↦
      outerWeightMatrixEnvironmentFrozenHiddenTaylorCosineFeatureL2 n r M ea.1 ea.2 k) := by
  have heq : (fun ea : OuterWeightMatrixEnvironment n r × (Fin n → Fin r → ℝ) ↦
      outerWeightMatrixEnvironmentFrozenHiddenTaylorCosineFeatureL2 n r M ea.1 ea.2 k) =
      parametricL2Icc
        (fun eat :
          (OuterWeightMatrixEnvironment n r × (Fin n → Fin r → ℝ)) ×
            (Set.Icc (-1 : ℝ) 1) ↦
          outerWeightMatrixEnvironmentFrozenHiddenTaylorCosineFeature n r M
            eat.1.1 eat.1.2 k eat.2)
        (continuous_uncurry_outerWeightMatrixEnvironmentFrozenHiddenTaylorCosineFeature_onIcc
          k) := by
    funext ea
    exact outerWeightMatrixEnvironmentFrozenHiddenTaylorCosineFeatureL2_eq_parametricL2Icc ea k
  rw [heq]
  exact continuous_parametricL2Icc _
    (continuous_uncurry_outerWeightMatrixEnvironmentFrozenHiddenTaylorCosineFeature_onIcc k)

/-- A frozen cosine row is continuous in a complete non-amplitude environment
as a normalized-source `L²` vector. -/
theorem continuous_frozenHiddenTaylorConditionalCosineFeatureL2
    {n r M : ℕ} (k : Fin n) :
    Continuous (fun e : NonAmplitudeEnvironment n r ↦
      outerWeightMatrixEnvironmentFrozenHiddenTaylorCosineFeatureL2 n r M
        (outerWeightMatrixEnvironmentTuple n r (nonAmplitudeEnvironmentLift n r e))
        (initializationOuterWeightMatrix n r (nonAmplitudeEnvironmentLift n r e)) k) := by
  change Continuous ((fun ea : OuterWeightMatrixEnvironment n r × (Fin n → Fin r → ℝ) ↦
    outerWeightMatrixEnvironmentFrozenHiddenTaylorCosineFeatureL2 n r M ea.1 ea.2 k) ∘
    fun e ↦ (outerWeightMatrixEnvironmentTuple n r (nonAmplitudeEnvironmentLift n r e),
      initializationOuterWeightMatrix n r (nonAmplitudeEnvironmentLift n r e)))
  exact (continuous_outerWeightMatrixEnvironmentFrozenHiddenTaylorCosineFeatureL2
    (n := n) (r := r) (M := M) k).comp (continuous_nonAmplitudeEnvironmentOuterWeightData n r)

end

end MMNNTrain
