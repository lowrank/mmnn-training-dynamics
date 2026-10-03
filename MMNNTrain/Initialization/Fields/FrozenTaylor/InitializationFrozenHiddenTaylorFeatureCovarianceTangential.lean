import MMNNTrain.Initialization.Fields.FrozenTaylor.InitializationFrozenHiddenTaylorConditionalSineCovariance
import MMNNTrain.Initialization.Fields.FrozenTaylor.InitializationFrozenHiddenTaylorConditionalSineCosineFactorization
import MMNNTrain.Initialization.Fields.FrozenTaylor.InitializationFrozenHiddenTaylorCoefficientTangential
import MMNNTrain.Initialization.Fields.FrozenTaylor.InitializationFrozenHiddenTaylorCosineL2Continuity
import MMNNTrain.Initialization.Fields.FrozenTaylor.InitializationFrozenHiddenTaylorPhaseContinuity
import MMNNTrain.Model.Analysis.ParametricL2Icc

/-!
Tangential invariance of the literal frozen sine and cosine covariances.

The frozen hidden-Taylor phase is unchanged when each outer row is replaced by
its hidden-Taylor projection.  This module lifts that exact pointwise fact to
the literal unweighted `L²` sine and cosine covariances.  Consequently, the
conditional covariances used by the finite-margin route factor through the
same projected outer matrix which has the existing Gaussian law.  No
finite-sample convergence, covariance square-root factorization, or margin is
asserted here.
-/

namespace MMNNTrain

open MeasureTheory

noncomputable section

/-- A literal frozen sine row has a normalized-source `L²` representative. -/
theorem outerWeightMatrixEnvironmentFrozenHiddenTaylorSineFeature_memLpTwo
    (n r M : ℕ) (e : OuterWeightMatrixEnvironment n r) (A : Fin n → Fin r → ℝ)
    (k : Fin n) :
    MemLp (outerWeightMatrixEnvironmentFrozenHiddenTaylorSineFeature n r M e A k) 2
      normalizedIntervalMeasure := by
  have hcontinuous : Continuous
      (outerWeightMatrixEnvironmentFrozenHiddenTaylorSineFeature n r M e A k) :=
    continuous_outerWeightMatrixEnvironmentFrozenHiddenTaylorSineFeature n r M e A k
  rw [memLp_two_iff_integrable_sq hcontinuous.aestronglyMeasurable]
  rw [normalizedIntervalMeasure]
  exact (hcontinuous.pow 2).integrableOn_Icc.smul_measure (by norm_num)

/-- The literal normalized-source `L²` realization of a frozen sine row. -/
def outerWeightMatrixEnvironmentFrozenHiddenTaylorSineFeatureL2 (n r M : ℕ)
    (e : OuterWeightMatrixEnvironment n r) (A : Fin n → Fin r → ℝ) (k : Fin n) :
    Lp ℝ 2 normalizedIntervalMeasure :=
  (outerWeightMatrixEnvironmentFrozenHiddenTaylorSineFeature_memLpTwo n r M e A k).toLp
    (outerWeightMatrixEnvironmentFrozenHiddenTaylorSineFeature n r M e A k)

/-- The literal sine-row representative has its defining value almost everywhere. -/
theorem outerWeightMatrixEnvironmentFrozenHiddenTaylorSineFeatureL2_coeFn_ae
    (n r M : ℕ) (e : OuterWeightMatrixEnvironment n r) (A : Fin n → Fin r → ℝ)
    (k : Fin n) :
    outerWeightMatrixEnvironmentFrozenHiddenTaylorSineFeatureL2 n r M e A k =ᵐ[
      normalizedIntervalMeasure]
      outerWeightMatrixEnvironmentFrozenHiddenTaylorSineFeature n r M e A k :=
  (outerWeightMatrixEnvironmentFrozenHiddenTaylorSineFeature_memLpTwo n r M e A k).coeFn_toLp

private theorem continuous_uncurry_outerWeightMatrixEnvironmentFrozenHiddenTaylorSineFeature_onIcc
    {n r M : ℕ} (k : Fin n) :
    Continuous (fun eat :
      (OuterWeightMatrixEnvironment n r × (Fin n → Fin r → ℝ)) ×
        Set.Icc (-1 : ℝ) 1 ↦
      outerWeightMatrixEnvironmentFrozenHiddenTaylorSineFeature n r M
        eat.1.1 eat.1.2 k eat.2) :=
  by
    have hF := continuous_uncurry_outerWeightMatrixEnvironmentFrozenHiddenTaylorSineFeature n r M k
    have hmap : Continuous (fun eat :
        (OuterWeightMatrixEnvironment n r × (Fin n → Fin r → ℝ)) ×
          Set.Icc (-1 : ℝ) 1 ↦ (eat.1, eat.2.1)) :=
      continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)
    convert hF.comp hmap using 1
    funext eat
    rfl

private theorem outerWeightMatrixEnvironmentFrozenHiddenTaylorSineFeatureL2_eq_parametricL2Icc
    {n r M : ℕ} (ea : OuterWeightMatrixEnvironment n r × (Fin n → Fin r → ℝ)) (k : Fin n) :
    outerWeightMatrixEnvironmentFrozenHiddenTaylorSineFeatureL2 n r M ea.1 ea.2 k =
      parametricL2Icc
        (fun eat :
          (OuterWeightMatrixEnvironment n r × (Fin n → Fin r → ℝ)) ×
            Set.Icc (-1 : ℝ) 1 ↦
          outerWeightMatrixEnvironmentFrozenHiddenTaylorSineFeature n r M
            eat.1.1 eat.1.2 k eat.2)
        (continuous_uncurry_outerWeightMatrixEnvironmentFrozenHiddenTaylorSineFeature_onIcc k)
        ea := by
  rw [Lp.ext_iff]
  filter_upwards [
    outerWeightMatrixEnvironmentFrozenHiddenTaylorSineFeatureL2_coeFn_ae n r M ea.1 ea.2 k,
    parametricL2Icc_coeFn_ae_eq_of_eq_on_sourceIcc
      (fun eat :
        (OuterWeightMatrixEnvironment n r × (Fin n → Fin r → ℝ)) ×
          Set.Icc (-1 : ℝ) 1 ↦
        outerWeightMatrixEnvironmentFrozenHiddenTaylorSineFeature n r M
          eat.1.1 eat.1.2 k eat.2)
      (continuous_uncurry_outerWeightMatrixEnvironmentFrozenHiddenTaylorSineFeature_onIcc k)
      (fun ea t ↦ outerWeightMatrixEnvironmentFrozenHiddenTaylorSineFeature n r M ea.1 ea.2 k t)
      (by intro _ _ _; rfl) ea] with x hsine hlift
  rw [hsine, hlift]

/-- A literal frozen sine row varies continuously in the exposed environment
and outer matrix as a normalized-source `L²` vector. -/
theorem continuous_outerWeightMatrixEnvironmentFrozenHiddenTaylorSineFeatureL2
    {n r M : ℕ} (k : Fin n) :
    Continuous (fun ea : OuterWeightMatrixEnvironment n r × (Fin n → Fin r → ℝ) ↦
      outerWeightMatrixEnvironmentFrozenHiddenTaylorSineFeatureL2 n r M ea.1 ea.2 k) := by
  have heq : (fun ea : OuterWeightMatrixEnvironment n r × (Fin n → Fin r → ℝ) ↦
      outerWeightMatrixEnvironmentFrozenHiddenTaylorSineFeatureL2 n r M ea.1 ea.2 k) =
      parametricL2Icc
        (fun eat :
          (OuterWeightMatrixEnvironment n r × (Fin n → Fin r → ℝ)) ×
            Set.Icc (-1 : ℝ) 1 ↦
          outerWeightMatrixEnvironmentFrozenHiddenTaylorSineFeature n r M
            eat.1.1 eat.1.2 k eat.2)
        (continuous_uncurry_outerWeightMatrixEnvironmentFrozenHiddenTaylorSineFeature_onIcc
          k) := by
    funext ea
    exact outerWeightMatrixEnvironmentFrozenHiddenTaylorSineFeatureL2_eq_parametricL2Icc ea k
  rw [heq]
  exact continuous_parametricL2Icc _
    (continuous_uncurry_outerWeightMatrixEnvironmentFrozenHiddenTaylorSineFeature_onIcc k)

/-- Projecting every outer row onto the hidden-Taylor subspace does not change
the literal sine row in `L²`. -/
theorem outerWeightMatrixEnvironmentFrozenHiddenTaylorSineFeatureL2_tangential_eq
    (n r M : ℕ) (e : OuterWeightMatrixEnvironment n r) (A : Fin n → Fin r → ℝ)
    (k : Fin n) :
    outerWeightMatrixEnvironmentFrozenHiddenTaylorSineFeatureL2 n r M e
      (fun l ↦ (outerWeightMatrixEnvironmentHiddenTaylorProjectionMatrix n r M e).mulVec
        (A l)) k =
      outerWeightMatrixEnvironmentFrozenHiddenTaylorSineFeatureL2 n r M e A k := by
  apply Lp.ext
  filter_upwards [
    outerWeightMatrixEnvironmentFrozenHiddenTaylorSineFeatureL2_coeFn_ae n r M e
      (fun l ↦ (outerWeightMatrixEnvironmentHiddenTaylorProjectionMatrix n r M e).mulVec
        (A l)) k,
    outerWeightMatrixEnvironmentFrozenHiddenTaylorSineFeatureL2_coeFn_ae n r M e A k] with
      x hprojected hfull
  rw [hprojected, hfull]
  exact outerWeightMatrixEnvironmentFrozenHiddenTaylorSineFeature_tangential_eq n r M e A k x

/-- Projecting every outer row onto the hidden-Taylor subspace does not change
the literal cosine row in `L²`. -/
theorem outerWeightMatrixEnvironmentFrozenHiddenTaylorCosineFeatureL2_tangential_eq
    (n r M : ℕ) (e : OuterWeightMatrixEnvironment n r) (A : Fin n → Fin r → ℝ)
    (k : Fin n) :
    outerWeightMatrixEnvironmentFrozenHiddenTaylorCosineFeatureL2 n r M e
      (fun l ↦ (outerWeightMatrixEnvironmentHiddenTaylorProjectionMatrix n r M e).mulVec
        (A l)) k =
      outerWeightMatrixEnvironmentFrozenHiddenTaylorCosineFeatureL2 n r M e A k := by
  apply Lp.ext
  filter_upwards [
    outerWeightMatrixEnvironmentFrozenHiddenTaylorCosineFeatureL2_coeFn_ae n r M e
      (fun l ↦ (outerWeightMatrixEnvironmentHiddenTaylorProjectionMatrix n r M e).mulVec
        (A l)) k,
    outerWeightMatrixEnvironmentFrozenHiddenTaylorCosineFeatureL2_coeFn_ae n r M e A k] with
      x hprojected hfull
  rw [hprojected, hfull]
  exact outerWeightMatrixEnvironmentFrozenHiddenTaylorCosineFeature_tangential_eq n r M e A k x

/-- A literal frozen sine row multiplied by a fixed continuous section. -/
def outerWeightMatrixEnvironmentFrozenHiddenTaylorSineSection (n r M : ℕ)
    (e : OuterWeightMatrixEnvironment n r) (A : Fin n → Fin r → ℝ)
    (v : ℝ → ℝ) (k : Fin n) : ℝ → ℝ :=
  fun x ↦ outerWeightMatrixEnvironmentFrozenHiddenTaylorSineFeature n r M e A k x * v x

/-- A continuous section keeps a literal frozen sine section continuous. -/
theorem continuous_outerWeightMatrixEnvironmentFrozenHiddenTaylorSineSection
    (n r M : ℕ) (e : OuterWeightMatrixEnvironment n r) (A : Fin n → Fin r → ℝ)
    (v : ℝ → ℝ) (hv : Continuous v) (k : Fin n) :
    Continuous (outerWeightMatrixEnvironmentFrozenHiddenTaylorSineSection n r M e A v k) := by
  unfold outerWeightMatrixEnvironmentFrozenHiddenTaylorSineSection
  exact (continuous_outerWeightMatrixEnvironmentFrozenHiddenTaylorSineFeature n r M e A k).mul hv

/-- A literal frozen sine section has a normalized-source `L²` representative. -/
theorem outerWeightMatrixEnvironmentFrozenHiddenTaylorSineSection_memLpTwo
    (n r M : ℕ) (e : OuterWeightMatrixEnvironment n r) (A : Fin n → Fin r → ℝ)
    (v : ℝ → ℝ) (hv : Continuous v) (k : Fin n) :
    MemLp (outerWeightMatrixEnvironmentFrozenHiddenTaylorSineSection n r M e A v k) 2
      normalizedIntervalMeasure := by
  have hcontinuous : Continuous
      (outerWeightMatrixEnvironmentFrozenHiddenTaylorSineSection n r M e A v k) :=
    continuous_outerWeightMatrixEnvironmentFrozenHiddenTaylorSineSection n r M e A v hv k
  rw [memLp_two_iff_integrable_sq hcontinuous.aestronglyMeasurable]
  rw [normalizedIntervalMeasure]
  exact (hcontinuous.pow 2).integrableOn_Icc.smul_measure (by norm_num)

/-- The normalized-source `L²` realization of a literal frozen sine section. -/
def outerWeightMatrixEnvironmentFrozenHiddenTaylorSineSectionL2 (n r M : ℕ)
    (e : OuterWeightMatrixEnvironment n r) (A : Fin n → Fin r → ℝ)
    (v : ℝ → ℝ) (hv : Continuous v) (k : Fin n) : Lp ℝ 2 normalizedIntervalMeasure :=
  (outerWeightMatrixEnvironmentFrozenHiddenTaylorSineSection_memLpTwo n r M e A v hv k).toLp
    (outerWeightMatrixEnvironmentFrozenHiddenTaylorSineSection n r M e A v k)

/-- The literal sine-section representative has its defining value almost everywhere. -/
theorem outerWeightMatrixEnvironmentFrozenHiddenTaylorSineSectionL2_coeFn_ae
    (n r M : ℕ) (e : OuterWeightMatrixEnvironment n r) (A : Fin n → Fin r → ℝ)
    (v : ℝ → ℝ) (hv : Continuous v) (k : Fin n) :
    outerWeightMatrixEnvironmentFrozenHiddenTaylorSineSectionL2 n r M e A v hv k =ᵐ[
      normalizedIntervalMeasure]
      outerWeightMatrixEnvironmentFrozenHiddenTaylorSineSection n r M e A v k :=
  (outerWeightMatrixEnvironmentFrozenHiddenTaylorSineSection_memLpTwo n r M e A v hv k).coeFn_toLp

private theorem continuous_uncurry_outerWeightMatrixEnvironmentFrozenHiddenTaylorSineSection_onIcc
    {n r M : ℕ} (v : ℝ → ℝ) (hv : Continuous v) (k : Fin n) :
    Continuous (fun eat :
      (OuterWeightMatrixEnvironment n r × (Fin n → Fin r → ℝ)) ×
        Set.Icc (-1 : ℝ) 1 ↦
      outerWeightMatrixEnvironmentFrozenHiddenTaylorSineSection n r M
        eat.1.1 eat.1.2 v k eat.2) := by
  unfold outerWeightMatrixEnvironmentFrozenHiddenTaylorSineSection
  exact (continuous_uncurry_outerWeightMatrixEnvironmentFrozenHiddenTaylorSineFeature_onIcc k).mul
    (hv.comp (continuous_subtype_val.comp continuous_snd))

private theorem outerWeightMatrixEnvironmentFrozenHiddenTaylorSineSectionL2_eq_parametricL2Icc
    {n r M : ℕ} (ea : OuterWeightMatrixEnvironment n r × (Fin n → Fin r → ℝ))
    (v : ℝ → ℝ) (hv : Continuous v) (k : Fin n) :
    outerWeightMatrixEnvironmentFrozenHiddenTaylorSineSectionL2 n r M ea.1 ea.2 v hv k =
      parametricL2Icc
        (fun eat :
          (OuterWeightMatrixEnvironment n r × (Fin n → Fin r → ℝ)) ×
            Set.Icc (-1 : ℝ) 1 ↦
          outerWeightMatrixEnvironmentFrozenHiddenTaylorSineSection n r M
            eat.1.1 eat.1.2 v k eat.2)
        (continuous_uncurry_outerWeightMatrixEnvironmentFrozenHiddenTaylorSineSection_onIcc
          v hv k) ea := by
  rw [Lp.ext_iff]
  filter_upwards [
    outerWeightMatrixEnvironmentFrozenHiddenTaylorSineSectionL2_coeFn_ae n r M ea.1 ea.2 v hv k,
    parametricL2Icc_coeFn_ae_eq_of_eq_on_sourceIcc
      (fun eat :
        (OuterWeightMatrixEnvironment n r × (Fin n → Fin r → ℝ)) ×
          Set.Icc (-1 : ℝ) 1 ↦
        outerWeightMatrixEnvironmentFrozenHiddenTaylorSineSection n r M
          eat.1.1 eat.1.2 v k eat.2)
      (continuous_uncurry_outerWeightMatrixEnvironmentFrozenHiddenTaylorSineSection_onIcc v hv k)
      (fun ea t ↦ outerWeightMatrixEnvironmentFrozenHiddenTaylorSineSection n r M ea.1 ea.2 v k t)
      (by intro _ _ _; rfl) ea] with x hsection hlift
  rw [hsection, hlift]

/-- A literal frozen sine section varies continuously in the exposed
environment and outer matrix as a normalized-source `L²` vector. -/
theorem continuous_outerWeightMatrixEnvironmentFrozenHiddenTaylorSineSectionL2
    {n r M : ℕ} (v : ℝ → ℝ) (hv : Continuous v) (k : Fin n) :
    Continuous (fun ea : OuterWeightMatrixEnvironment n r × (Fin n → Fin r → ℝ) ↦
      outerWeightMatrixEnvironmentFrozenHiddenTaylorSineSectionL2 n r M ea.1 ea.2 v hv k) := by
  have heq : (fun ea : OuterWeightMatrixEnvironment n r × (Fin n → Fin r → ℝ) ↦
      outerWeightMatrixEnvironmentFrozenHiddenTaylorSineSectionL2 n r M ea.1 ea.2 v hv k) =
      parametricL2Icc
        (fun eat :
          (OuterWeightMatrixEnvironment n r × (Fin n → Fin r → ℝ)) ×
            Set.Icc (-1 : ℝ) 1 ↦
          outerWeightMatrixEnvironmentFrozenHiddenTaylorSineSection n r M
            eat.1.1 eat.1.2 v k eat.2)
        (continuous_uncurry_outerWeightMatrixEnvironmentFrozenHiddenTaylorSineSection_onIcc
          v hv k) := by
    funext ea
    exact outerWeightMatrixEnvironmentFrozenHiddenTaylorSineSectionL2_eq_parametricL2Icc ea v hv k
  rw [heq]
  exact continuous_parametricL2Icc _
    (continuous_uncurry_outerWeightMatrixEnvironmentFrozenHiddenTaylorSineSection_onIcc v hv k)

/-- Projecting every outer row onto the hidden-Taylor subspace does not change
a literal sine section in `L²`. -/
theorem outerWeightMatrixEnvironmentFrozenHiddenTaylorSineSectionL2_tangential_eq
    (n r M : ℕ) (e : OuterWeightMatrixEnvironment n r) (A : Fin n → Fin r → ℝ)
    (v : ℝ → ℝ) (hv : Continuous v) (k : Fin n) :
    outerWeightMatrixEnvironmentFrozenHiddenTaylorSineSectionL2 n r M e
      (fun l ↦ (outerWeightMatrixEnvironmentHiddenTaylorProjectionMatrix n r M e).mulVec
        (A l)) v hv k =
      outerWeightMatrixEnvironmentFrozenHiddenTaylorSineSectionL2 n r M e A v hv k := by
  apply Lp.ext
  filter_upwards [
    outerWeightMatrixEnvironmentFrozenHiddenTaylorSineSectionL2_coeFn_ae n r M e
      (fun l ↦ (outerWeightMatrixEnvironmentHiddenTaylorProjectionMatrix n r M e).mulVec
        (A l)) v hv k,
    outerWeightMatrixEnvironmentFrozenHiddenTaylorSineSectionL2_coeFn_ae n r M e A v hv k] with
      x hprojected hfull
  rw [hprojected, hfull]
  unfold outerWeightMatrixEnvironmentFrozenHiddenTaylorSineSection
  rw [outerWeightMatrixEnvironmentFrozenHiddenTaylorSineFeature_tangential_eq]

/-- The literal finite sine--cosine interaction matrix behind the
all-cosine residual analysis map. -/
def outerWeightMatrixEnvironmentFrozenHiddenTaylorSineCosineInteractionMatrix
    {n r M : ℕ} (e : OuterWeightMatrixEnvironment n r) (A : Fin n → Fin r → ℝ)
    (v : ℝ → ℝ) (hv : Continuous v) : Matrix (Fin n) (Fin n) ℝ :=
  fun i k ↦ Real.sqrt (1 / 3 : ℝ) * (n : ℝ)⁻¹ *
    inner ℝ
      (outerWeightMatrixEnvironmentFrozenHiddenTaylorCosineFeatureL2 n r M e A i)
      (outerWeightMatrixEnvironmentFrozenHiddenTaylorSineSectionL2 n r M e A v hv k)

/-- The literal finite sine--cosine interaction matrix is continuous in the
exposed environment and outer matrix. -/
theorem continuous_outerWeightMatrixEnvironmentFrozenHiddenTaylorSineCosineInteractionMatrix
    {n r M : ℕ} (v : ℝ → ℝ) (hv : Continuous v) :
    Continuous (fun ea : OuterWeightMatrixEnvironment n r × (Fin n → Fin r → ℝ) ↦
      outerWeightMatrixEnvironmentFrozenHiddenTaylorSineCosineInteractionMatrix
        (M := M) ea.1 ea.2 v hv) :=
  continuous_matrix fun i k ↦ by
    unfold outerWeightMatrixEnvironmentFrozenHiddenTaylorSineCosineInteractionMatrix
    exact ((continuous_const.mul continuous_const).mul
      ((continuous_outerWeightMatrixEnvironmentFrozenHiddenTaylorCosineFeatureL2
        (n := n) (r := r) (M := M) i).inner
        (continuous_outerWeightMatrixEnvironmentFrozenHiddenTaylorSineSectionL2
          (n := n) (r := r) (M := M) v hv k)))

/-- The literal finite sine--cosine interaction matrix is Borel measurable in
the exposed environment and outer matrix. -/
theorem measurable_outerWeightMatrixEnvironmentFrozenHiddenTaylorSineCosineInteractionMatrix
    {n r M : ℕ} (v : ℝ → ℝ) (hv : Continuous v) :
    Measurable (fun ea : OuterWeightMatrixEnvironment n r × (Fin n → Fin r → ℝ) ↦
      outerWeightMatrixEnvironmentFrozenHiddenTaylorSineCosineInteractionMatrix
        (M := M) ea.1 ea.2 v hv) :=
  (continuous_outerWeightMatrixEnvironmentFrozenHiddenTaylorSineCosineInteractionMatrix
    (n := n) (r := r) (M := M) v hv).measurable

/-- The literal finite sine--cosine interaction matrix depends only on the
hidden-Taylor projected outer matrix. -/
theorem outerWeightMatrixEnvironmentFrozenHiddenTaylorSineCosineInteractionMatrix_tangential_eq
    {n r M : ℕ} (e : OuterWeightMatrixEnvironment n r) (A : Fin n → Fin r → ℝ)
    (v : ℝ → ℝ) (hv : Continuous v) :
    outerWeightMatrixEnvironmentFrozenHiddenTaylorSineCosineInteractionMatrix (M := M) e
      (fun l ↦ (outerWeightMatrixEnvironmentHiddenTaylorProjectionMatrix n r M e).mulVec
        (A l)) v hv =
    outerWeightMatrixEnvironmentFrozenHiddenTaylorSineCosineInteractionMatrix (M := M) e A v hv := by
  ext i k
  unfold outerWeightMatrixEnvironmentFrozenHiddenTaylorSineCosineInteractionMatrix
  rw [outerWeightMatrixEnvironmentFrozenHiddenTaylorCosineFeatureL2_tangential_eq,
    outerWeightMatrixEnvironmentFrozenHiddenTaylorSineSectionL2_tangential_eq]

/-- The existing conditional all-cosine analysis matrix is exactly the
literal sine--cosine interaction matrix at its exposed outer data. -/
theorem frozenHiddenTaylorConditionalAllCosineResidualAnalysisMatrix_eq_outerWeightMatrixEnvironment
    {n r M : ℕ} (e : NonAmplitudeEnvironment n r) (v : ℝ → ℝ) (hv : Continuous v) :
    frozenHiddenTaylorConditionalAllCosineResidualAnalysisMatrix
      (n := n) (r := r) (M := M) e v hv =
      outerWeightMatrixEnvironmentFrozenHiddenTaylorSineCosineInteractionMatrix (M := M)
        (outerWeightMatrixEnvironmentTuple n r (nonAmplitudeEnvironmentLift n r e))
        (initializationOuterWeightMatrix n r (nonAmplitudeEnvironmentLift n r e)) v hv := by
  ext i k
  have hsection :
      frozenHiddenTaylorConditionalSineSectionL2 n r M e v hv k =
        outerWeightMatrixEnvironmentFrozenHiddenTaylorSineSectionL2 n r M
          (outerWeightMatrixEnvironmentTuple n r (nonAmplitudeEnvironmentLift n r e))
          (initializationOuterWeightMatrix n r (nonAmplitudeEnvironmentLift n r e)) v hv k := by
    rfl
  have hinteraction :
      frozenHiddenTaylorConditionalCoefficientInteraction n r M e v k i =
        inner ℝ
          (outerWeightMatrixEnvironmentFrozenHiddenTaylorCosineFeatureL2 n r M
            (outerWeightMatrixEnvironmentTuple n r (nonAmplitudeEnvironmentLift n r e))
            (initializationOuterWeightMatrix n r (nonAmplitudeEnvironmentLift n r e)) i)
          (frozenHiddenTaylorConditionalSineSectionL2 n r M e v hv k) := by
    calc
      frozenHiddenTaylorConditionalCoefficientInteraction n r M e v k i =
          inner ℝ (frozenHiddenTaylorConditionalSineSectionL2 n r M e v hv k)
            (outerWeightMatrixEnvironmentFrozenHiddenTaylorCosineFeatureL2 n r M
              (outerWeightMatrixEnvironmentTuple n r (nonAmplitudeEnvironmentLift n r e))
              (initializationOuterWeightMatrix n r (nonAmplitudeEnvironmentLift n r e)) i) :=
        frozenHiddenTaylorConditionalCoefficientInteraction_eq_inner n r M e v hv k i
      _ = _ := real_inner_comm _ _
  rw [hsection] at hinteraction
  unfold outerWeightMatrixEnvironmentFrozenHiddenTaylorSineCosineInteractionMatrix
  rw [frozenHiddenTaylorConditionalAllCosineResidualAnalysisMatrix_apply_eq_interaction,
    hinteraction]

/-- The whole conditional all-cosine analysis matrix factors through the
hidden-Taylor tangential outer matrix. -/
theorem frozenHiddenTaylorConditionalAllCosineResidualAnalysisMatrix_eq_tangential
    {n r M : ℕ} (e : NonAmplitudeEnvironment n r) (v : ℝ → ℝ) (hv : Continuous v) :
    frozenHiddenTaylorConditionalAllCosineResidualAnalysisMatrix
      (n := n) (r := r) (M := M) e v hv =
      outerWeightMatrixEnvironmentFrozenHiddenTaylorSineCosineInteractionMatrix (M := M)
        (outerWeightMatrixEnvironmentTuple n r (nonAmplitudeEnvironmentLift n r e))
        (fun l ↦ (outerWeightMatrixEnvironmentHiddenTaylorProjectionMatrix n r M
          (outerWeightMatrixEnvironmentTuple n r (nonAmplitudeEnvironmentLift n r e))).mulVec
          (initializationOuterWeightMatrix n r (nonAmplitudeEnvironmentLift n r e) l)) v hv := by
  rw [frozenHiddenTaylorConditionalAllCosineResidualAnalysisMatrix_eq_outerWeightMatrixEnvironment]
  symm
  exact outerWeightMatrixEnvironmentFrozenHiddenTaylorSineCosineInteractionMatrix_tangential_eq
    (M := M) (outerWeightMatrixEnvironmentTuple n r (nonAmplitudeEnvironmentLift n r e))
    (initializationOuterWeightMatrix n r (nonAmplitudeEnvironmentLift n r e)) v hv

/-- The literal unweighted empirical covariance of the frozen sine rows. -/
def outerWeightMatrixEnvironmentFrozenHiddenTaylorSineCovariance (n r M : ℕ)
    (e : OuterWeightMatrixEnvironment n r) (A : Fin n → Fin r → ℝ) :
    Lp ℝ 2 normalizedIntervalMeasure →L[ℝ] Lp ℝ 2 normalizedIntervalMeasure :=
  (n : ℝ)⁻¹ • finiteRankL2EnergyOperator normalizedIntervalMeasure
    (outerWeightMatrixEnvironmentFrozenHiddenTaylorSineFeatureL2 n r M e A)

/-- The literal unweighted empirical covariance of the frozen cosine rows. -/
def outerWeightMatrixEnvironmentFrozenHiddenTaylorCosineCovariance (n r M : ℕ)
    (e : OuterWeightMatrixEnvironment n r) (A : Fin n → Fin r → ℝ) :
    Lp ℝ 2 normalizedIntervalMeasure →L[ℝ] Lp ℝ 2 normalizedIntervalMeasure :=
  (n : ℝ)⁻¹ • finiteRankL2EnergyOperator normalizedIntervalMeasure
    (outerWeightMatrixEnvironmentFrozenHiddenTaylorCosineFeatureL2 n r M e A)

/-- A rowwise `L²` comparison transfers directly to the literal frozen sine
covariance in operator norm.  The displayed sum is deliberately left exact,
so a later probabilistic row approximation can choose its own aggregation. -/
theorem norm_outerWeightMatrixEnvironmentFrozenHiddenTaylorSineCovariance_sub_le
    {n r M : ℕ} (e : OuterWeightMatrixEnvironment n r)
    (A A' : Fin n → Fin r → ℝ) :
    ‖outerWeightMatrixEnvironmentFrozenHiddenTaylorSineCovariance n r M e A -
        outerWeightMatrixEnvironmentFrozenHiddenTaylorSineCovariance n r M e A'‖ ≤
      |(n : ℝ)⁻¹| * ∑ k,
        (‖outerWeightMatrixEnvironmentFrozenHiddenTaylorSineFeatureL2 n r M e A k‖ +
          ‖outerWeightMatrixEnvironmentFrozenHiddenTaylorSineFeatureL2 n r M e A' k‖) *
          ‖outerWeightMatrixEnvironmentFrozenHiddenTaylorSineFeatureL2 n r M e A k -
            outerWeightMatrixEnvironmentFrozenHiddenTaylorSineFeatureL2 n r M e A' k‖ := by
  rw [outerWeightMatrixEnvironmentFrozenHiddenTaylorSineCovariance,
    outerWeightMatrixEnvironmentFrozenHiddenTaylorSineCovariance, ← smul_sub,
    norm_smul, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left
    (norm_finiteRankL2EnergyOperator_sub_le normalizedIntervalMeasure _ _)
    (abs_nonneg _)

/-- A rowwise `L²` comparison transfers directly to the literal frozen cosine
covariance in operator norm, with the same exact rank-one perturbation sum. -/
theorem norm_outerWeightMatrixEnvironmentFrozenHiddenTaylorCosineCovariance_sub_le
    {n r M : ℕ} (e : OuterWeightMatrixEnvironment n r)
    (A A' : Fin n → Fin r → ℝ) :
    ‖outerWeightMatrixEnvironmentFrozenHiddenTaylorCosineCovariance n r M e A -
        outerWeightMatrixEnvironmentFrozenHiddenTaylorCosineCovariance n r M e A'‖ ≤
      |(n : ℝ)⁻¹| * ∑ k,
        (‖outerWeightMatrixEnvironmentFrozenHiddenTaylorCosineFeatureL2 n r M e A k‖ +
          ‖outerWeightMatrixEnvironmentFrozenHiddenTaylorCosineFeatureL2 n r M e A' k‖) *
          ‖outerWeightMatrixEnvironmentFrozenHiddenTaylorCosineFeatureL2 n r M e A k -
            outerWeightMatrixEnvironmentFrozenHiddenTaylorCosineFeatureL2 n r M e A' k‖ := by
  rw [outerWeightMatrixEnvironmentFrozenHiddenTaylorCosineCovariance,
    outerWeightMatrixEnvironmentFrozenHiddenTaylorCosineCovariance, ← smul_sub,
    norm_smul, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left
    (norm_finiteRankL2EnergyOperator_sub_le normalizedIntervalMeasure _ _)
    (abs_nonneg _)

/-- The literal sine covariance depends only on the hidden-Taylor projected
outer matrix. -/
theorem outerWeightMatrixEnvironmentFrozenHiddenTaylorSineCovariance_tangential_eq
    (n r M : ℕ) (e : OuterWeightMatrixEnvironment n r) (A : Fin n → Fin r → ℝ) :
    outerWeightMatrixEnvironmentFrozenHiddenTaylorSineCovariance n r M e
      (fun l ↦ (outerWeightMatrixEnvironmentHiddenTaylorProjectionMatrix n r M e).mulVec
        (A l)) =
      outerWeightMatrixEnvironmentFrozenHiddenTaylorSineCovariance n r M e A := by
  have hfeatures :
      outerWeightMatrixEnvironmentFrozenHiddenTaylorSineFeatureL2 n r M e
        (fun l ↦ (outerWeightMatrixEnvironmentHiddenTaylorProjectionMatrix n r M e).mulVec
          (A l)) =
        outerWeightMatrixEnvironmentFrozenHiddenTaylorSineFeatureL2 n r M e A := by
    funext k
    exact outerWeightMatrixEnvironmentFrozenHiddenTaylorSineFeatureL2_tangential_eq n r M e A k
  unfold outerWeightMatrixEnvironmentFrozenHiddenTaylorSineCovariance
  rw [hfeatures]

/-- The literal cosine covariance depends only on the hidden-Taylor projected
outer matrix. -/
theorem outerWeightMatrixEnvironmentFrozenHiddenTaylorCosineCovariance_tangential_eq
    (n r M : ℕ) (e : OuterWeightMatrixEnvironment n r) (A : Fin n → Fin r → ℝ) :
    outerWeightMatrixEnvironmentFrozenHiddenTaylorCosineCovariance n r M e
      (fun l ↦ (outerWeightMatrixEnvironmentHiddenTaylorProjectionMatrix n r M e).mulVec
        (A l)) =
      outerWeightMatrixEnvironmentFrozenHiddenTaylorCosineCovariance n r M e A := by
  have hfeatures :
      outerWeightMatrixEnvironmentFrozenHiddenTaylorCosineFeatureL2 n r M e
        (fun l ↦ (outerWeightMatrixEnvironmentHiddenTaylorProjectionMatrix n r M e).mulVec
          (A l)) =
        outerWeightMatrixEnvironmentFrozenHiddenTaylorCosineFeatureL2 n r M e A := by
    funext k
    exact outerWeightMatrixEnvironmentFrozenHiddenTaylorCosineFeatureL2_tangential_eq n r M e A k
  unfold outerWeightMatrixEnvironmentFrozenHiddenTaylorCosineCovariance
  rw [hfeatures]

/-- The conditional unweighted sine row is the literal sine row at the
non-amplitude environment's exposed outer data. -/
theorem frozenHiddenTaylorConditionalSineFeatureL2_eq_outerWeightMatrixEnvironment
    (n r M : ℕ) (e : NonAmplitudeEnvironment n r) (k : Fin n) :
    frozenHiddenTaylorConditionalSineFeatureL2 n r M e k =
      outerWeightMatrixEnvironmentFrozenHiddenTaylorSineFeatureL2 n r M
        (outerWeightMatrixEnvironmentTuple n r (nonAmplitudeEnvironmentLift n r e))
        (initializationOuterWeightMatrix n r (nonAmplitudeEnvironmentLift n r e)) k := by
  apply Lp.ext
  filter_upwards [
    frozenHiddenTaylorConditionalSineFeatureL2_coeFn_ae n r M e k,
    outerWeightMatrixEnvironmentFrozenHiddenTaylorSineFeatureL2_coeFn_ae n r M
      (outerWeightMatrixEnvironmentTuple n r (nonAmplitudeEnvironmentLift n r e))
      (initializationOuterWeightMatrix n r (nonAmplitudeEnvironmentLift n r e)) k] with
      x hconditional hliteral
  rw [hconditional, hliteral]

/-- The conditional unweighted sine covariance is the literal covariance at
the non-amplitude environment's exposed outer data. -/
theorem frozenHiddenTaylorConditionalSineCovariance_eq_outerWeightMatrixEnvironment
    (n r M : ℕ) (e : NonAmplitudeEnvironment n r) :
    frozenHiddenTaylorConditionalSineCovariance n r M e =
      outerWeightMatrixEnvironmentFrozenHiddenTaylorSineCovariance n r M
        (outerWeightMatrixEnvironmentTuple n r (nonAmplitudeEnvironmentLift n r e))
        (initializationOuterWeightMatrix n r (nonAmplitudeEnvironmentLift n r e)) := by
  have hfeatures : frozenHiddenTaylorConditionalSineFeatureL2 n r M e =
      outerWeightMatrixEnvironmentFrozenHiddenTaylorSineFeatureL2 n r M
        (outerWeightMatrixEnvironmentTuple n r (nonAmplitudeEnvironmentLift n r e))
        (initializationOuterWeightMatrix n r (nonAmplitudeEnvironmentLift n r e)) := by
    funext k
    exact frozenHiddenTaylorConditionalSineFeatureL2_eq_outerWeightMatrixEnvironment n r M e k
  unfold frozenHiddenTaylorConditionalSineCovariance
    outerWeightMatrixEnvironmentFrozenHiddenTaylorSineCovariance
  rw [hfeatures]

/-- The conditional unweighted cosine covariance is definitionally the
literal cosine covariance at the non-amplitude environment's exposed data. -/
theorem frozenHiddenTaylorConditionalCosineCovariance_eq_outerWeightMatrixEnvironment
    (n r M : ℕ) (e : NonAmplitudeEnvironment n r) :
    frozenHiddenTaylorConditionalCosineCovariance n r M e =
      outerWeightMatrixEnvironmentFrozenHiddenTaylorCosineCovariance n r M
        (outerWeightMatrixEnvironmentTuple n r (nonAmplitudeEnvironmentLift n r e))
        (initializationOuterWeightMatrix n r (nonAmplitudeEnvironmentLift n r e)) := by
  rfl

/-- The conditional literal sine covariance factors through the existing
hidden-Taylor tangential outer matrix. -/
theorem frozenHiddenTaylorConditionalSineCovariance_eq_tangential
    (n r M : ℕ) (e : NonAmplitudeEnvironment n r) :
    frozenHiddenTaylorConditionalSineCovariance n r M e =
      outerWeightMatrixEnvironmentFrozenHiddenTaylorSineCovariance n r M
        (outerWeightMatrixEnvironmentTuple n r (nonAmplitudeEnvironmentLift n r e))
        (fun l ↦ (outerWeightMatrixEnvironmentHiddenTaylorProjectionMatrix n r M
          (outerWeightMatrixEnvironmentTuple n r (nonAmplitudeEnvironmentLift n r e))).mulVec
          (initializationOuterWeightMatrix n r (nonAmplitudeEnvironmentLift n r e) l)) := by
  rw [frozenHiddenTaylorConditionalSineCovariance_eq_outerWeightMatrixEnvironment]
  symm
  exact outerWeightMatrixEnvironmentFrozenHiddenTaylorSineCovariance_tangential_eq n r M
    (outerWeightMatrixEnvironmentTuple n r (nonAmplitudeEnvironmentLift n r e))
    (initializationOuterWeightMatrix n r (nonAmplitudeEnvironmentLift n r e))

/-- The conditional literal cosine covariance factors through the existing
hidden-Taylor tangential outer matrix. -/
theorem frozenHiddenTaylorConditionalCosineCovariance_eq_tangential
    (n r M : ℕ) (e : NonAmplitudeEnvironment n r) :
    frozenHiddenTaylorConditionalCosineCovariance n r M e =
      outerWeightMatrixEnvironmentFrozenHiddenTaylorCosineCovariance n r M
        (outerWeightMatrixEnvironmentTuple n r (nonAmplitudeEnvironmentLift n r e))
        (fun l ↦ (outerWeightMatrixEnvironmentHiddenTaylorProjectionMatrix n r M
          (outerWeightMatrixEnvironmentTuple n r (nonAmplitudeEnvironmentLift n r e))).mulVec
          (initializationOuterWeightMatrix n r (nonAmplitudeEnvironmentLift n r e) l)) := by
  rw [frozenHiddenTaylorConditionalCosineCovariance_eq_outerWeightMatrixEnvironment]
  symm
  exact outerWeightMatrixEnvironmentFrozenHiddenTaylorCosineCovariance_tangential_eq n r M
    (outerWeightMatrixEnvironmentTuple n r (nonAmplitudeEnvironmentLift n r e))
    (initializationOuterWeightMatrix n r (nonAmplitudeEnvironmentLift n r e))

/-- The reference cosine covariance used by the existing conditional
small-ball theorem also factors through the hidden-Taylor tangential outer
matrix. -/
theorem frozenHiddenTaylorConditionalReferenceCosineCovariance_eq_tangential
    (n r M : ℕ) (e : NonAmplitudeEnvironment n r) :
    frozenHiddenTaylorConditionalReferenceCosineCovariance n r M e =
      (1 / 3 : ℝ) • outerWeightMatrixEnvironmentFrozenHiddenTaylorCosineCovariance n r M
        (outerWeightMatrixEnvironmentTuple n r (nonAmplitudeEnvironmentLift n r e))
        (fun l ↦ (outerWeightMatrixEnvironmentHiddenTaylorProjectionMatrix n r M
          (outerWeightMatrixEnvironmentTuple n r (nonAmplitudeEnvironmentLift n r e))).mulVec
          (initializationOuterWeightMatrix n r (nonAmplitudeEnvironmentLift n r e) l)) := by
  rw [frozenHiddenTaylorConditionalReferenceCosineCovariance_eq_third_smul,
    frozenHiddenTaylorConditionalCosineCovariance_eq_tangential]

end

end MMNNTrain
