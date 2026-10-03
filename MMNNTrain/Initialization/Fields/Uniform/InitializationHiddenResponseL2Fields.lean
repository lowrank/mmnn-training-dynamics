import MMNNTrain.Initialization.Conditioning.Amplitudes.InitializationAmplitudeL2Fields
import MMNNTrain.Model.Operators.L2TangentFeatures

/-!
The coordinatewise normalized `L²` realization of the initial hidden response
field.  Together with `InitializationAmplitudeL2Fields`, this realizes the
two source fields before any Sobolev compression or singular decomposition.
-/

namespace MMNNTrain

open MeasureTheory

noncomputable section

/-- One cosine--outer-weight response feature at the initial environment. -/
def initialHiddenResponseFeature {n r : ℕ} (e : NonAmplitudeEnvironment n r)
    (k : Fin n) (i : Fin r) (x : ℝ) : ℝ :=
  Real.cos (initialOuterPhaseFromEnvironment e k x) *
    initialOuterWeightFromEnvironment e k i

/-- Each initial cosine--outer-weight response feature is continuous in the
source variable. -/
theorem continuous_initialHiddenResponseFeature {n r : ℕ}
    (e : NonAmplitudeEnvironment n r) (k : Fin n) (i : Fin r) :
    Continuous (initialHiddenResponseFeature e k i) := by
  have hEq : initialHiddenResponseFeature e k i =
      fun x => Real.cos (outerPhase
        (decodeInitialization (nonAmplitudeEnvironmentLift n r e)).1
        (decodeInitialization (nonAmplitudeEnvironmentLift n r e)).2 k x) *
        (decodeInitialization (nonAmplitudeEnvironmentLift n r e)).1.outerWeight k i := by
    funext x
    unfold initialHiddenResponseFeature
    rw [← initialOuterPhaseFromEnvironment_nonAmplitudeEnvironmentTuple
      (nonAmplitudeEnvironmentLift n r e) k x,
      nonAmplitudeEnvironmentTuple_nonAmplitudeEnvironmentLift,
      ← initialOuterWeightFromEnvironment_nonAmplitudeEnvironmentTuple
        (nonAmplitudeEnvironmentLift n r e) k i,
      nonAmplitudeEnvironmentTuple_nonAmplitudeEnvironmentLift]
  rw [hEq]
  exact (Real.continuous_cos.comp (continuous_outerPhase
    (decodeInitialization (nonAmplitudeEnvironmentLift n r e)).1
    (decodeInitialization (nonAmplitudeEnvironmentLift n r e)).2 k)).mul continuous_const

/-- The initial hidden-response feature is jointly continuous in the
complementary environment and the source coordinate. -/
theorem continuous_uncurry_initialHiddenResponseFeature {n r : ℕ}
    (k : Fin n) (i : Fin r) :
    Continuous (fun ex : NonAmplitudeEnvironment n r × ℝ =>
      initialHiddenResponseFeature ex.1 k i ex.2) := by
  unfold initialHiddenResponseFeature
  exact (Real.continuous_cos.comp
    (continuous_uncurry_initialOuterPhaseFromEnvironment k)).mul
      (continuous_uncurry_initialOuterWeightFromEnvironment k i)

/-- The initial cosine--outer-weight response feature is jointly smooth in the
complementary environment and the source coordinate. -/
theorem contDiff_uncurry_initialHiddenResponseFeature {n r : ℕ}
    (k : Fin n) (i : Fin r) :
    ContDiff ℝ ⊤ (fun ex : NonAmplitudeEnvironment n r × ℝ =>
      initialHiddenResponseFeature ex.1 k i ex.2) := by
  unfold initialHiddenResponseFeature
  exact (Real.contDiff_cos.comp
    (contDiff_uncurry_initialOuterPhaseFromEnvironment k)).mul
      (contDiff_uncurry_initialOuterWeightFromEnvironment k i)

/-- The initial hidden-response feature is jointly measurable in the
complementary environment and the source coordinate. -/
theorem measurable_uncurry_initialHiddenResponseFeature {n r : ℕ}
    (k : Fin n) (i : Fin r) :
    Measurable (fun ex : NonAmplitudeEnvironment n r × ℝ =>
      initialHiddenResponseFeature ex.1 k i ex.2) :=
  (continuous_uncurry_initialHiddenResponseFeature k i).measurable

/-- One initial cosine--outer-weight response feature belongs to the
normalized source `L²` space. -/
theorem initialHiddenResponseFeature_memLpTwo {n r : ℕ}
    (e : NonAmplitudeEnvironment n r) (k : Fin n) (i : Fin r) :
    MemLp (initialHiddenResponseFeature e k i) 2 normalizedIntervalMeasure := by
  rw [memLp_two_iff_integrable_sq
    (continuous_initialHiddenResponseFeature e k i).aestronglyMeasurable]
  rw [normalizedIntervalMeasure]
  exact ((continuous_initialHiddenResponseFeature e k i).pow 2).integrableOn_Icc
    |>.smul_measure (by norm_num)

/-- The `L²` representative of one initial cosine--outer-weight response
feature. -/
def initialHiddenResponseFeatureL2 {n r : ℕ} (e : NonAmplitudeEnvironment n r)
    (k : Fin n) (i : Fin r) : Lp ℝ 2 normalizedIntervalMeasure :=
  (initialHiddenResponseFeature_memLpTwo e k i).toLp
    (initialHiddenResponseFeature e k i)

/-- The `L²` representative agrees almost everywhere with its response
feature. -/
theorem initialHiddenResponseFeatureL2_coeFn_ae {n r : ℕ}
    (e : NonAmplitudeEnvironment n r) (k : Fin n) (i : Fin r) :
    initialHiddenResponseFeatureL2 e k i =ᵐ[normalizedIntervalMeasure]
      initialHiddenResponseFeature e k i :=
  (initialHiddenResponseFeature_memLpTwo e k i).coeFn_toLp

/-- One coordinate of the initial hidden response as a finite linear map
from physical output amplitudes into normalized `L²`. -/
def initialHiddenResponseL2LinearMap {n r : ℕ} (e : NonAmplitudeEnvironment n r)
    (i : Fin r) : (Fin n → ℝ) →ₗ[ℝ] Lp ℝ 2 normalizedIntervalMeasure where
  toFun a := ∑ k, a k • initialHiddenResponseFeatureL2 e k i
  map_add' a b := by
    simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' c a := by
    simp only [Pi.smul_apply, smul_eq_mul, mul_smul, Finset.smul_sum]
    rfl

/-- The complete initial hidden response, represented as a finite family of
coordinatewise normalized `L²` linear maps. -/
def initialHiddenResponseL2VectorLinearMap {n r : ℕ}
    (e : NonAmplitudeEnvironment n r) :
    (Fin n → ℝ) →ₗ[ℝ] (Fin r → Lp ℝ 2 normalizedIntervalMeasure) where
  toFun a := fun i => initialHiddenResponseL2LinearMap e i a
  map_add' a b := by
    funext i
    exact (initialHiddenResponseL2LinearMap e i).map_add a b
  map_smul' c a := by
    funext i
    exact (initialHiddenResponseL2LinearMap e i).map_smul c a

/-- The coordinatewise `L²` response agrees almost everywhere with the direct
initial hidden response field. -/
theorem initialHiddenResponseL2LinearMap_coeFn_ae {n r : ℕ}
    (e : NonAmplitudeEnvironment n r) (i : Fin r) (a : Fin n → ℝ) :
    initialHiddenResponseL2LinearMap e i a =ᵐ[normalizedIntervalMeasure]
      fun x => initialHiddenResponseLinearMap e i x a := by
  change (↑(∑ k, a k • initialHiddenResponseFeatureL2 e k i) : ℝ → ℝ) =ᵐ[normalizedIntervalMeasure]
    fun x => initialHiddenResponseLinearMap e i x a
  refine (Lp.coeFn_fun_finsetSum Finset.univ _).trans ?_
  have hterms : ∀ᵐ x ∂normalizedIntervalMeasure, ∀ k : Fin n,
      (a k • initialHiddenResponseFeatureL2 e k i) x =
        a k * initialHiddenResponseFeature e k i x := by
    rw [ae_all_iff]
    intro k
    change (↑(a k • initialHiddenResponseFeatureL2 e k i) : ℝ → ℝ) =ᵐ[
      normalizedIntervalMeasure] fun x => a k * initialHiddenResponseFeature e k i x
    simpa only [Pi.smul_def, smul_eq_mul] using
      (Lp.coeFn_smul (a k) (initialHiddenResponseFeatureL2 e k i)).trans
        ((initialHiddenResponseFeatureL2_coeFn_ae e k i).const_smul (a k))
  filter_upwards [hterms] with x hx
  calc
    (∑ k, (a k • initialHiddenResponseFeatureL2 e k i : Lp ℝ 2 normalizedIntervalMeasure) x) =
        ∑ k, a k * initialHiddenResponseFeature e k i x := by
          apply Finset.sum_congr rfl
          intro k hk
          exact hx k
    _ = initialHiddenResponseLinearMap e i x a := by
          apply Finset.sum_congr rfl
          intro k hk
          unfold initialHiddenResponseFeature
          ring

/-- On an initialized sample, one coordinate of the environment-first `L²`
response is exactly the hidden-bias tangent-coordinate representative. -/
theorem initialHiddenResponseL2LinearMap_apply_nonAmplitudeEnvironmentTuple
    {n r : ℕ} (z : InitializationCoordinate n r → ℝ) (i : Fin r) :
    initialHiddenResponseL2LinearMap (nonAmplitudeEnvironmentTuple n r z) i
        (initializationOutputAmplitudeVector n r z) =
      tangentCoordinateFeatureL2 (decodeInitialization z).1 (decodeInitialization z).2
        (.hiddenBias i) := by
  rw [Lp.ext_iff]
  filter_upwards [initialHiddenResponseL2LinearMap_coeFn_ae
      (nonAmplitudeEnvironmentTuple n r z) i (initializationOutputAmplitudeVector n r z),
    tangentCoordinateFeatureL2_coeFn_ae (decodeInitialization z).1
      (decodeInitialization z).2 (.hiddenBias i)] with x hleft hright
  rw [hleft, hright]
  simpa only [tangentCoordinateFeature, tangentFeatureCoordinateValue,
    networkTangentFeature] using
    initialHiddenResponseLinearMap_apply_nonAmplitudeEnvironmentTuple z i x

end

end MMNNTrain
