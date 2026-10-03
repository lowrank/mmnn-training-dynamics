import MMNNTrain.Model.Calculus.PopulationLoss
import Mathlib.MeasureTheory.Function.LpSpace.ContinuousFunctions
import Mathlib.Topology.ContinuousMap.Interval

/-!
Compact-source parametric lifts into the normalized source `L²` space.

The population measure is supported on `[-1, 1]`.  A jointly continuous
field on a parameter space times that compact interval therefore gives a
continuous `L²`-valued field: curry to continuous maps on the interval,
extend by the clamping projection, then apply
`BoundedContinuousFunction.toLp`.  This avoids any bespoke Bochner-valued
measurability argument.
-/

namespace MMNNTrain

open MeasureTheory
open scoped BoundedContinuousFunction

noncomputable section

private theorem sourceIcc_le : (-1 : ℝ) ≤ 1 := by norm_num

private instance : IsFiniteMeasure normalizedIntervalMeasure := ⟨by
  rw [normalizedIntervalMeasure_univ]
  norm_num⟩

private theorem ae_mem_sourceIcc_normalizedIntervalMeasure :
    ∀ᵐ x ∂normalizedIntervalMeasure, x ∈ Set.Icc (-1 : ℝ) 1 := by
  rw [normalizedIntervalMeasure]
  exact Measure.ae_smul_measure (ae_restrict_mem measurableSet_Icc) (1 / 2 : ENNReal)

/-- Curry a jointly continuous compact-source field into a continuous map on
the source interval. -/
def sourceIccContinuousMap {P : Type*} [TopologicalSpace P]
    (F : P × Set.Icc (-1 : ℝ) 1 → ℝ) (hF : Continuous F) (p : P) :
    C(Set.Icc (-1 : ℝ) 1, ℝ) where
  toFun x := F (p, x)
  continuous_toFun := hF.comp (continuous_const.prodMk continuous_id)

@[simp]
theorem sourceIccContinuousMap_apply {P : Type*} [TopologicalSpace P]
    (F : P × Set.Icc (-1 : ℝ) 1 → ℝ) (hF : Continuous F) (p : P)
    (x : Set.Icc (-1 : ℝ) 1) :
    sourceIccContinuousMap F hF p x = F (p, x) := rfl

/-- Joint continuity implies continuity of the curried compact-source map. -/
theorem continuous_sourceIccContinuousMap {P : Type*} [TopologicalSpace P]
    (F : P × Set.Icc (-1 : ℝ) 1 → ℝ) (hF : Continuous F) :
    Continuous (sourceIccContinuousMap F hF) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  exact hF

private theorem sourceIccExtend_bound (f : C(Set.Icc (-1 : ℝ) 1, ℝ)) (x : ℝ) :
    ‖Set.IccExtend sourceIcc_le f x‖ ≤ ‖f‖ := by
  change ‖f (Set.projIcc (-1 : ℝ) 1 sourceIcc_le x)‖ ≤ ‖f‖
  exact f.norm_coe_le_norm _

/-- The clamped extension from the source interval to bounded continuous
functions on the line is contractive in the uniform norm. -/
noncomputable def sourceIccExtendBCF :
    C(Set.Icc (-1 : ℝ) 1, ℝ) →L[ℝ] (ℝ →ᵇ ℝ) :=
  LinearMap.mkContinuous
    { toFun := fun f ↦
        BoundedContinuousFunction.ofNormedAddCommGroup
          (Set.IccExtend sourceIcc_le f) f.continuous.Icc_extend' ‖f‖
          (sourceIccExtend_bound f)
      map_add' := by
        intro f g
        ext x
        rfl
      map_smul' := by
        intro c f
        ext x
        rfl }
    1
    (fun f ↦ by
      simpa using
        BoundedContinuousFunction.norm_ofNormedAddCommGroup_le f.continuous.Icc_extend'
          (norm_nonneg f) (sourceIccExtend_bound f))

/-- Interpret a continuous source-interval function as its normalized global
source `L²` representative. -/
noncomputable def sourceIccL2LinearMap :
    C(Set.Icc (-1 : ℝ) 1, ℝ) →L[ℝ] Lp ℝ 2 normalizedIntervalMeasure :=
  (BoundedContinuousFunction.toLp 2 normalizedIntervalMeasure ℝ).comp sourceIccExtendBCF

/-- The normalized source `L²` field associated with a jointly continuous
compact-source scalar field. -/
noncomputable def parametricL2Icc {P : Type*} [TopologicalSpace P]
    (F : P × Set.Icc (-1 : ℝ) 1 → ℝ) (hF : Continuous F) :
    P → Lp ℝ 2 normalizedIntervalMeasure :=
  fun p ↦ sourceIccL2LinearMap (sourceIccContinuousMap F hF p)

/-- The compact-source lift is continuous in the `L²` norm. -/
theorem continuous_parametricL2Icc {P : Type*} [TopologicalSpace P]
    (F : P × Set.Icc (-1 : ℝ) 1 → ℝ) (hF : Continuous F) :
    Continuous (parametricL2Icc F hF) :=
  sourceIccL2LinearMap.continuous.comp (continuous_sourceIccContinuousMap F hF)

/-- Under the Borel measurable structure, the compact-source lift is
measurable as an `L²`-valued random field. -/
theorem measurable_parametricL2Icc {P : Type*} [TopologicalSpace P]
    [MeasurableSpace P] [BorelSpace P]
    [MeasurableSpace (Lp ℝ 2 normalizedIntervalMeasure)]
    [BorelSpace (Lp ℝ 2 normalizedIntervalMeasure)]
    (F : P × Set.Icc (-1 : ℝ) 1 → ℝ) (hF : Continuous F) :
    Measurable (parametricL2Icc F hF) :=
  (continuous_parametricL2Icc F hF).measurable

/-- If a global field agrees with the compact-source field on the support of
the population measure, the lifted `L²` representative agrees with that
global field almost everywhere. -/
theorem parametricL2Icc_coeFn_ae_eq_of_eq_on_sourceIcc
    {P : Type*} [TopologicalSpace P]
    (F : P × Set.Icc (-1 : ℝ) 1 → ℝ) (hF : Continuous F) (G : P → ℝ → ℝ)
    (hG : ∀ p x (hx : x ∈ Set.Icc (-1 : ℝ) 1), F (p, ⟨x, hx⟩) = G p x) (p : P) :
    parametricL2Icc F hF p =ᵐ[normalizedIntervalMeasure] G p := by
  have htoLp : parametricL2Icc F hF p =ᵐ[normalizedIntervalMeasure]
      sourceIccExtendBCF (sourceIccContinuousMap F hF p) := by
    simpa only [parametricL2Icc, sourceIccL2LinearMap, ContinuousLinearMap.comp_apply] using
      (BoundedContinuousFunction.coeFn_toLp (E := ℝ) (p := 2)
        (μ := normalizedIntervalMeasure) (𝕜 := ℝ)
        (sourceIccExtendBCF (sourceIccContinuousMap F hF p)))
  filter_upwards [htoLp, ae_mem_sourceIcc_normalizedIntervalMeasure] with x hx hsource
  calc
    parametricL2Icc F hF p x = sourceIccExtendBCF (sourceIccContinuousMap F hF p) x := hx
    _ = F (p, ⟨x, hsource⟩) := by
      change Set.IccExtend sourceIcc_le (sourceIccContinuousMap F hF p) x = _
      rw [Set.IccExtend_of_mem sourceIcc_le _ hsource]
      rfl
    _ = G p x := hG p x hsource

end

end MMNNTrain
