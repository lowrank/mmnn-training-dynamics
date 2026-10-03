import MMNNTrain.Initialization.Fields.FrozenResidual.InitializationFrozenReferenceCosineCompactifiedField
import MMNNTrain.Initialization.Fields.FrozenTaylor.InitializationFrozenHiddenTaylorConditionalReferenceCosineFiveRowMinorMeasurability
import MMNNTrain.Initialization.Fields.Score.InitializationCompactifiedChordConditionalAmplitudeTailTransport

/-!
# Joint measurability of the frozen reference-cosine field

The finite analysis vector is handled coordinatewise, using literal source integrals.
This avoids a measurable-family construction for the `L²` residual sections.
-/

namespace MMNNTrain

open MeasureTheory

noncomputable section

set_option maxHeartbeats 400000

/-- The source integral underlying one coordinate of the frozen field. -/
def frozenReferenceCosineCompactifiedFieldCoordinateIntegral
    {n r M : ℕ} (target : RealTrigPolynomial) (x y : ℝ)
    (e : NonAmplitudeEnvironment n r) (xi : InitialAmplitudeEuclideanSpace n)
    (k : Fin n) : ℝ :=
  (Real.sqrt (n : ℝ))⁻¹ *
    ∫ t,
      outerWeightMatrixEnvironmentFrozenHiddenTaylorCosineFeature n r M
        (outerWeightMatrixEnvironmentTuple n r (nonAmplitudeEnvironmentLift n r e))
        (initializationOuterWeightMatrix n r (nonAmplitudeEnvironmentLift n r e)) k t *
      outerWeightMatrixEnvironmentFrozenHiddenTaylorResidual n r M
        (outerWeightMatrixEnvironmentTuple n r
          (nonAmplitudeEnvironmentAmplitudeLift n r e
            (physicalInitialAmplitudeOfEuclidean xi)))
        (initializationOuterWeightMatrix n r
          (nonAmplitudeEnvironmentAmplitudeLift n r e
            (physicalInitialAmplitudeOfEuclidean xi))) target.eval t *
      nonAmplitudeEnvironmentCompactifiedChordSection n r x y e t
    ∂normalizedIntervalMeasure

/-- The integral above is the coordinate of the finite reference-cosine field. -/
theorem frozenReferenceCosineCompactifiedField_apply_eq_coordinateIntegral
    {n r M : ℕ} (target : RealTrigPolynomial)
    (e : NonAmplitudeEnvironment n r) (xi : InitialAmplitudeEuclideanSpace n)
    (p : CompactifiedChordEndpoint) (k : Fin n) :
    frozenReferenceCosineCompactifiedField n r M e target xi p k =
      frozenReferenceCosineCompactifiedFieldCoordinateIntegral (M := M)
        target p.1.1 p.1.2 e xi k := by
  change (Real.sqrt (n : ℝ))⁻¹ *
      inner ℝ
        (outerWeightMatrixEnvironmentFrozenHiddenTaylorCosineFeatureL2 n r M
          (outerWeightMatrixEnvironmentTuple n r (nonAmplitudeEnvironmentLift n r e))
          (initializationOuterWeightMatrix n r (nonAmplitudeEnvironmentLift n r e)) k)
        (frozenHiddenTaylorConditionalResidualSectionL2 n r M e xi target.eval
          (nonAmplitudeEnvironmentCompactifiedChordSection n r p.1.1 p.1.2 e)
          target.continuous_eval
          (continuous_nonAmplitudeEnvironmentCompactifiedChordSection n r p.1.1 p.1.2 e)) = _
  rw [L2.inner_def]
  unfold frozenReferenceCosineCompactifiedFieldCoordinateIntegral
  congr 1
  apply integral_congr_ae
  filter_upwards [
    outerWeightMatrixEnvironmentFrozenHiddenTaylorCosineFeatureL2_coeFn_ae n r M
      (outerWeightMatrixEnvironmentTuple n r (nonAmplitudeEnvironmentLift n r e))
      (initializationOuterWeightMatrix n r (nonAmplitudeEnvironmentLift n r e)) k,
    outerWeightMatrixEnvironmentFrozenHiddenTaylorResidualSectionL2_coeFn_ae n r M
      (outerWeightMatrixEnvironmentTuple n r
        (nonAmplitudeEnvironmentAmplitudeLift n r e
          (physicalInitialAmplitudeOfEuclidean xi)))
      (initializationOuterWeightMatrix n r
        (nonAmplitudeEnvironmentAmplitudeLift n r e
          (physicalInitialAmplitudeOfEuclidean xi))) target.eval
      (nonAmplitudeEnvironmentCompactifiedChordSection n r p.1.1 p.1.2 e)
      target.continuous_eval
      (continuous_nonAmplitudeEnvironmentCompactifiedChordSection n r p.1.1 p.1.2 e)]
    with t hcos hres
  simp only [frozenHiddenTaylorConditionalResidualSectionL2]
  rw [hcos, hres, Real.inner_apply]
  unfold outerWeightMatrixEnvironmentFrozenHiddenTaylorResidualSection
  ring

/-- The raw frozen residual is jointly measurable in the exposed environment,
standardized amplitude, and source coordinate. -/
theorem measurable_uncurry_frozenHiddenTaylorConditionalRawResidual
    {n r M : ℕ} (target : RealTrigPolynomial) :
    Measurable (fun ext :
      (NonAmplitudeEnvironment n r × InitialAmplitudeEuclideanSpace n) × ℝ ↦
      outerWeightMatrixEnvironmentFrozenHiddenTaylorResidual n r M
        (outerWeightMatrixEnvironmentTuple n r
          (nonAmplitudeEnvironmentAmplitudeLift n r ext.1.1
            (physicalInitialAmplitudeOfEuclidean ext.1.2)))
        (initializationOuterWeightMatrix n r
          (nonAmplitudeEnvironmentAmplitudeLift n r ext.1.1
            (physicalInitialAmplitudeOfEuclidean ext.1.2))) target.eval ext.2) := by
  have hlift : Measurable (fun ex : NonAmplitudeEnvironment n r ×
      InitialAmplitudeEuclideanSpace n ↦
      nonAmplitudeEnvironmentAmplitudeLift n r ex.1
        (physicalInitialAmplitudeOfEuclidean ex.2)) :=
    (measurable_nonAmplitudeEnvironmentAmplitudeLift n r).comp
      (measurable_fst.prodMk
        (measurable_physicalInitialAmplitudeOfEuclidean.comp measurable_snd))
  have hrawData : Measurable (fun ext :
      (NonAmplitudeEnvironment n r × InitialAmplitudeEuclideanSpace n) × ℝ ↦
      ((outerWeightMatrixEnvironmentTuple n r
        (nonAmplitudeEnvironmentAmplitudeLift n r ext.1.1
          (physicalInitialAmplitudeOfEuclidean ext.1.2)),
        initializationOuterWeightMatrix n r
          (nonAmplitudeEnvironmentAmplitudeLift n r ext.1.1
            (physicalInitialAmplitudeOfEuclidean ext.1.2))), ext.2)) :=
    (((measurable_outerWeightMatrixEnvironmentTuple n r).comp
      (hlift.comp measurable_fst)).prodMk
      ((measurable_initializationOuterWeightMatrix n r).comp
        (hlift.comp measurable_fst))).prodMk measurable_snd
  exact (measurable_uncurry_outerWeightMatrixEnvironmentFrozenHiddenTaylorResidual
    n r M target.continuous_eval).comp hrawData

/-- The literal coordinate integral is jointly measurable in the environment and amplitude. -/
theorem measurable_uncurry_frozenReferenceCosineCompactifiedFieldCoordinateIntegral
    {n r M : ℕ} (target : RealTrigPolynomial) (x y : ℝ) (k : Fin n) :
    Measurable (fun ex : NonAmplitudeEnvironment n r × InitialAmplitudeEuclideanSpace n ↦
      frozenReferenceCosineCompactifiedFieldCoordinateIntegral (M := M)
        target x y ex.1 ex.2 k) := by
  let _ : IsFiniteMeasure normalizedIntervalMeasure := ⟨by
    rw [normalizedIntervalMeasure_univ]
    norm_num⟩
  have hfixedData : Measurable (fun et : NonAmplitudeEnvironment n r × ℝ ↦
      ((outerWeightMatrixEnvironmentTuple n r
        (nonAmplitudeEnvironmentLift n r et.1),
        initializationOuterWeightMatrix n r
          (nonAmplitudeEnvironmentLift n r et.1)), et.2)) :=
    (((measurable_outerWeightMatrixEnvironmentTuple n r).comp
      ((measurable_nonAmplitudeEnvironmentLift n r).comp measurable_fst)).prodMk
      ((measurable_initializationOuterWeightMatrix n r).comp
        ((measurable_nonAmplitudeEnvironmentLift n r).comp measurable_fst))).prodMk
      measurable_snd
  have hraw := measurable_uncurry_frozenHiddenTaylorConditionalRawResidual
    (n := n) (r := r) (M := M) target
  have hcos : Measurable (fun ext :
      (NonAmplitudeEnvironment n r × InitialAmplitudeEuclideanSpace n) × ℝ ↦
      outerWeightMatrixEnvironmentFrozenHiddenTaylorCosineFeature n r M
        (outerWeightMatrixEnvironmentTuple n r
          (nonAmplitudeEnvironmentLift n r ext.1.1))
        (initializationOuterWeightMatrix n r
          (nonAmplitudeEnvironmentLift n r ext.1.1)) k ext.2) := by
    have hcos0 : Measurable (fun et : NonAmplitudeEnvironment n r × ℝ ↦
        outerWeightMatrixEnvironmentFrozenHiddenTaylorCosineFeature n r M
          (outerWeightMatrixEnvironmentTuple n r (nonAmplitudeEnvironmentLift n r et.1))
          (initializationOuterWeightMatrix n r (nonAmplitudeEnvironmentLift n r et.1)) k et.2) := by
      simpa only [Function.comp_def] using
        (measurable_uncurry_outerWeightMatrixEnvironmentFrozenHiddenTaylorCosineFeature
          n r M k).comp hfixedData
    simpa only [Function.comp_def] using
      hcos0.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)
  have hchord : Measurable (fun ext :
      (NonAmplitudeEnvironment n r × InitialAmplitudeEuclideanSpace n) × ℝ ↦
      nonAmplitudeEnvironmentCompactifiedChordSection n r x y ext.1.1 ext.2) := by
    have hchord0 : Measurable (fun et : NonAmplitudeEnvironment n r × ℝ ↦
        nonAmplitudeEnvironmentCompactifiedChordSection n r x y et.1 et.2) := by
      simpa only [Function.comp_def, nonAmplitudeEnvironmentCompactifiedChordSection] using
        (measurable_uncurry_outerWeightMatrixEnvironmentCompactifiedChordSection n r x y).comp
          (((measurable_outerWeightMatrixEnvironmentTuple n r).comp
            ((measurable_nonAmplitudeEnvironmentLift n r).comp measurable_fst)).prodMk
              measurable_snd)
    simpa only [Function.comp_def] using
      hchord0.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)
  unfold frozenReferenceCosineCompactifiedFieldCoordinateIntegral
  exact measurable_const.mul
    ((hcos.mul hraw).mul hchord).stronglyMeasurable.integral_prod_right'.measurable

/-- For a fixed chord endpoint, the whole finite field is jointly measurable. -/
theorem measurable_uncurry_frozenReferenceCosineCompactifiedField_fixed
    {n r M : ℕ} (target : RealTrigPolynomial) (p : CompactifiedChordEndpoint) :
    Measurable (fun ex : NonAmplitudeEnvironment n r × InitialAmplitudeEuclideanSpace n ↦
      frozenReferenceCosineCompactifiedField n r M ex.1 target ex.2 p) := by
  apply (EuclideanSpace.equiv (Fin n) ℝ).symm.continuous.measurable.comp
  refine measurable_pi_lambda _ ?_
  intro k
  have hcoord :=
    measurable_uncurry_frozenReferenceCosineCompactifiedFieldCoordinateIntegral
      (n := n) (r := r) (M := M) target p.1.1 p.1.2 k
  change Measurable (fun ex : NonAmplitudeEnvironment n r ×
    InitialAmplitudeEuclideanSpace n ↦
      frozenReferenceCosineCompactifiedField n r M ex.1 target ex.2 p k)
  convert hcoord using 1
  funext ex
  exact frozenReferenceCosineCompactifiedField_apply_eq_coordinateIntegral target
    ex.1 ex.2 p k

/-- The fixed-endpoint small-ball event is Borel in the environment-amplitude pair. -/
theorem measurableSet_uncurry_frozenReferenceCosineCompactifiedField_norm_le_fixed
    {n r M : ℕ} (target : RealTrigPolynomial) (p : CompactifiedChordEndpoint) (u : ℝ) :
    MeasurableSet {ex : NonAmplitudeEnvironment n r × InitialAmplitudeEuclideanSpace n |
      ‖frozenReferenceCosineCompactifiedField n r M ex.1 target ex.2 p‖ ≤ u} := by
  exact measurableSet_le
    (measurable_uncurry_frozenReferenceCosineCompactifiedField_fixed target p).norm
    measurable_const

/-- Any finite chord net has a measurable joint small-ball event. -/
theorem measurableSet_uncurry_frozenReferenceCosineCompactifiedField_norm_le_finite
    {n r M : ℕ} (target : RealTrigPolynomial)
    (nodes : Finset CompactifiedChordEndpoint) (u : ℝ) :
    MeasurableSet {ex : NonAmplitudeEnvironment n r × InitialAmplitudeEuclideanSpace n |
      ∃ p ∈ nodes, ‖frozenReferenceCosineCompactifiedField n r M ex.1 target ex.2 p‖ ≤ u} := by
  have heq : {ex : NonAmplitudeEnvironment n r × InitialAmplitudeEuclideanSpace n |
      ∃ p ∈ nodes, ‖frozenReferenceCosineCompactifiedField n r M ex.1 target ex.2 p‖ ≤ u} =
      ⋃ p ∈ nodes,
        {ex | ‖frozenReferenceCosineCompactifiedField n r M ex.1 target ex.2 p‖ ≤ u} := by
    ext ex
    simp
  rw [heq]
  exact Finset.measurableSet_biUnion nodes fun p _ ↦
    measurableSet_uncurry_frozenReferenceCosineCompactifiedField_norm_le_fixed target p u

end

end MMNNTrain
