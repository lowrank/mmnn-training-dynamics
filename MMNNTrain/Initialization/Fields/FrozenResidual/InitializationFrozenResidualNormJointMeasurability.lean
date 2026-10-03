import MMNNTrain.Initialization.Fields.FrozenResidual.InitializationFrozenReferenceCosineCompactifiedFieldMeasurability
import MMNNTrain.Initialization.Fields.FrozenResidual.InitializationFrozenResidualNormLogarithmicTail
import MMNNTrain.Initialization.Fields.AdaptedGrids.InitializationKernelAdaptedChordScheduledGoodEnvironment
import MMNNTrain.Initialization.Conditioning.Amplitudes.InitializationAmplitudeConditionalLaw
import MMNNTrain.Scaffold.Probability.Conditioning.ConditionalKernelTailIntegrationOnEvent

/-!
# Joint measurability of the frozen residual norm

The unmultiplied residual norm is the square root of a literal source
square-integral. The existing jointly measurable raw residual supplies the
integrand, so no measurable-family theorem for `Lp` is required.
-/

namespace MMNNTrain

open MeasureTheory ProbabilityTheory
open scoped ENNReal

noncomputable section

/-- The unmultiplied residual has the literal source square-integral as its
`L²` norm squared. -/
theorem frozenHiddenTaylorConditionalResidualSectionL2_unmultiplied_norm_sq_eq_integral
    {n r M : ℕ} (target : RealTrigPolynomial)
    (e : NonAmplitudeEnvironment n r) (xi : InitialAmplitudeEuclideanSpace n) :
    ‖frozenHiddenTaylorConditionalResidualSectionL2 n r M e xi target.eval
      (fun _ ↦ 1) target.continuous_eval continuous_const‖ ^ 2 =
      ∫ t,
        outerWeightMatrixEnvironmentFrozenHiddenTaylorResidual n r M
          (outerWeightMatrixEnvironmentTuple n r
            (nonAmplitudeEnvironmentAmplitudeLift n r e
              (physicalInitialAmplitudeOfEuclidean xi)))
          (initializationOuterWeightMatrix n r
            (nonAmplitudeEnvironmentAmplitudeLift n r e
              (physicalInitialAmplitudeOfEuclidean xi))) target.eval t ^ 2
        ∂normalizedIntervalMeasure := by
  let f := frozenHiddenTaylorConditionalResidualSectionL2 n r M e xi target.eval
    (fun _ ↦ 1) target.continuous_eval continuous_const
  change ‖f‖ ^ 2 = _
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [outerWeightMatrixEnvironmentFrozenHiddenTaylorResidualSectionL2_coeFn_ae
    n r M
    (outerWeightMatrixEnvironmentTuple n r
      (nonAmplitudeEnvironmentAmplitudeLift n r e
        (physicalInitialAmplitudeOfEuclidean xi)))
    (initializationOuterWeightMatrix n r
      (nonAmplitudeEnvironmentAmplitudeLift n r e
        (physicalInitialAmplitudeOfEuclidean xi))) target.eval (fun _ ↦ 1)
    target.continuous_eval continuous_const] with t ht
  simp only [f, frozenHiddenTaylorConditionalResidualSectionL2] at *
  rw [ht, Real.inner_apply]
  unfold outerWeightMatrixEnvironmentFrozenHiddenTaylorResidualSection
  ring

/-- The unmultiplied residual norm is jointly Borel measurable in the
non-amplitude environment and standardized amplitude. -/
theorem measurable_uncurry_frozenHiddenTaylorConditionalResidualSectionL2_unmultiplied_norm
    {n r M : ℕ} (target : RealTrigPolynomial) :
    Measurable (fun ex : NonAmplitudeEnvironment n r × InitialAmplitudeEuclideanSpace n ↦
      ‖frozenHiddenTaylorConditionalResidualSectionL2 n r M ex.1 ex.2 target.eval
        (fun _ ↦ 1) target.continuous_eval continuous_const‖) := by
  let _ : IsFiniteMeasure normalizedIntervalMeasure := ⟨by
    rw [normalizedIntervalMeasure_univ]
    norm_num⟩
  have hraw := measurable_uncurry_frozenHiddenTaylorConditionalRawResidual
    (n := n) (r := r) (M := M) target
  have hint : Measurable (fun ex : NonAmplitudeEnvironment n r ×
      InitialAmplitudeEuclideanSpace n ↦
      ∫ t,
        outerWeightMatrixEnvironmentFrozenHiddenTaylorResidual n r M
          (outerWeightMatrixEnvironmentTuple n r
            (nonAmplitudeEnvironmentAmplitudeLift n r ex.1
              (physicalInitialAmplitudeOfEuclidean ex.2)))
          (initializationOuterWeightMatrix n r
            (nonAmplitudeEnvironmentAmplitudeLift n r ex.1
              (physicalInitialAmplitudeOfEuclidean ex.2))) target.eval t ^ 2
        ∂normalizedIntervalMeasure) := by
    exact (hraw.pow_const 2).stronglyMeasurable.integral_prod_right'.measurable
  have hsq : Measurable (fun ex : NonAmplitudeEnvironment n r ×
      InitialAmplitudeEuclideanSpace n ↦
      ‖frozenHiddenTaylorConditionalResidualSectionL2 n r M ex.1 ex.2 target.eval
        (fun _ ↦ 1) target.continuous_eval continuous_const‖ ^ 2) := by
    convert hint using 1
    funext ex
    exact frozenHiddenTaylorConditionalResidualSectionL2_unmultiplied_norm_sq_eq_integral
      target ex.1 ex.2
  have hroot := Real.continuous_sqrt.measurable.comp hsq
  convert hroot using 1
  funext ex
  exact (Real.sqrt_sq (norm_nonneg _)).symm

/-- The joint unmultiplied residual-norm cap is a measurable event. -/
theorem measurableSet_uncurry_frozenResidualUnmultipliedNormEvent
    {n r M : ℕ} (target : RealTrigPolynomial) (R : ℝ) :
    MeasurableSet {ex : NonAmplitudeEnvironment n r × InitialAmplitudeEuclideanSpace n |
      ‖frozenHiddenTaylorConditionalResidualSectionL2 n r M ex.1 ex.2 target.eval
        (fun _ ↦ 1) target.continuous_eval continuous_const‖ ≤ R} := by
  exact measurableSet_le
    (measurable_uncurry_frozenHiddenTaylorConditionalResidualSectionL2_unmultiplied_norm target)
    measurable_const

/-- On the scheduled good environment, the joint residual-norm failure has
the existing inverse-logarithmic fiber charge plus one environment charge. -/
theorem measure_frozenResidualUnmultipliedNormFailure_le_of_goodEnvironment
    {n r M N : ℕ} (hn : n ≠ 0) (target : RealTrigPolynomial)
    (delta B D : ℝ) (hB : 0 ≤ B) (hD : 0 ≤ D)
    (hlog : 1 < Real.log (n : ℝ)) :
    (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
      {z | B + target.coefficientSum + frozenResidualNormLogarithmicRadius n D <
        ‖frozenHiddenTaylorConditionalResidualSectionL2 n r M
          (nonAmplitudeEnvironmentTuple n r z)
          (initializationStandardizedOutputAmplitudeEuclideanVector n r z) target.eval
          (fun _ ↦ 1) target.continuous_eval continuous_const‖} ≤
      ((initializationProbabilitySpace n r :
          Measure (InitializationCoordinate n r → ℝ)).map
        (nonAmplitudeEnvironmentTuple n r))
        (scheduledAdaptedChordGoodEnvironmentEvent n r M N delta B)ᶜ +
      ENNReal.ofReal (logarithmicTailTolerance n D) := by
  let μ : Measure (InitializationCoordinate n r → ℝ) := initializationProbabilitySpace n r
  let X := nonAmplitudeEnvironmentTuple n r
  let Y := initializationStandardizedOutputAmplitudeEuclideanVector n r
  let G := scheduledAdaptedChordGoodEnvironmentEvent n r M N delta B
  let R := B + target.coefficientSum + frozenResidualNormLogarithmicRadius n D
  let E : Set (NonAmplitudeEnvironment n r × InitialAmplitudeEuclideanSpace n) :=
    {ex | R < ‖frozenHiddenTaylorConditionalResidualSectionL2 n r M ex.1 ex.2
      target.eval (fun _ ↦ 1) target.continuous_eval continuous_const‖}
  have hE : MeasurableSet E := by
    have hcap := measurableSet_uncurry_frozenResidualUnmultipliedNormEvent
      (n := n) (r := r) (M := M) target R
    simpa only [E, Set.compl_ofPred, not_le] using hcap.compl
  have hY : Measurable Y := by
    have hphysical : Measurable (initializationOutputAmplitudeVector n r) := by
      change Measurable (fun z : InitializationCoordinate n r → ℝ ↦
        fun k ↦ z (.outputAmplitude k))
      exact measurable_pi_lambda _ fun k ↦ measurable_pi_apply _
    exact (EuclideanSpace.equiv (Fin n) ℝ).symm.toContinuousLinearMap.continuous.measurable.comp
      ((initialAmplitudeStandardizationContinuousLinearMap n).continuous.measurable.comp
        hphysical)
  have hfiber (e : NonAmplitudeEnvironment n r) (he : e ∈ G) :
      (Kernel.const (NonAmplitudeEnvironment n r) (μ.map Y)) e
        (Prod.mk e ⁻¹' E) ≤ ENNReal.ofReal (logarithmicTailTolerance n D) := by
    have hbias : |outerWeightMatrixEnvironmentOutputBias n r
        (outerWeightMatrixEnvironmentTuple n r (nonAmplitudeEnvironmentLift n r e))| ≤ B :=
      le_of_lt he.2
    have htarget : ∀ x ∈ Set.Icc (-1 : ℝ) 1,
        |target.eval x| ≤ target.coefficientSum := by
      intro x _
      simpa only [Real.norm_eq_abs, RealTrigPolynomial.coefficientSum] using
        target.norm_eval_le_coefficient_sum x
    have hoffset :
        ‖frozenHiddenTaylorConditionalResidualSectionL2 n r M e 0 target.eval
          (fun _ ↦ 1) target.continuous_eval continuous_const‖ ≤
          B + target.coefficientSum := by
      simpa only [mul_one] using
        norm_frozenHiddenTaylorConditionalResidualSectionL2_zero_le_of_bounds
          (M := M) (biasCap := B) (targetCap := target.coefficientSum) (sectionCap := 1)
          e target.eval (fun _ ↦ 1) target.continuous_eval continuous_const
          hB target.coefficientSum_nonneg (by norm_num) hbias htarget (by
            intro x hx
            norm_num)
    have hsection : MeasurableSet (Prod.mk e ⁻¹' E) :=
      hE.preimage (measurable_const.prodMk measurable_id)
    change μ.map Y (Prod.mk e ⁻¹' E) ≤ _
    rw [Measure.map_apply hY hsection]
    have hevent : Y ⁻¹' (Prod.mk e ⁻¹' E) =
        (frozenResidualUnmultipliedNormEvent n r M e target R)ᶜ := by
      ext z
      simp only [E, R, Y, frozenResidualUnmultipliedNormEvent,
        Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_compl_iff, not_le]
    rw [hevent]
    exact measure_frozenResidualUnmultipliedNormEvent_compl_le_logarithmic
      hn e target hD hlog hoffset
  have hκ : ∀ᵐ e ∂μ.map X, e ∈ G →
      (Kernel.const (NonAmplitudeEnvironment n r) (μ.map Y)) e
        (Prod.mk e ⁻¹' E) ≤ ENNReal.ofReal (logarithmicTailTolerance n D) :=
    Filter.Eventually.of_forall hfiber
  simpa only [μ, X, Y, G, E, R, Set.mem_ofPred_eq] using
    HasCondDistrib.measure_preimage_pair_le_measure_map_compl_add_of_ae_on
      (initialization_standardizedOutputAmplitudeEuclideanVector_hasCondDistrib n r)
      (measurableSet_scheduledAdaptedChordGoodEnvironmentEvent n r M N delta B) hE hκ

end

end MMNNTrain
