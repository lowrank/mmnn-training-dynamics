import MMNNTrain.Scaffold.Probability.Conditioning.ConditionalKernelTailIntegrationOnEvent
import MMNNTrain.Initialization.Conditioning.Amplitudes.InitializationAmplitudeConditionalLaw
import MMNNTrain.Initialization.Fields.FrozenResidual.InitializationFrozenReferenceCosineCompactifiedFieldMeasurability
import MMNNTrain.Initialization.Fields.FrozenResidual.InitializationFrozenReferenceCosineUniformSmallBall

/-!
# Conditional integration of reference-cosine Gaussian node bounds

The environment failure must be charged once outside a chart union. This
module integrates a fixed-endpoint Gaussian bound while restricting to the
good environment, so no environment complement enters the node charge.
-/

namespace MMNNTrain

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Real

noncomputable section

/-- An environment-dependent fiber event bounded on a good environment set
has the same bound on the corresponding raw intersection, with no complement
charge inside the estimate. -/
theorem HasCondDistrib.measure_inter_pair_le_of_forall_on
    {Ω 𝓧 𝓨 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝓧] [MeasurableSpace 𝓨]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → 𝓧} {Y : Ω → 𝓨}
    {κ : Kernel 𝓧 𝓨} [IsSFiniteKernel κ] (h : HasCondDistrib Y X κ P)
    {A : Set 𝓧} {E : Set (𝓧 × 𝓨)} (hA : MeasurableSet A) (hE : MeasurableSet E)
    {c : ℝ≥0∞} (hκ : ∀ x ∈ A, κ x (Prod.mk x ⁻¹' E) ≤ c) :
    P {ω | X ω ∈ A ∧ (X ω, Y ω) ∈ E} ≤ c := by
  let _ : IsProbabilityMeasure (P.map X) :=
    Measure.isProbabilityMeasure_map h.aemeasurable_fst
  let E_A : Set (𝓧 × 𝓨) := {p | p.1 ∈ A ∧ p ∈ E}
  have hEA : MeasurableSet E_A := (measurable_fst hA).inter hE
  have hfiber (x : 𝓧) :
      κ x (Prod.mk x ⁻¹' E_A) =
        A.indicator (fun z ↦ κ z (Prod.mk z ⁻¹' E)) x := by
    by_cases hx : x ∈ A
    · rw [Set.indicator_of_mem hx]
      congr 1
      ext y
      simp [E_A, hx]
    · rw [Set.indicator_of_notMem hx]
      have hempty : Prod.mk x ⁻¹' E_A = ∅ := by
        ext y
        simp [E_A, hx]
      simp [hempty]
  calc
    P {ω | X ω ∈ A ∧ (X ω, Y ω) ∈ E} =
        P {ω | (X ω, Y ω) ∈ E_A} := by rfl
    _ = ∫⁻ x, κ x (Prod.mk x ⁻¹' E_A) ∂P.map X :=
      HasCondDistrib.measure_preimage_pair_eq_lintegral h hEA
    _ = ∫⁻ x, A.indicator (fun z ↦ κ z (Prod.mk z ⁻¹' E)) x ∂P.map X := by
      simp_rw [hfiber]
    _ = ∫⁻ x in A, κ x (Prod.mk x ⁻¹' E) ∂P.map X :=
      lintegral_indicator hA _
    _ ≤ ∫⁻ _ in A, c ∂P.map X := by
      apply setLIntegral_mono_ae' hA
      filter_upwards [] with x hx
      exact hκ x hx
    _ = c * P.map X A := setLIntegral_const A c
    _ ≤ c * 1 := by
      gcongr
      exact prob_le_one
    _ = c := mul_one _

/-- A fixed endpoint's reference-cosine small-ball event, restricted to any
measurable environment event with a fifth-singular-value margin, pays only
the fifth-power Gaussian volume charge. -/
theorem measure_frozenReferenceCosine_fixedNode_inter_environment_le
    {n r M : ℕ} (hn : n ≠ 0) (target : RealTrigPolynomial)
    (p : CompactifiedChordEndpoint) (A : Set (NonAmplitudeEnvironment n r))
    (hA : MeasurableSet A) {sigma u : ℝ} (hsigma : 0 < sigma)
    (hmargin : ∀ e ∈ A, sigma ≤ LinearMap.singularValues
      (frozenHiddenTaylorConditionalCosineKernelAdaptedAnalysisMap
        (n := n) (r := r) (M := M) e
        (nonAmplitudeEnvironmentCompactifiedChordSection n r p.1.1 p.1.2 e)
        (continuous_nonAmplitudeEnvironmentCompactifiedChordSection n r p.1.1 p.1.2 e)
        trigonometricFiveTests) 4) :
    (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
      {z | nonAmplitudeEnvironmentTuple n r z ∈ A ∧
        ‖frozenReferenceCosineCompactifiedField n r M
          (nonAmplitudeEnvironmentTuple n r z) target
          (initializationStandardizedOutputAmplitudeEuclideanVector n r z) p‖ ≤ u} ≤
      (ENNReal.ofReal ((√(2 * Real.pi) * sigma)⁻¹) * ENNReal.ofReal (2 * u)) ^ 5 := by
  let E : Set (NonAmplitudeEnvironment n r × InitialAmplitudeEuclideanSpace n) :=
    {ex | ‖frozenReferenceCosineCompactifiedField n r M ex.1 target ex.2 p‖ ≤ u}
  have hE : MeasurableSet E :=
    measurableSet_uncurry_frozenReferenceCosineCompactifiedField_norm_le_fixed target p u
  have hcond := initialization_standardizedOutputAmplitudeEuclideanVector_hasCondDistrib n r
  apply HasCondDistrib.measure_inter_pair_le_of_forall_on hcond hA hE
  intro e he
  have hfiber : MeasurableSet (Prod.mk e ⁻¹' E) :=
    hE.preimage (measurable_const.prodMk measurable_id)
  change ((initializationProbabilitySpace n r :
    Measure (InitializationCoordinate n r → ℝ)).map
      (initializationStandardizedOutputAmplitudeEuclideanVector n r))
        (Prod.mk e ⁻¹' E) ≤ _
  rw [Measure.map_apply
    (measurable_initializationStandardizedOutputAmplitudeEuclideanVector n r) hfiber]
  exact measure_frozenReferenceCosineCompactifiedField_norm_le hn e target p hsigma
    (hmargin e he)

#print axioms HasCondDistrib.measure_inter_pair_le_of_forall_on
#print axioms measure_frozenReferenceCosine_fixedNode_inter_environment_le

end

end MMNNTrain
