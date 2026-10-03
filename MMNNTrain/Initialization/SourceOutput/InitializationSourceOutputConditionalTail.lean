import MMNNTrain.Scaffold.Probability.Conditioning.ConditionalKernelTailIntegrationOnEvent
import MMNNTrain.Initialization.ProbabilityBounds.InitializationParametricConditionalLaw
import MMNNTrain.Initialization.SourceOutput.InitializationSourceOutputSecondMoment
import MMNNTrain.Initialization.ProbabilityBounds.InitializationFiniteGaussianSynthesisNormTail

/-!
Conditional transport of the dimension-free source-output tail.

The normalized source synthesis depends on the non-amplitude environment,
whereas its Gaussian input is independent of that environment.  This module
turns the uniform frozen-environment Markov estimate into a tail for the
literal initialized source output.  Measurability of the scalar field remains
an explicit premise, as it should: it is a property of the concrete Lp
synthesis rather than a probabilistic assumption.
-/

namespace MMNNTrain

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

noncomputable section

/-- The scalar norm of the frozen standardized source output. -/
@[irreducible]
noncomputable def sourceInitialAmplitudeOutputL2Norm
    {n r : ℕ} (e : NonAmplitudeEnvironment n r)
    (xi : InitialAmplitudeEuclideanSpace n) : ℝ :=
  ‖sourceInitialAmplitudeOutputL2HilbertEuclideanContinuousLinearMap e xi‖

/-- Unfolding lemma for the scalar source-output norm. -/
theorem sourceInitialAmplitudeOutputL2Norm_eq
    {n r : ℕ} (e : NonAmplitudeEnvironment n r)
    (xi : InitialAmplitudeEuclideanSpace n) :
    sourceInitialAmplitudeOutputL2Norm e xi =
      ‖sourceInitialAmplitudeOutputL2HilbertEuclideanContinuousLinearMap e xi‖ := by
  with_unfolding_all rfl

/-- The source-output norm event in the actual initialized experiment. -/
def initializationSourceInitialAmplitudeOutputL2NormTailEvent
    (n r : ℕ) (radius : ℝ) : Set (InitializationCoordinate n r → ℝ) :=
  {z | radius ≤ sourceInitialAmplitudeOutputL2Norm
    (nonAmplitudeEnvironmentTuple n r z)
    (initializationStandardizedOutputAmplitudeEuclideanVector n r z)}

/-- The conditional kernel of the scalar source-output norm, given the full
non-amplitude environment. -/
noncomputable def initializationSourceInitialAmplitudeOutputL2NormConditionalKernel
    (n r : ℕ) : Kernel (NonAmplitudeEnvironment n r) ℝ :=
  ((Kernel.id ×ₖ Kernel.const (NonAmplitudeEnvironment n r)
    ((initializationProbabilitySpace n r :
      Measure (InitializationCoordinate n r → ℝ)).map
      (initializationStandardizedOutputAmplitudeEuclideanVector n r))).map
    (fun ex : NonAmplitudeEnvironment n r × InitialAmplitudeEuclideanSpace n ↦
      sourceInitialAmplitudeOutputL2Norm ex.1 ex.2))

/-- A jointly measurable source-output norm has its literal conditional law. -/
theorem initialization_sourceInitialAmplitudeOutputL2Norm_hasCondDistrib
    (n r : ℕ) (hsourceMeasurable : Measurable
      (fun ex : NonAmplitudeEnvironment n r × InitialAmplitudeEuclideanSpace n ↦
        sourceInitialAmplitudeOutputL2Norm ex.1 ex.2)) :
    HasCondDistrib
      (fun z : InitializationCoordinate n r → ℝ ↦
        sourceInitialAmplitudeOutputL2Norm (nonAmplitudeEnvironmentTuple n r z)
          (initializationStandardizedOutputAmplitudeEuclideanVector n r z))
      (nonAmplitudeEnvironmentTuple n r)
      (initializationSourceInitialAmplitudeOutputL2NormConditionalKernel n r)
      (initializationProbabilitySpace n r :
        Measure (InitializationCoordinate n r → ℝ)) := by
  have hEnvironment : Measurable (nonAmplitudeEnvironmentTuple n r) := by
    unfold nonAmplitudeEnvironmentTuple
    exact measurable_pi_lambda _ fun j ↦ measurable_pi_apply (j : InitializationCoordinate n r)
  have hPhysical : Measurable (initializationOutputAmplitudeVector n r) := by
    change Measurable (fun z : InitializationCoordinate n r → ℝ ↦
      fun k ↦ z (.outputAmplitude k))
    exact measurable_pi_lambda _ fun k ↦ measurable_pi_apply _
  have hStandardized : Measurable (initializationStandardizedOutputAmplitudeVector n r) :=
    (initialAmplitudeStandardizationContinuousLinearMap n).continuous.measurable.comp hPhysical
  have hAmplitude : Measurable (initializationStandardizedOutputAmplitudeEuclideanVector n r) :=
    (EuclideanSpace.equiv (Fin n) ℝ).symm.toContinuousLinearMap.continuous.measurable.comp
      hStandardized
  have hindependent :=
    initialization_standardizedOutputAmplitudeEuclideanVector_indepFun_nonAmplitudeEnvironmentTuple
      n r
  simpa only [initializationSourceInitialAmplitudeOutputL2NormConditionalKernel] using
    IndepFun.hasCondDistrib_parametric_map
      hindependent
      hEnvironment hAmplitude
      (fun ex : NonAmplitudeEnvironment n r × InitialAmplitudeEuclideanSpace n ↦
        sourceInitialAmplitudeOutputL2Norm ex.1 ex.2)
      hsourceMeasurable

/-- The literal initialized source-output norm has the same dimension-free
quadratic Markov tail as every frozen environment. -/
theorem measureReal_initializationSourceInitialAmplitudeOutputL2NormTailEvent_le
    (n r : ℕ) (hn : n ≠ 0)
    (hsourceMeasurable : Measurable
      (fun ex : NonAmplitudeEnvironment n r × InitialAmplitudeEuclideanSpace n ↦
        sourceInitialAmplitudeOutputL2Norm ex.1 ex.2))
    {radius : ℝ} (hradius : 0 < radius) :
    (initializationProbabilitySpace n r :
      Measure (InitializationCoordinate n r → ℝ)).real
      (initializationSourceInitialAmplitudeOutputL2NormTailEvent n r radius) ≤
      (1 / 3 : ℝ) / radius ^ 2 := by
  let μ : Measure (InitializationCoordinate n r → ℝ) := initializationProbabilitySpace n r
  let X := nonAmplitudeEnvironmentTuple n r
  let Y := fun z : InitializationCoordinate n r → ℝ ↦
    sourceInitialAmplitudeOutputL2Norm (X z)
      (initializationStandardizedOutputAmplitudeEuclideanVector n r z)
  let κ := initializationSourceInitialAmplitudeOutputL2NormConditionalKernel n r
  let B : Set ℝ := Set.Ici radius
  let c : ℝ≥0∞ := ENNReal.ofReal ((1 / 3 : ℝ) / radius ^ 2)
  have hAmplitude : Measurable (initializationStandardizedOutputAmplitudeEuclideanVector n r) := by
    have hPhysical : Measurable (initializationOutputAmplitudeVector n r) := by
      change Measurable (fun z : InitializationCoordinate n r → ℝ ↦
        fun k ↦ z (.outputAmplitude k))
      exact measurable_pi_lambda _ fun k ↦ measurable_pi_apply _
    exact (EuclideanSpace.equiv (Fin n) ℝ).symm.toContinuousLinearMap.continuous.measurable.comp
      ((initialAmplitudeStandardizationContinuousLinearMap n).continuous.measurable.comp hPhysical)
  let _ : IsProbabilityMeasure μ := by
    dsimp [μ]
    infer_instance
  let _ : IsProbabilityMeasure
      (μ.map (initializationStandardizedOutputAmplitudeEuclideanVector n r)) :=
    Measure.isProbabilityMeasure_map hAmplitude.aemeasurable
  have hcond : HasCondDistrib Y X κ μ := by
    simpa only [Y, X, κ, μ] using
      initialization_sourceInitialAmplitudeOutputL2Norm_hasCondDistrib n r hsourceMeasurable
  have hκdef : κ = initializationSourceInitialAmplitudeOutputL2NormConditionalKernel n r := rfl
  let _ : IsMarkovKernel κ := by
    rw [hκdef, initializationSourceInitialAmplitudeOutputL2NormConditionalKernel]
    exact Kernel.IsMarkovKernel.map _ hsourceMeasurable
  let _ : IsSFiniteKernel κ := by infer_instance
  have hB : MeasurableSet B := measurableSet_Ici
  have hkernel : ∀ e ∈ (Set.univ : Set (NonAmplitudeEnvironment n r)), κ e B ≤ c := by
    intro e _
    have hfixedMeasurable : Measurable
        (fun xi : InitialAmplitudeEuclideanSpace n ↦ sourceInitialAmplitudeOutputL2Norm e xi) :=
      hsourceMeasurable.comp (measurable_const.prodMk measurable_id)
    change κ e B ≤ c
    rw [hκdef, initializationSourceInitialAmplitudeOutputL2NormConditionalKernel,
      Kernel.map_apply' _ hsourceMeasurable e hB,
      Kernel.id_prod_apply' _ e (hsourceMeasurable hB), Kernel.const_apply]
    change (μ.map (initializationStandardizedOutputAmplitudeEuclideanVector n r))
      ((fun xi ↦ sourceInitialAmplitudeOutputL2Norm e xi) ⁻¹' Set.Ici radius) ≤ c
    rw [Measure.map_apply hAmplitude (hfixedMeasurable measurableSet_Ici)]
    change μ {z | radius ≤ sourceInitialAmplitudeOutputL2Norm e
      (initializationStandardizedOutputAmplitudeEuclideanVector n r z)} ≤ c
    unfold sourceInitialAmplitudeOutputL2Norm
    rw [← MeasureTheory.ofReal_measureReal]
    exact ENNReal.ofReal_le_ofReal
      (measureReal_norm_sourceInitialAmplitudeOutput_ge_le_one_div_three_mul_sq
        hn e hradius)
  have hmeasure :=
    HasCondDistrib.measure_preimage_le_measure_map_compl_add_of_forall_on
      hcond (MeasurableSet.univ) hB hkernel
  have hmeasure' : μ (Y ⁻¹' B) ≤ c := by
    simpa only [Set.compl_univ, measure_empty, zero_add] using hmeasure
  have hnonneg : 0 ≤ (1 / 3 : ℝ) / radius ^ 2 := by positivity
  change μ.real (Y ⁻¹' B) ≤ (1 / 3 : ℝ) / radius ^ 2
  calc
    μ.real (Y ⁻¹' B) = (μ (Y ⁻¹' B)).toReal := rfl
    _ ≤ c.toReal := ENNReal.toReal_mono (by finiteness) hmeasure'
    _ = (1 / 3 : ℝ) / radius ^ 2 := ENNReal.toReal_ofReal hnonneg

/-- Conditional Gaussian concentration for the source-output synthesis.
After freezing the non-amplitude environment, its Hilbert--Schmidt mass is
at most one; integrating that uniform Gaussian tail costs no environment
exceptional event. -/
theorem measureReal_initializationSourceInitialAmplitudeOutputL2NormTailEvent_exp
    (n r : ℕ) (hn : n ≠ 0)
    (hsourceMeasurable : Measurable
      (fun ex : NonAmplitudeEnvironment n r × InitialAmplitudeEuclideanSpace n ↦
        sourceInitialAmplitudeOutputL2Norm ex.1 ex.2))
    {threshold : ℝ} (hthreshold : 0 ≤ threshold) :
    (initializationProbabilitySpace n r :
      Measure (InitializationCoordinate n r → ℝ)).real
      {z | Real.sqrt threshold ≤ sourceInitialAmplitudeOutputL2Norm
        (nonAmplitudeEnvironmentTuple n r z)
        (initializationStandardizedOutputAmplitudeEuclideanVector n r z)} ≤
      Real.exp (-(threshold / 2) + 1 / 3) := by
  let μ : Measure (InitializationCoordinate n r → ℝ) := initializationProbabilitySpace n r
  let X := nonAmplitudeEnvironmentTuple n r
  let amp := initializationStandardizedOutputAmplitudeEuclideanVector n r
  let Y := fun z : InitializationCoordinate n r → ℝ ↦
    sourceInitialAmplitudeOutputL2Norm (X z) (amp z)
  let κ := initializationSourceInitialAmplitudeOutputL2NormConditionalKernel n r
  let B : Set ℝ := Set.Ici (Real.sqrt threshold)
  let c : ℝ≥0∞ := ENNReal.ofReal (Real.exp (-(threshold / 2) + 1 / 3))
  have hAmplitude : Measurable amp := by
    have hPhysical : Measurable (initializationOutputAmplitudeVector n r) := by
      change Measurable (fun z : InitializationCoordinate n r → ℝ ↦
        fun k ↦ z (.outputAmplitude k))
      exact measurable_pi_lambda _ fun k ↦ measurable_pi_apply _
    exact (EuclideanSpace.equiv (Fin n) ℝ).symm.toContinuousLinearMap.continuous.measurable.comp
      ((initialAmplitudeStandardizationContinuousLinearMap n).continuous.measurable.comp hPhysical)
  let _ : IsProbabilityMeasure μ := by
    dsimp [μ]
    infer_instance
  let _ : IsProbabilityMeasure (μ.map amp) :=
    Measure.isProbabilityMeasure_map hAmplitude.aemeasurable
  have hcond : HasCondDistrib Y X κ μ := by
    simpa only [Y, X, κ, μ] using
      initialization_sourceInitialAmplitudeOutputL2Norm_hasCondDistrib n r hsourceMeasurable
  have hκdef : κ = initializationSourceInitialAmplitudeOutputL2NormConditionalKernel n r := rfl
  let _ : IsMarkovKernel κ := by
    rw [hκdef, initializationSourceInitialAmplitudeOutputL2NormConditionalKernel]
    exact Kernel.IsMarkovKernel.map _ hsourceMeasurable
  let _ : IsSFiniteKernel κ := by infer_instance
  have hB : MeasurableSet B := measurableSet_Ici
  have hkernel : ∀ e ∈ (Set.univ : Set (NonAmplitudeEnvironment n r)), κ e B ≤ c := by
    intro e _
    let S : InitialAmplitudeEuclideanSpace n →L[ℝ] Lp ℝ 2 normalizedIntervalMeasure :=
      sourceInitialAmplitudeOutputL2HilbertEuclideanContinuousLinearMap e
    have hS : ∑ k : Fin n,
        ‖S (EuclideanSpace.basisFun (Fin n) ℝ k)‖ ^ 2 ≤ 1 := by
      simpa only [S] using sum_norm_sq_sourceInitialAmplitudeOutput_basisFun_le_one hn e
    have hfixedMeasurable : Measurable
        (fun xi : InitialAmplitudeEuclideanSpace n ↦ sourceInitialAmplitudeOutputL2Norm e xi) :=
      hsourceMeasurable.comp (measurable_const.prodMk measurable_id)
    change κ e B ≤ c
    rw [hκdef, initializationSourceInitialAmplitudeOutputL2NormConditionalKernel,
      Kernel.map_apply' _ hsourceMeasurable e hB,
      Kernel.id_prod_apply' _ e (hsourceMeasurable hB), Kernel.const_apply]
    change (μ.map amp) ((fun xi ↦ sourceInitialAmplitudeOutputL2Norm e xi) ⁻¹' B) ≤ c
    rw [Measure.map_apply hAmplitude (hfixedMeasurable measurableSet_Ici)]
    change μ {z | Real.sqrt threshold ≤ sourceInitialAmplitudeOutputL2Norm e (amp z)} ≤ c
    unfold sourceInitialAmplitudeOutputL2Norm
    change μ {z | Real.sqrt threshold ≤ ‖S (amp z)‖} ≤ c
    have htail : μ.real {z | threshold ≤ ‖S (amp z)‖ ^ 2} ≤
        Real.exp (-(threshold / 2) + 1 / 3) := by
      simpa only [μ, amp] using
        measureReal_norm_sq_standardizedOutputAmplitude_synthesis_ge_exp S hn hS threshold
    have hsubset : {z | Real.sqrt threshold ≤ ‖S (amp z)‖} ⊆
        {z | threshold ≤ ‖S (amp z)‖ ^ 2} := by
      intro z hz
      have hpow : (Real.sqrt threshold) ^ 2 ≤ ‖S (amp z)‖ ^ 2 :=
        pow_le_pow_left₀ (Real.sqrt_nonneg _) hz 2
      rw [Real.sq_sqrt hthreshold] at hpow
      exact hpow
    rw [← MeasureTheory.ofReal_measureReal]
    exact ENNReal.ofReal_le_ofReal (measureReal_mono hsubset |>.trans htail)
  have hmeasure :=
    HasCondDistrib.measure_preimage_le_measure_map_compl_add_of_forall_on
      hcond (MeasurableSet.univ) hB hkernel
  have hmeasure' : μ (Y ⁻¹' B) ≤ c := by
    simpa only [Set.compl_univ, measure_empty, zero_add] using hmeasure
  change μ.real (Y ⁻¹' B) ≤ Real.exp (-(threshold / 2) + 1 / 3)
  calc
    μ.real (Y ⁻¹' B) = (μ (Y ⁻¹' B)).toReal := rfl
    _ ≤ c.toReal := ENNReal.toReal_mono (by finiteness) hmeasure'
    _ = Real.exp (-(threshold / 2) + 1 / 3) := by
      rw [ENNReal.toReal_ofReal]
      positivity

end

end MMNNTrain
