import MMNNTrain.Scaffold.Probability.Conditioning.ConditionalKernelTailIntegrationOnEvent
import MMNNTrain.Initialization.Fields.Score.InitializationCompactifiedChordConditionalAmplitudeNormalForm
import MMNNTrain.Initialization.Fields.Score.InitializationEnvironmentDependentFrozenHiddenTaylorCommonSectionEnergyEvent
import MMNNTrain.Initialization.Fields.Score.InitializationEnvironmentDependentFrozenHiddenTaylorEnergyUpper
import MMNNTrain.Initialization.Fields.FrozenTaylor.InitializationFrozenHiddenTaylorConditionalCovarianceEnergyBridge

/-!
Conditional-law transport for the compactified-chord common coefficient energy.
The fiberwise polynomial tail remains an explicit premise.
-/

namespace MMNNTrain

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

noncomputable section

/-- At an amplitude lift, the literal compactified common coefficient energy
is the conditional coefficient energy with the physical amplitude supplied
explicitly. -/
theorem frozenCommonSectionEnergy_compactifiedChord_amplitudeLift_eq_conditional
    {n r M : ℕ} (e : NonAmplitudeEnvironment n r) (a : Fin n → ℝ)
    (target : ℝ → ℝ) (x y : ℝ) :
    initializationEnvironmentDependentFrozenCommonSectionCoefficientEnergy n r M target
        (outerWeightMatrixEnvironmentCompactifiedChordSectionFamily n r 5 x y)
        (outerWeightMatrixEnvironmentTuple n r
          (nonAmplitudeEnvironmentAmplitudeLift n r e a),
          (initializationOuterWeightMatrixEnvironmentHiddenTaylorProjectionPairFunctional n r M
            (nonAmplitudeEnvironmentAmplitudeLift n r e a)).fst) =
      frozenHiddenTaylorConditionalCoefficientEnergy n r M e a target
        (nonAmplitudeEnvironmentCompactifiedChordSection n r x y e) := by
  unfold initializationEnvironmentDependentFrozenCommonSectionCoefficientEnergy
    frozenHiddenTaylorConditionalCoefficientEnergy
    nonAmplitudeEnvironmentCompactifiedChordSection
  apply Finset.sum_congr rfl
  intro k _
  rw [initializationEnvironmentDependentFrozenCompactifiedChordCoefficient_eq_raw]
  rw [outerWeightMatrixEnvironmentCompactifiedChordSection_amplitudeLift_eq_nonAmplitudeLift]
  rw [frozenHiddenTaylorCoefficient_amplitudeLift_eq_conditional]

/-- The compactified conditional energy is the manuscript's exact
`⟪R_ξ f_ξ, f_ξ⟫` quadratic form.  In particular, an operator lower bound may
be established before it is evaluated at the amplitude-dependent residual. -/
theorem compactifiedChordConditionalCoefficientEnergy_eq_conditionalCosineCovariance
    {n r M : ℕ} (hn : n ≠ 0) (target : RealTrigPolynomial) (x y : ℝ)
    (e : NonAmplitudeEnvironment n r) (xi : InitialAmplitudeEuclideanSpace n) :
    compactifiedChordConditionalCoefficientEnergy n r M target x y e xi =
      inner ℝ (frozenHiddenTaylorConditionalStandardizedCosineCovariance n r M e xi
        (frozenHiddenTaylorConditionalResidualSectionL2 n r M e xi target.eval
          (nonAmplitudeEnvironmentCompactifiedChordSection n r x y e) target.continuous_eval
          (by
            unfold nonAmplitudeEnvironmentCompactifiedChordSection
            exact continuous_outerWeightMatrixEnvironmentCompactifiedChordSection n r x y
              (outerWeightMatrixEnvironmentTuple n r
                (nonAmplitudeEnvironmentLift n r e)))))
        (frozenHiddenTaylorConditionalResidualSectionL2 n r M e xi target.eval
          (nonAmplitudeEnvironmentCompactifiedChordSection n r x y e) target.continuous_eval
          (by
            unfold nonAmplitudeEnvironmentCompactifiedChordSection
            exact continuous_outerWeightMatrixEnvironmentCompactifiedChordSection n r x y
              (outerWeightMatrixEnvironmentTuple n r
                (nonAmplitudeEnvironmentLift n r e)))) := by
  unfold compactifiedChordConditionalCoefficientEnergy
  apply frozenHiddenTaylorConditionalCoefficientEnergy_eq_conditionalCosineCovariance
  exact hn

/-- A standardized Euclidean coordinate cap bounds the compactified conditional energy by the
square of the corresponding conditional residual-section norm. -/
theorem compactifiedChordConditionalCoefficientEnergy_le_of_standardized_cap
    {n r M : ℕ} (hn : n ≠ 0) (e : NonAmplitudeEnvironment n r)
    (xi : InitialAmplitudeEuclideanSpace n) (target : RealTrigPolynomial) (x y : ℝ) {B : ℝ}
    (hB : 0 ≤ B) (hcap : ∀ k, |EuclideanSpace.equiv (Fin n) ℝ xi k| ≤ B) :
    compactifiedChordConditionalCoefficientEnergy n r M target x y e xi ≤
      B ^ 2 * ‖frozenHiddenTaylorConditionalResidualSectionL2 n r M e xi target.eval
        (nonAmplitudeEnvironmentCompactifiedChordSection n r x y e) target.continuous_eval
        (by
          unfold nonAmplitudeEnvironmentCompactifiedChordSection
          exact continuous_outerWeightMatrixEnvironmentCompactifiedChordSection n r x y
            (outerWeightMatrixEnvironmentTuple n r (nonAmplitudeEnvironmentLift n r e)))‖ ^ 2 := by
  let v := nonAmplitudeEnvironmentCompactifiedChordSection n r x y e
  have hv : Continuous v := by
    unfold v nonAmplitudeEnvironmentCompactifiedChordSection
    exact continuous_outerWeightMatrixEnvironmentCompactifiedChordSection n r x y
      (outerWeightMatrixEnvironmentTuple n r (nonAmplitudeEnvironmentLift n r e))
  have hphysicalCap : ∀ k, |Real.sqrt (n : ℝ) * physicalInitialAmplitudeOfEuclidean xi k| ≤ B := by
    intro k
    rw [← congrFun (euclideanAmplitude_eq_sqrt_physicalInitialAmplitudeOfEuclidean hn xi) k]
    exact hcap k
  unfold compactifiedChordConditionalCoefficientEnergy
  simpa only [v, frozenHiddenTaylorConditionalResidualSectionL2] using
    frozenHiddenTaylorConditionalCoefficientEnergy_le_of_standardized_cap
      hn e (physicalInitialAmplitudeOfEuclidean xi) target.eval v target.continuous_eval hv hB
      hphysicalCap

/-- The literal common energy at initialization is the conditional energy at
the standardized output amplitude. -/
theorem initializationCommonSectionEnergy_compactifiedChord_eq_conditional
    {n r M : ℕ} (hn : n ≠ 0) (z : InitializationCoordinate n r → ℝ)
    (target : RealTrigPolynomial) (x y : ℝ) :
    initializationEnvironmentDependentFrozenCommonSectionCoefficientEnergy n r M target.eval
        (outerWeightMatrixEnvironmentCompactifiedChordSectionFamily n r 5 x y)
        (outerWeightMatrixEnvironmentTuple n r z,
          (initializationOuterWeightMatrixEnvironmentHiddenTaylorProjectionPairFunctional
            n r M z).fst) =
      compactifiedChordConditionalCoefficientEnergy n r M target x y
        (nonAmplitudeEnvironmentTuple n r z)
        (initializationStandardizedOutputAmplitudeEuclideanVector n r z) := by
  unfold compactifiedChordConditionalCoefficientEnergy
  let e : NonAmplitudeEnvironment n r := nonAmplitudeEnvironmentTuple n r z
  let a : Fin n → ℝ := initializationOutputAmplitudeVector n r z
  let xi : InitialAmplitudeEuclideanSpace n :=
    initializationStandardizedOutputAmplitudeEuclideanVector n r z
  have hpos : 0 < (n : ℝ) := by
    exact_mod_cast Nat.pos_of_ne_zero hn
  have hsqrt : Real.sqrt (n : ℝ) ≠ 0 := ne_of_gt (Real.sqrt_pos.2 hpos)
  have hphysical : physicalInitialAmplitudeOfEuclidean xi = a := by
    unfold physicalInitialAmplitudeOfEuclidean
    dsimp only [xi]
    rw [initializationStandardizedOutputAmplitudeEuclideanVector,
      (EuclideanSpace.equiv (Fin n) ℝ).apply_symm_apply]
    simp [a, initializationStandardizedOutputAmplitudeVector,
      initialAmplitudeStandardizationContinuousLinearMap, smul_smul, hsqrt]
  have hreconstruct : nonAmplitudeEnvironmentAmplitudeLift n r e a = z := by
    simpa only [e, a] using (nonAmplitudeEnvironmentAmplitudeLift_reconstruct z)
  change
    initializationEnvironmentDependentFrozenCommonSectionCoefficientEnergy n r M target.eval
        (outerWeightMatrixEnvironmentCompactifiedChordSectionFamily n r 5 x y)
        (outerWeightMatrixEnvironmentTuple n r z,
          (initializationOuterWeightMatrixEnvironmentHiddenTaylorProjectionPairFunctional
            n r M z).fst) =
      frozenHiddenTaylorConditionalCoefficientEnergy n r M e
        (physicalInitialAmplitudeOfEuclidean xi) target.eval
        (nonAmplitudeEnvironmentCompactifiedChordSection n r x y e)
  calc
    initializationEnvironmentDependentFrozenCommonSectionCoefficientEnergy n r M target.eval
        (outerWeightMatrixEnvironmentCompactifiedChordSectionFamily n r 5 x y)
        (outerWeightMatrixEnvironmentTuple n r z,
          (initializationOuterWeightMatrixEnvironmentHiddenTaylorProjectionPairFunctional
            n r M z).fst) =
        initializationEnvironmentDependentFrozenCommonSectionCoefficientEnergy n r M target.eval
          (outerWeightMatrixEnvironmentCompactifiedChordSectionFamily n r 5 x y)
          (outerWeightMatrixEnvironmentTuple n r
            (nonAmplitudeEnvironmentAmplitudeLift n r e a),
            (initializationOuterWeightMatrixEnvironmentHiddenTaylorProjectionPairFunctional
              n r M (nonAmplitudeEnvironmentAmplitudeLift n r e a)).fst) := by
          rw [hreconstruct]
    _ = frozenHiddenTaylorConditionalCoefficientEnergy n r M e a target.eval
          (nonAmplitudeEnvironmentCompactifiedChordSection n r x y e) :=
      frozenCommonSectionEnergy_compactifiedChord_amplitudeLift_eq_conditional e a target.eval x y
    _ = frozenHiddenTaylorConditionalCoefficientEnergy n r M e
          (physicalInitialAmplitudeOfEuclidean xi) target.eval
          (nonAmplitudeEnvironmentCompactifiedChordSection n r x y e) := by
          rw [hphysical]

/-- The compactified conditional energy is jointly Borel measurable in the
exposed non-amplitude environment and standardized amplitude coordinate. -/
theorem measurable_uncurry_compactifiedChordConditionalCoefficientEnergy
    (n r M : ℕ) (target : RealTrigPolynomial) (x y : ℝ) :
    Measurable (fun ex : NonAmplitudeEnvironment n r × InitialAmplitudeEuclideanSpace n ↦
      compactifiedChordConditionalCoefficientEnergy n r M target x y ex.1 ex.2) := by
  have hphysical : Measurable (fun ex :
      NonAmplitudeEnvironment n r × InitialAmplitudeEuclideanSpace n ↦
      physicalInitialAmplitudeOfEuclidean ex.2) :=
    measurable_physicalInitialAmplitudeOfEuclidean.comp measurable_snd
  have hlift : Measurable (fun ex :
      NonAmplitudeEnvironment n r × InitialAmplitudeEuclideanSpace n ↦
      nonAmplitudeEnvironmentAmplitudeLift n r ex.1
        (physicalInitialAmplitudeOfEuclidean ex.2)) :=
    (measurable_nonAmplitudeEnvironmentAmplitudeLift n r).comp
      (measurable_fst.prodMk hphysical)
  have hep : Measurable (fun z : InitializationCoordinate n r → ℝ ↦
      (outerWeightMatrixEnvironmentTuple n r z,
        (initializationOuterWeightMatrixEnvironmentHiddenTaylorProjectionPairFunctional
          n r M z).fst)) :=
    (measurable_outerWeightMatrixEnvironmentTuple n r).prodMk
      (measurable_fst.comp
        (measurable_initializationOuterWeightMatrixEnvironmentHiddenTaylorProjectionPairFunctional
          n r M))
  have hraw : Measurable (fun z : InitializationCoordinate n r → ℝ ↦
      initializationEnvironmentDependentFrozenCommonSectionCoefficientEnergy n r M target.eval
        (outerWeightMatrixEnvironmentCompactifiedChordSectionFamily n r 5 x y)
        (outerWeightMatrixEnvironmentTuple n r z,
          (initializationOuterWeightMatrixEnvironmentHiddenTaylorProjectionPairFunctional
            n r M z).fst)) :=
    (measurable_initializationEnvironmentDependentFrozenCommonSectionCoefficientEnergy n r M
      (outerWeightMatrixEnvironmentCompactifiedChordSectionFamily n r 5 x y)
      target.continuous_eval
      (fun j ↦ measurable_outerWeightMatrixEnvironmentCompactifiedChordSectionFamily
        n r 5 x y j)).comp hep
  have hformula :
      (fun ex : NonAmplitudeEnvironment n r × InitialAmplitudeEuclideanSpace n ↦
        compactifiedChordConditionalCoefficientEnergy n r M target x y ex.1 ex.2) =
        fun ex ↦
          initializationEnvironmentDependentFrozenCommonSectionCoefficientEnergy n r M target.eval
            (outerWeightMatrixEnvironmentCompactifiedChordSectionFamily n r 5 x y)
            (outerWeightMatrixEnvironmentTuple n r
              (nonAmplitudeEnvironmentAmplitudeLift n r ex.1
                (physicalInitialAmplitudeOfEuclidean ex.2)),
              (initializationOuterWeightMatrixEnvironmentHiddenTaylorProjectionPairFunctional
                n r M (nonAmplitudeEnvironmentAmplitudeLift n r ex.1
                  (physicalInitialAmplitudeOfEuclidean ex.2))).fst) := by
    funext ex
    exact
      (frozenCommonSectionEnergy_compactifiedChord_amplitudeLift_eq_conditional
        ex.1 (physicalInitialAmplitudeOfEuclidean ex.2) target.eval x y).symm
  rw [hformula]
  exact hraw.comp hlift

/-- The conditional kernel of the compactified common coefficient energy,
given the full non-amplitude environment. -/
noncomputable def initializationCompactifiedChordConditionalCoefficientEnergyKernel
    (target : RealTrigPolynomial) (n r M : ℕ) (x y : ℝ) :
    Kernel (NonAmplitudeEnvironment n r) ℝ :=
  ((Kernel.id ×ₖ Kernel.const (NonAmplitudeEnvironment n r)
    ((initializationProbabilitySpace n r :
      Measure (InitializationCoordinate n r → ℝ)).map
      (initializationStandardizedOutputAmplitudeEuclideanVector n r))).map
    (fun ex : NonAmplitudeEnvironment n r × InitialAmplitudeEuclideanSpace n ↦
      compactifiedChordConditionalCoefficientEnergy n r M target x y ex.1 ex.2))

/-- The conditional compactified energy has the kernel obtained by mapping
the independent standardized output-amplitude law through its exact polynomial. -/
theorem initialization_compactifiedChordConditionalCoefficientEnergy_hasCondDistrib
    (target : RealTrigPolynomial) (n r M : ℕ) (x y : ℝ) :
    HasCondDistrib
      (fun z : InitializationCoordinate n r → ℝ ↦
        compactifiedChordConditionalCoefficientEnergy n r M target x y
          (nonAmplitudeEnvironmentTuple n r z)
          (initializationStandardizedOutputAmplitudeEuclideanVector n r z))
      (nonAmplitudeEnvironmentTuple n r)
      (initializationCompactifiedChordConditionalCoefficientEnergyKernel target n r M x y)
      (initializationProbabilitySpace n r :
        Measure (InitializationCoordinate n r → ℝ)) := by
  have henvironment : Measurable (nonAmplitudeEnvironmentTuple n r) := by
    unfold nonAmplitudeEnvironmentTuple
    exact measurable_pi_lambda _ fun j ↦ measurable_pi_apply (j : InitializationCoordinate n r)
  have hamp : Measurable (initializationStandardizedOutputAmplitudeEuclideanVector n r) := by
    have hphysical : Measurable (initializationOutputAmplitudeVector n r) := by
      change Measurable (fun z : InitializationCoordinate n r → ℝ ↦
        fun k ↦ z (.outputAmplitude k))
      exact measurable_pi_lambda _ fun k ↦ measurable_pi_apply _
    have hstandardized : Measurable (initializationStandardizedOutputAmplitudeVector n r) :=
      (initialAmplitudeStandardizationContinuousLinearMap n).continuous.measurable.comp hphysical
    exact (EuclideanSpace.equiv (Fin n) ℝ).symm.toContinuousLinearMap.continuous.measurable.comp
      hstandardized
  have hindep : IndepFun (initializationStandardizedOutputAmplitudeEuclideanVector n r)
      (nonAmplitudeEnvironmentTuple n r)
      (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)) := by
    let L : (Fin n → ℝ) →L[ℝ] InitialAmplitudeEuclideanSpace n :=
      (EuclideanSpace.equiv (Fin n) ℝ).symm.toContinuousLinearMap.comp
        (initialAmplitudeStandardizationContinuousLinearMap n)
    have h := (initialization_outputAmplitudeVector_indepFun_nonAmplitudeEnvironmentTuple n r).comp
      L.continuous.measurable measurable_id
    refine h.congr (Filter.Eventually.of_forall ?_) (Filter.Eventually.of_forall fun _ => rfl)
    intro z
    rfl
  simpa only [initializationCompactifiedChordConditionalCoefficientEnergyKernel] using
    IndepFun.hasCondDistrib_parametric_map hindep
      henvironment hamp
      (fun ex : NonAmplitudeEnvironment n r × InitialAmplitudeEuclideanSpace n ↦
        compactifiedChordConditionalCoefficientEnergy n r M target x y ex.1 ex.2)
      (measurable_uncurry_compactifiedChordConditionalCoefficientEnergy n r M target x y)

/-- A fiberwise event estimate for the exact conditional compactified energy
transports to initialization after charging only an environment-event complement. -/
theorem measure_compactifiedChordConditionalCoefficientEnergy_preimage_le_of_on
    (target : RealTrigPolynomial) (n r M : ℕ) (x y : ℝ)
    (E : Set (NonAmplitudeEnvironment n r)) (hE : MeasurableSet E)
    (B : Set ℝ) (hB : MeasurableSet B) {c : ℝ≥0∞}
    (hfiber : ∀ e ∈ E,
      ((initializationProbabilitySpace n r :
        Measure (InitializationCoordinate n r → ℝ)).map
        (initializationStandardizedOutputAmplitudeEuclideanVector n r))
        ((fun xi ↦
          compactifiedChordConditionalCoefficientEnergy n r M target x y e xi) ⁻¹' B) ≤ c) :
    (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
      ((fun z ↦ compactifiedChordConditionalCoefficientEnergy n r M target x y
        (nonAmplitudeEnvironmentTuple n r z)
        (initializationStandardizedOutputAmplitudeEuclideanVector n r z)) ⁻¹' B) ≤
      (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).map
        (nonAmplitudeEnvironmentTuple n r) Eᶜ + c := by
  let μ : Measure (InitializationCoordinate n r → ℝ) := initializationProbabilitySpace n r
  let X := nonAmplitudeEnvironmentTuple n r
  let Y := fun z : InitializationCoordinate n r → ℝ ↦
    compactifiedChordConditionalCoefficientEnergy n r M target x y
      (X z) (initializationStandardizedOutputAmplitudeEuclideanVector n r z)
  let κ := initializationCompactifiedChordConditionalCoefficientEnergyKernel target n r M x y
  have hamp : Measurable (initializationStandardizedOutputAmplitudeEuclideanVector n r) := by
    have hphysical : Measurable (initializationOutputAmplitudeVector n r) := by
      change Measurable (fun z : InitializationCoordinate n r → ℝ ↦
        fun k ↦ z (.outputAmplitude k))
      exact measurable_pi_lambda _ fun k ↦ measurable_pi_apply _
    exact (EuclideanSpace.equiv (Fin n) ℝ).symm.toContinuousLinearMap.continuous.measurable.comp
      ((initialAmplitudeStandardizationContinuousLinearMap n).continuous.measurable.comp hphysical)
  let _ : IsProbabilityMeasure μ := by
    dsimp [μ]
    infer_instance
  let _ : IsProbabilityMeasure
      (μ.map (initializationStandardizedOutputAmplitudeEuclideanVector n r)) :=
    Measure.isProbabilityMeasure_map hamp.aemeasurable
  let _ : IsProbabilityMeasure
      ((initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).map
        (initializationStandardizedOutputAmplitudeEuclideanVector n r)) :=
    Measure.isProbabilityMeasure_map hamp.aemeasurable
  have hcond : HasCondDistrib Y X κ μ := by
    simpa only [Y, X, κ, μ] using
      initialization_compactifiedChordConditionalCoefficientEnergy_hasCondDistrib target n r M x y
  have hκdef : κ =
      initializationCompactifiedChordConditionalCoefficientEnergyKernel target n r M x y := rfl
  let _ : IsMarkovKernel κ := by
    rw [hκdef, initializationCompactifiedChordConditionalCoefficientEnergyKernel]
    exact Kernel.IsMarkovKernel.map _
      (measurable_uncurry_compactifiedChordConditionalCoefficientEnergy n r M target x y)
  let _ : IsSFiniteKernel κ := by infer_instance
  have hkernel : ∀ e ∈ E, κ e B ≤ c := by
    intro e he
    rw [hκdef, initializationCompactifiedChordConditionalCoefficientEnergyKernel,
      Kernel.map_apply' _
        (measurable_uncurry_compactifiedChordConditionalCoefficientEnergy n r M target x y)
        e hB,
      Kernel.id_prod_apply' _ e
        ((measurable_uncurry_compactifiedChordConditionalCoefficientEnergy n r M target x y) hB),
      Kernel.const_apply]
    change (μ.map (initializationStandardizedOutputAmplitudeEuclideanVector n r))
      ((fun xi ↦ compactifiedChordConditionalCoefficientEnergy n r M target x y e xi) ⁻¹'
        B) ≤ c
    exact hfiber e he
  have hmeasure :=
    HasCondDistrib.measure_preimage_le_measure_map_compl_add_of_forall_on hcond hE hB hkernel
  change μ (Y ⁻¹' B) ≤ μ.map X Eᶜ + c at hmeasure
  simpa only [Y, X, μ] using hmeasure

/-- A fiberwise lower-tail estimate for the exact conditional compactified
energy transports to initialization after charging only an environment-event complement. -/
theorem measure_compactifiedChordConditionalCoefficientEnergy_le_of_on
    (target : RealTrigPolynomial) (n r M : ℕ) (x y : ℝ)
    (E : Set (NonAmplitudeEnvironment n r)) (hE : MeasurableSet E)
    {u : ℝ} {c : ℝ≥0∞}
    (hfiber : ∀ e ∈ E,
      ((initializationProbabilitySpace n r :
        Measure (InitializationCoordinate n r → ℝ)).map
        (initializationStandardizedOutputAmplitudeEuclideanVector n r))
        {xi | compactifiedChordConditionalCoefficientEnergy n r M target x y e xi ≤ u} ≤ c) :
    (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
      {z | compactifiedChordConditionalCoefficientEnergy n r M target x y
        (nonAmplitudeEnvironmentTuple n r z)
        (initializationStandardizedOutputAmplitudeEuclideanVector n r z) ≤ u} ≤
      (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).map
        (nonAmplitudeEnvironmentTuple n r) Eᶜ + c := by
  change (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
    ((fun z ↦ compactifiedChordConditionalCoefficientEnergy n r M target x y
      (nonAmplitudeEnvironmentTuple n r z)
      (initializationStandardizedOutputAmplitudeEuclideanVector n r z)) ⁻¹' Iic u) ≤ _
  apply measure_compactifiedChordConditionalCoefficientEnergy_preimage_le_of_on
    target n r M x y E hE (Iic u) measurableSet_Iic
  intro e he
  exact hfiber e he

/-- A fiberwise upper-tail estimate for the exact conditional compactified
energy transports to initialization after charging only an environment-event complement. -/
theorem measure_compactifiedChordConditionalCoefficientEnergy_lt_of_on
    (target : RealTrigPolynomial) (n r M : ℕ) (x y : ℝ)
    (E : Set (NonAmplitudeEnvironment n r)) (hE : MeasurableSet E)
    {u : ℝ} {c : ℝ≥0∞}
    (hfiber : ∀ e ∈ E,
      ((initializationProbabilitySpace n r :
        Measure (InitializationCoordinate n r → ℝ)).map
        (initializationStandardizedOutputAmplitudeEuclideanVector n r))
        {xi | u < compactifiedChordConditionalCoefficientEnergy n r M target x y e xi} ≤ c) :
    (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
      {z | u < compactifiedChordConditionalCoefficientEnergy n r M target x y
        (nonAmplitudeEnvironmentTuple n r z)
        (initializationStandardizedOutputAmplitudeEuclideanVector n r z)} ≤
      (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).map
        (nonAmplitudeEnvironmentTuple n r) Eᶜ + c := by
  change (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
    ((fun z ↦ compactifiedChordConditionalCoefficientEnergy n r M target x y
      (nonAmplitudeEnvironmentTuple n r z)
      (initializationStandardizedOutputAmplitudeEuclideanVector n r z)) ⁻¹' Ioi u) ≤ _
  apply measure_compactifiedChordConditionalCoefficientEnergy_preimage_le_of_on
    target n r M x y E hE (Ioi u) measurableSet_Ioi
  intro e he
  exact hfiber e he

/-- The preceding transport is the exact lower-tail ledger for the literal
raw compactified-chord common coefficient energy. -/
theorem
    measure_initializationCommonSectionEnergy_compactifiedChord_le_of_on
    {n r M : ℕ} (hn : n ≠ 0) (target : RealTrigPolynomial) (x y : ℝ)
    (E : Set (NonAmplitudeEnvironment n r)) (hE : MeasurableSet E)
    {u : ℝ} {c : ℝ≥0∞}
    (hfiber : ∀ e ∈ E,
      ((initializationProbabilitySpace n r :
        Measure (InitializationCoordinate n r → ℝ)).map
        (initializationStandardizedOutputAmplitudeEuclideanVector n r))
        {xi | compactifiedChordConditionalCoefficientEnergy n r M target x y e xi ≤ u} ≤ c) :
    (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
      {z | initializationEnvironmentDependentFrozenCommonSectionCoefficientEnergy n r M target.eval
        (outerWeightMatrixEnvironmentCompactifiedChordSectionFamily n r 5 x y)
        (outerWeightMatrixEnvironmentTuple n r z,
          (initializationOuterWeightMatrixEnvironmentHiddenTaylorProjectionPairFunctional
            n r M z).fst) ≤ u} ≤
      (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).map
        (nonAmplitudeEnvironmentTuple n r) Eᶜ + c := by
  have hconditional := measure_compactifiedChordConditionalCoefficientEnergy_le_of_on
    target n r M x y E hE hfiber
  convert hconditional using 1
  congr 1
  ext z
  change _ ≤ u ↔ _ ≤ u
  exact iff_of_eq <| congrArg (· ≤ u)
    (initializationCommonSectionEnergy_compactifiedChord_eq_conditional (M := M) hn z target x y)

/-- The preceding transport is the exact upper-tail ledger for the literal
raw compactified-chord common coefficient energy. -/
theorem measure_initializationCommonSectionEnergy_compactifiedChord_lt_of_on
    {n r M : ℕ} (hn : n ≠ 0) (target : RealTrigPolynomial) (x y : ℝ)
    (E : Set (NonAmplitudeEnvironment n r)) (hE : MeasurableSet E)
    {u : ℝ} {c : ℝ≥0∞}
    (hfiber : ∀ e ∈ E,
      ((initializationProbabilitySpace n r :
        Measure (InitializationCoordinate n r → ℝ)).map
        (initializationStandardizedOutputAmplitudeEuclideanVector n r))
        {xi | u < compactifiedChordConditionalCoefficientEnergy n r M target x y e xi} ≤ c) :
    (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
      {z | u <
        initializationEnvironmentDependentFrozenCommonSectionCoefficientEnergy n r M target.eval
        (outerWeightMatrixEnvironmentCompactifiedChordSectionFamily n r 5 x y)
        (outerWeightMatrixEnvironmentTuple n r z,
          (initializationOuterWeightMatrixEnvironmentHiddenTaylorProjectionPairFunctional
            n r M z).fst)} ≤
      (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).map
        (nonAmplitudeEnvironmentTuple n r) Eᶜ + c := by
  have hconditional := measure_compactifiedChordConditionalCoefficientEnergy_lt_of_on
    target n r M x y E hE hfiber
  convert hconditional using 1
  congr 1
  ext z
  change u < _ ↔ u < _
  exact iff_of_eq <| congrArg (fun q : ℝ ↦ u < q)
    (initializationCommonSectionEnergy_compactifiedChord_eq_conditional (M := M) hn z target x y)

/-- Combining the conditional lower-tail transport with any upper-tail bound
controls the literal compactified common-energy band complement. -/
theorem measure_preimage_compactifiedChordCommonEnergyBand_compl_le_of_on
    {n r M : ℕ} (hn : n ≠ 0) (target : RealTrigPolynomial) (x y : ℝ)
    (E : Set (NonAmplitudeEnvironment n r)) (hE : MeasurableSet E)
    {energyFloor energyCeiling : ℝ} {c d : ℝ≥0∞}
    (hfiber : ∀ e ∈ E,
      ((initializationProbabilitySpace n r :
        Measure (InitializationCoordinate n r → ℝ)).map
        (initializationStandardizedOutputAmplitudeEuclideanVector n r))
        {xi | compactifiedChordConditionalCoefficientEnergy n r M target x y e xi ≤
          energyFloor} ≤ c)
    (hupper :
      (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
        {z | energyCeiling <
          initializationEnvironmentDependentFrozenCommonSectionCoefficientEnergy n r M target.eval
            (outerWeightMatrixEnvironmentCompactifiedChordSectionFamily n r 5 x y)
            (outerWeightMatrixEnvironmentTuple n r z,
              (initializationOuterWeightMatrixEnvironmentHiddenTaylorProjectionPairFunctional
                n r M z).fst)} ≤ d) :
    (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
      ((fun z ↦
        (outerWeightMatrixEnvironmentTuple n r z,
          (initializationOuterWeightMatrixEnvironmentHiddenTaylorProjectionPairFunctional
            n r M z).fst)) ⁻¹'
        (initializationEnvironmentDependentFrozenCommonSectionEnergyBandEvent n r M target.eval
          (outerWeightMatrixEnvironmentCompactifiedChordSectionFamily n r 5 x y)
          energyFloor energyCeiling))ᶜ ≤
      (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).map
        (nonAmplitudeEnvironmentTuple n r) Eᶜ + c + d := by
  let P : Measure (InitializationCoordinate n r → ℝ) := initializationProbabilitySpace n r
  let F := fun z : InitializationCoordinate n r → ℝ ↦
    initializationEnvironmentDependentFrozenCommonSectionCoefficientEnergy n r M target.eval
      (outerWeightMatrixEnvironmentCompactifiedChordSectionFamily n r 5 x y)
      (outerWeightMatrixEnvironmentTuple n r z,
        (initializationOuterWeightMatrixEnvironmentHiddenTaylorProjectionPairFunctional
          n r M z).fst)
  let A :=
    (fun z : InitializationCoordinate n r → ℝ ↦
      (outerWeightMatrixEnvironmentTuple n r z,
        (initializationOuterWeightMatrixEnvironmentHiddenTaylorProjectionPairFunctional
          n r M z).fst)) ⁻¹'
    (initializationEnvironmentDependentFrozenCommonSectionEnergyBandEvent n r M target.eval
      (outerWeightMatrixEnvironmentCompactifiedChordSectionFamily n r 5 x y)
      energyFloor energyCeiling)
  have hlower : P {z | F z ≤ energyFloor} ≤
      P.map (nonAmplitudeEnvironmentTuple n r) Eᶜ + c := by
    simpa only [P, F] using
      measure_initializationCommonSectionEnergy_compactifiedChord_le_of_on
        hn target x y E hE hfiber
  have hupper' : P {z | energyCeiling < F z} ≤ d := by
    simpa only [P, F] using hupper
  have hsubset : Aᶜ ⊆ {z | F z ≤ energyFloor} ∪ {z | energyCeiling < F z} := by
    intro z hz
    change ¬ (energyFloor ≤ F z ∧ F z ≤ energyCeiling) at hz
    by_cases hfloor : energyFloor ≤ F z
    · right
      change energyCeiling < F z
      apply lt_of_not_ge
      intro hceiling
      exact hz ⟨hfloor, hceiling⟩
    · left
      exact le_of_lt (lt_of_not_ge hfloor)
  calc
    P Aᶜ ≤ P ({z | F z ≤ energyFloor} ∪ {z | energyCeiling < F z}) :=
      measure_mono hsubset
    _ ≤ P {z | F z ≤ energyFloor} + P {z | energyCeiling < F z} :=
      measure_union_le _ _
    _ ≤ (P.map (nonAmplitudeEnvironmentTuple n r) Eᶜ + c) + d :=
      add_le_add hlower hupper'
    _ = P.map (nonAmplitudeEnvironmentTuple n r) Eᶜ + c + d := by ring

end

end MMNNTrain
