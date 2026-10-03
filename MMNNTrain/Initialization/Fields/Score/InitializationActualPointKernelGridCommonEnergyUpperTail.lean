import MMNNTrain.Initialization.Fields.Score.InitializationActualPointScoreCommonSectionAtlas
import MMNNTrain.Initialization.Fields.Score.InitializationEnvironmentDependentFrozenHiddenTaylorEnergyUpper
import MMNNTrain.Initialization.Fields.FrozenResidual.InitializationFrozenResidualNormJointMeasurability
import MMNNTrain.Initialization.Conditioning.Amplitudes.InitializationStandardizedOutputAmplitudeTails

/-!
# Shared upper-energy event for a finite point-kernel grid

The actual point-kernel common-section coefficient energy has the literal
amplitude-weighted coefficients. A coordinate cap on the standardized output
amplitudes and a cap on the unmultiplied residual-section norm therefore give
one upper-energy event shared by every node of a finite grid. The residual
multiplier costs the point section's uniform bound `2`; consequently the
energy ceiling is `4 * amplitudeCap^2 * residualCap^2`.
-/

namespace MMNNTrain

open MeasureTheory Set
open scoped ENNReal

noncomputable section

private theorem measurable_uncurry_outerWeightMatrixEnvironmentPointKernel
    (n r : ℕ) (x : ℝ) :
    Measurable (fun ex : OuterWeightMatrixEnvironment n r × ℝ ↦
      innerKernel
        (fixedParametersOfUniformFixedBlock (r := r)
          (uniformFixedBlockFromOuterWeightMatrixEnvironment n r ex.1)) x ex.2) := by
  have hfixed : Measurable (fun ex : OuterWeightMatrixEnvironment n r × ℝ ↦
      uniformFixedBlockFromOuterWeightMatrixEnvironment n r ex.1) :=
    (measurable_uniformFixedBlockFromOuterWeightMatrixEnvironment n r).comp measurable_fst
  have hfeature (j : Fin n) : Measurable (fun ex : OuterWeightMatrixEnvironment n r × ℝ ↦
      innerFeature
        (fixedParametersOfUniformFixedBlock (r := r)
          (uniformFixedBlockFromOuterWeightMatrixEnvironment n r ex.1)) j ex.2) :=
    measurable_uncurry_outerWeightMatrixEnvironmentInnerFeature n r j
  have hfeatureAt (j : Fin n) (y : ℝ) :
      Measurable (fun ex : OuterWeightMatrixEnvironment n r × ℝ ↦
        innerFeature
          (fixedParametersOfUniformFixedBlock (r := r)
            (uniformFixedBlockFromOuterWeightMatrixEnvironment n r ex.1)) j y) := by
    change Measurable (fun ex : OuterWeightMatrixEnvironment n r × ℝ ↦
      Real.sin ((uniformFixedBlockFromOuterWeightMatrixEnvironment n r ex.1).1 j * y +
        (uniformFixedBlockFromOuterWeightMatrixEnvironment n r ex.1).2.1 j))
    have hfrequency : Measurable (fun ex : OuterWeightMatrixEnvironment n r × ℝ ↦
        (uniformFixedBlockFromOuterWeightMatrixEnvironment n r ex.1).1 j) :=
      (measurable_pi_apply j).comp (measurable_fst.comp hfixed)
    have hphase : Measurable (fun ex : OuterWeightMatrixEnvironment n r × ℝ ↦
        (uniformFixedBlockFromOuterWeightMatrixEnvironment n r ex.1).2.1 j) :=
      (measurable_pi_apply j).comp (measurable_fst.comp (measurable_snd.comp hfixed))
    exact Real.continuous_sin.measurable.comp
      ((hfrequency.mul measurable_const).add hphase)
  unfold innerKernel innerKernelNumerator
  apply Measurable.mul measurable_const
  apply Measurable.add measurable_const
  apply Finset.measurable_sum
  intro j _
  exact (hfeatureAt j x).mul (hfeature j)

/-- The exposed event on which every point-kernel node in a finite grid has
common-section coefficient energy at most `4 * amplitudeCap^2 * residualCap^2`.
It is defined by the actual weighted coefficient energies, so its upper-bound
conclusion is exactly the `hupper` interface of the common-section atlas. -/
def initializationActualPointKernelGridCommonEnergyUpperEvent
    (n r m M : ℕ) (target : RealTrigPolynomial) (grid : Fin m → ℝ)
    (amplitudeCap residualCap : ℝ) :
    Set (OuterWeightMatrixEnvironment n r × (Fin n → Fin r → ℝ)) :=
  {ep | ∀ j : Fin m,
    initializationEnvironmentDependentFrozenCommonSectionCoefficientEnergy n r
      M target.eval
      (fun e ↦ initializationOuterWeightPointKernelScoreSectionFamily n r (grid j) e) ep ≤
        4 * amplitudeCap ^ 2 * residualCap ^ 2}

/-- The finite-grid common-energy upper event is measurable. -/
theorem measurableSet_initializationActualPointKernelGridCommonEnergyUpperEvent
    {n r m M : ℕ} (target : RealTrigPolynomial) (grid : Fin m → ℝ)
    (amplitudeCap residualCap : ℝ) :
    MeasurableSet (initializationActualPointKernelGridCommonEnergyUpperEvent
      n r m M target grid amplitudeCap residualCap) := by
  have hvmeas (j : Fin m) :
      ∀ i, Measurable (fun ex : OuterWeightMatrixEnvironment n r × ℝ ↦
        initializationOuterWeightPointKernelScoreSectionFamily n r (grid j) ex.1 i ex.2) := by
    intro i
    exact measurable_uncurry_outerWeightMatrixEnvironmentPointKernel n r (grid j)
  have henergy (j : Fin m) :
    Measurable (fun ep : OuterWeightMatrixEnvironment n r × (Fin n → Fin r → ℝ) ↦
        initializationEnvironmentDependentFrozenCommonSectionCoefficientEnergy n r M
          target.eval
          (fun e ↦ initializationOuterWeightPointKernelScoreSectionFamily n r (grid j) e)
          ep) :=
    measurable_initializationEnvironmentDependentFrozenCommonSectionCoefficientEnergy
      n r M
      (fun e ↦ initializationOuterWeightPointKernelScoreSectionFamily n r (grid j) e)
      target.continuous_eval (hvmeas j)
  have hnode (j : Fin m) : MeasurableSet
      {ep : OuterWeightMatrixEnvironment n r × (Fin n → Fin r → ℝ) |
        initializationEnvironmentDependentFrozenCommonSectionCoefficientEnergy n r M
          target.eval
          (fun e ↦ initializationOuterWeightPointKernelScoreSectionFamily n r (grid j) e)
          ep ≤ 4 * amplitudeCap ^ 2 * residualCap ^ 2} :=
    measurableSet_le (henergy j) measurable_const
  simpa only [initializationActualPointKernelGridCommonEnergyUpperEvent, Set.iInter_ofPred]
    using MeasurableSet.iInter hnode

/-- Membership in the finite-grid event supplies the exact shared `hupper`
premise required by the replicated-section common atlas. -/
theorem initializationActualPointKernelGridCommonEnergyUpperEvent_hupper
    {n r m M : ℕ} (target : RealTrigPolynomial) (grid : Fin m → ℝ)
    (amplitudeCap residualCap : ℝ)
    (ep : OuterWeightMatrixEnvironment n r × (Fin n → Fin r → ℝ))
    (hep : ep ∈ initializationActualPointKernelGridCommonEnergyUpperEvent
      n r m M target grid amplitudeCap residualCap) :
    ∀ j : Fin m,
      initializationEnvironmentDependentFrozenCommonSectionCoefficientEnergy n r M
        target.eval
        (fun e ↦ initializationOuterWeightPointKernelScoreSectionFamily n r (grid j) e) ep ≤
          4 * amplitudeCap ^ 2 * residualCap ^ 2 := by
  exact hep

private theorem norm_frozenPointSectionResidualL2_le_two_mul_unmultiplied
    {n r M : ℕ} (e : NonAmplitudeEnvironment n r) (xi : InitialAmplitudeEuclideanSpace n)
    (target : RealTrigPolynomial) (v : ℝ → ℝ) (hv : Continuous v)
    (hsection : ∀ y, |v y| ≤ 2) :
    ‖frozenHiddenTaylorConditionalResidualSectionL2 n r M e xi target.eval v
      target.continuous_eval hv‖ ≤
      2 * ‖frozenHiddenTaylorConditionalResidualSectionL2 n r M e xi target.eval
        (fun _ ↦ 1) target.continuous_eval continuous_const‖ := by
  let z := nonAmplitudeEnvironmentAmplitudeLift n r e (physicalInitialAmplitudeOfEuclidean xi)
  let E := outerWeightMatrixEnvironmentTuple n r z
  let A := initializationOuterWeightMatrix n r z
  change ‖outerWeightMatrixEnvironmentFrozenHiddenTaylorResidualSectionL2 n r M E A
      target.eval v target.continuous_eval hv‖ ≤
    2 * ‖outerWeightMatrixEnvironmentFrozenHiddenTaylorResidualSectionL2 n r M E A
      target.eval (fun _ ↦ 1) target.continuous_eval continuous_const‖
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [
    outerWeightMatrixEnvironmentFrozenHiddenTaylorResidualSectionL2_coeFn_ae
      n r M E A target.eval v target.continuous_eval hv,
    outerWeightMatrixEnvironmentFrozenHiddenTaylorResidualSectionL2_coeFn_ae
      n r M E A target.eval (fun _ ↦ 1) target.continuous_eval continuous_const]
      with y hvy hony
  rw [hvy, hony]
  simp only [outerWeightMatrixEnvironmentFrozenHiddenTaylorResidualSection,
    Real.norm_eq_abs, mul_one]
  calc
    |outerWeightMatrixEnvironmentFrozenHiddenTaylorResidual n r M E A target.eval y * v y| =
        |outerWeightMatrixEnvironmentFrozenHiddenTaylorResidual n r M E A target.eval y| *
          |v y| := abs_mul _ _
    _ ≤ |outerWeightMatrixEnvironmentFrozenHiddenTaylorResidual n r M E A target.eval y| * 2 :=
      mul_le_mul_of_nonneg_left (hsection y) (abs_nonneg _)
    _ = 2 * |outerWeightMatrixEnvironmentFrozenHiddenTaylorResidual n r M E A target.eval y| :=
      by ring

/-- The point-kernel common energy is bounded by the actual standardized
amplitude coordinate cap times the unmultiplied residual norm. This is an
upper bound for the true coefficients `a_k * ∫ residual * pointSection * cosine_k`;
it does not replace the amplitude-weighted Gram by an amplitude-linear one. -/
theorem initializationActualPointKernelCommonSectionEnergy_le_of_standardizedAndResidualCaps
    {n r M : ℕ} (hn : n ≠ 0) (z : InitializationCoordinate n r → ℝ)
    (target : RealTrigPolynomial) (x : ℝ) {amplitudeCap residualCap : ℝ}
    (hamplitudeCap : 0 ≤ amplitudeCap) (hresidualCap : 0 ≤ residualCap)
    (hamplitude : ∀ k : Fin n,
      |EuclideanSpace.equiv (Fin n) ℝ
        (initializationStandardizedOutputAmplitudeEuclideanVector n r z) k| ≤ amplitudeCap)
    (hresidual : ‖frozenHiddenTaylorConditionalResidualSectionL2 n r M
      (nonAmplitudeEnvironmentTuple n r z)
      (initializationStandardizedOutputAmplitudeEuclideanVector n r z) target.eval
      (fun _ ↦ 1) target.continuous_eval continuous_const‖ ≤ residualCap) :
    initializationEnvironmentDependentFrozenCommonSectionCoefficientEnergy n r M target.eval
      (initializationOuterWeightPointKernelScoreSectionFamily n r x)
      (outerWeightMatrixEnvironmentTuple n r z,
        (initializationOuterWeightMatrixEnvironmentHiddenTaylorProjectionPairFunctional
          n r M z).fst) ≤ 4 * amplitudeCap ^ 2 * residualCap ^ 2 := by
  let e := nonAmplitudeEnvironmentTuple n r z
  let xi := initializationStandardizedOutputAmplitudeEuclideanVector n r z
  let p := nonAmplitudeEnvironmentPointKernelCompactSection n r x e
  let v := uniformSineFeatureCompactDensityExtension p
  have hv : Continuous v := continuous_uniformSineFeatureCompactDensityExtension p
  have hsection : ∀ y, |v y| ≤ 2 := by
    intro y
    exact (abs_uniformSineFeatureCompactDensityExtension_le_norm p y).trans
      (norm_nonAmplitudeEnvironmentPointKernelCompactSection_le_two hn e x)
  have hresidualPoint :
      ‖frozenHiddenTaylorConditionalResidualSectionL2 n r M e xi target.eval v
        target.continuous_eval hv‖ ≤
      2 * ‖frozenHiddenTaylorConditionalResidualSectionL2 n r M e xi target.eval
        (fun _ ↦ 1) target.continuous_eval continuous_const‖ :=
    norm_frozenPointSectionResidualL2_le_two_mul_unmultiplied e xi target v hv hsection
  rw [initializationEnvironmentDependentFrozenCommonSectionCoefficientEnergy_pointKernel_eq
    hn z target.eval x]
  change frozenHiddenTaylorConditionalCoefficientEnergy n r M e
      (physicalInitialAmplitudeOfEuclidean xi) target.eval v ≤ _
  have hphysicalCap : ∀ k : Fin n,
      |Real.sqrt (n : ℝ) * physicalInitialAmplitudeOfEuclidean xi k| ≤ amplitudeCap := by
    intro k
    rw [← congrFun (euclideanAmplitude_eq_sqrt_physicalInitialAmplitudeOfEuclidean hn xi) k]
    exact hamplitude k
  have henergy := frozenHiddenTaylorConditionalCoefficientEnergy_le_of_standardized_cap
    (M := M)
    hn e (physicalInitialAmplitudeOfEuclidean xi) target.eval v target.continuous_eval hv
    hamplitudeCap hphysicalCap
  calc
    frozenHiddenTaylorConditionalCoefficientEnergy n r M e
        (physicalInitialAmplitudeOfEuclidean xi) target.eval v ≤
      amplitudeCap ^ 2 *
        ‖frozenHiddenTaylorConditionalResidualSectionL2 n r M e xi target.eval v
          target.continuous_eval hv‖ ^ 2 := by
            simpa only [frozenHiddenTaylorConditionalResidualSectionL2] using henergy
    _ ≤ amplitudeCap ^ 2 * (2 * residualCap) ^ 2 := by
      have hnorm := hresidualPoint.trans
        (mul_le_mul_of_nonneg_left hresidual (by norm_num : (0 : ℝ) ≤ 2))
      have hsq :
          ‖frozenHiddenTaylorConditionalResidualSectionL2 n r M e xi target.eval v
              target.continuous_eval hv‖ ^ 2 ≤ (2 * residualCap) ^ 2 :=
        (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (by norm_num) hresidualCap)).2 hnorm
      exact mul_le_mul_of_nonneg_left hsq (sq_nonneg amplitudeCap)
    _ = 4 * amplitudeCap ^ 2 * residualCap ^ 2 := by ring

/-- One shared exposed-event upper-tail bound for a finite point grid. Its
only analytic residual-tail input is for the unmultiplied residual norm, which
can be supplied by `measure_frozenResidualUnmultipliedNormFailure_le_of_goodEnvironment`.
The amplitude charge is the explicit finite union of standardized Gaussian
coordinate tails and is paid once, independently of grid size. -/
theorem measure_map_initializationActualPointKernelGridCommonEnergyUpperEvent_compl_le
    {n r m M : ℕ} (hn : n ≠ 0) (target : RealTrigPolynomial) (grid : Fin m → ℝ)
    {amplitudeCap residualCap : ℝ} (hamplitudeCap : 0 ≤ amplitudeCap)
    (hresidualCap : 0 ≤ residualCap) {residualCharge : ℝ≥0∞}
    (hresidualTail :
      (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
        {z | residualCap <
          ‖frozenHiddenTaylorConditionalResidualSectionL2 n r M
            (nonAmplitudeEnvironmentTuple n r z)
            (initializationStandardizedOutputAmplitudeEuclideanVector n r z) target.eval
            (fun _ ↦ 1) target.continuous_eval continuous_const‖} ≤ residualCharge) :
    ((initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).map
      (fun z ↦ (outerWeightMatrixEnvironmentTuple n r z,
        (initializationOuterWeightMatrixEnvironmentHiddenTaylorProjectionPairFunctional
          n r M z).fst)))
      (initializationActualPointKernelGridCommonEnergyUpperEvent n r m M target grid
        amplitudeCap residualCap)ᶜ ≤
      ENNReal.ofReal (∑ _k : Fin n,
        2 * Real.exp (-amplitudeCap ^ 2 / (2 * (1 / 3 : ℝ)))) + residualCharge := by
  let μ : Measure (InitializationCoordinate n r → ℝ) := initializationProbabilitySpace n r
  let X := fun z : InitializationCoordinate n r → ℝ ↦
    (outerWeightMatrixEnvironmentTuple n r z,
      (initializationOuterWeightMatrixEnvironmentHiddenTaylorProjectionPairFunctional
        n r M z).fst)
  let G := initializationActualPointKernelGridCommonEnergyUpperEvent
    n r m M target grid amplitudeCap residualCap
  let amplitudeBad := initializationAllStandardizedOutputAmplitudeAbsTailEvent
    n r amplitudeCap
  let residualBad : Set (InitializationCoordinate n r → ℝ) :=
    {z | residualCap <
      ‖frozenHiddenTaylorConditionalResidualSectionL2 n r M
        (nonAmplitudeEnvironmentTuple n r z)
        (initializationStandardizedOutputAmplitudeEuclideanVector n r z) target.eval
        (fun _ ↦ 1) target.continuous_eval continuous_const‖}
  have hX : Measurable X :=
    (measurable_outerWeightMatrixEnvironmentTuple n r).prodMk
      (measurable_fst.comp
        (measurable_initializationOuterWeightMatrixEnvironmentHiddenTaylorProjectionPairFunctional
          n r M))
  have hG : MeasurableSet G :=
    measurableSet_initializationActualPointKernelGridCommonEnergyUpperEvent
      target grid amplitudeCap residualCap
  have hcover : X ⁻¹' Gᶜ ⊆ amplitudeBad ∪ residualBad := by
    intro z hz
    by_cases hamp : z ∈ amplitudeBad
    · exact Or.inl hamp
    · by_cases hres : z ∈ residualBad
      · exact Or.inr hres
      · have hampCap : ∀ k : Fin n,
          |EuclideanSpace.equiv (Fin n) ℝ
            (initializationStandardizedOutputAmplitudeEuclideanVector n r z) k| ≤
              amplitudeCap := by
          intro k
          change |initializationStandardizedOutputAmplitudeVector n r z k| ≤ amplitudeCap
          exact abs_standardizedOutputAmplitude_le_of_not_mem_allTail n r z hamp k
        have hresCap : ‖frozenHiddenTaylorConditionalResidualSectionL2 n r M
            (nonAmplitudeEnvironmentTuple n r z)
            (initializationStandardizedOutputAmplitudeEuclideanVector n r z) target.eval
            (fun _ ↦ 1) target.continuous_eval continuous_const‖ ≤ residualCap :=
          le_of_not_gt (by simpa only [residualBad, Set.mem_setOf_eq] using hres)
        have hgood : X z ∈ G := by
          change ∀ j : Fin m,
            initializationEnvironmentDependentFrozenCommonSectionCoefficientEnergy n r M
              target.eval
              (fun e ↦ initializationOuterWeightPointKernelScoreSectionFamily
                n r (grid j) e) (X z) ≤ 4 * amplitudeCap ^ 2 * residualCap ^ 2
          intro j
          simpa only [X] using
            initializationActualPointKernelCommonSectionEnergy_le_of_standardizedAndResidualCaps
              hn z target (grid j) hamplitudeCap hresidualCap hampCap hresCap
        have hz' : X z ∉ G := by
          simpa only [Set.mem_preimage, Set.mem_compl_iff, G] using hz
        exact (hz' hgood).elim
  have hampReal := initialization_allStandardizedOutputAmplitude_absTail_measure_le
    n r hn hamplitudeCap
  have hamp : μ amplitudeBad ≤ ENNReal.ofReal (∑ _k : Fin n,
      2 * Real.exp (-amplitudeCap ^ 2 / (2 * (1 / 3 : ℝ)))) := by
    rw [← ofReal_measureReal]
    exact ENNReal.ofReal_le_ofReal hampReal
  have hmap : μ.map X Gᶜ = μ (X ⁻¹' Gᶜ) :=
    Measure.map_apply_of_aemeasurable hX.aemeasurable hG.compl
  calc
    μ.map X Gᶜ = μ (X ⁻¹' Gᶜ) := hmap
    _ ≤ μ (amplitudeBad ∪ residualBad) := measure_mono hcover
    _ ≤ μ amplitudeBad + μ residualBad := measure_union_le _ _
    _ ≤ ENNReal.ofReal (∑ _k : Fin n,
          2 * Real.exp (-amplitudeCap ^ 2 / (2 * (1 / 3 : ℝ)))) + residualCharge :=
      add_le_add hamp (by simpa only [residualBad, μ] using hresidualTail)

/-- The existing logarithmic residual-envelope theorem supplies the residual
charge in the shared point-grid upper tail. The event complement is charged
once for the scheduled non-amplitude environment and once for the residual
Gaussian synthesis; the standardized-amplitude union charge is also paid only
once, not once per grid node. -/
theorem measure_map_initializationActualPointKernelGridCommonEnergyUpperEvent_compl_le_logarithmic
    {n r m M N : ℕ} (hn : n ≠ 0) (target : RealTrigPolynomial) (grid : Fin m → ℝ)
    (amplitudeCap environmentBiasCap D deltaEnv : ℝ)
    (hamplitudeCap : 0 ≤ amplitudeCap) (henvironmentBiasCap : 0 ≤ environmentBiasCap)
    (hD : 0 ≤ D) (hlog : 1 < Real.log (n : ℝ)) :
    ((initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).map
      (fun z ↦ (outerWeightMatrixEnvironmentTuple n r z,
        (initializationOuterWeightMatrixEnvironmentHiddenTaylorProjectionPairFunctional
          n r M z).fst)))
      (initializationActualPointKernelGridCommonEnergyUpperEvent n r m M target grid
        amplitudeCap
        (environmentBiasCap + target.coefficientSum +
          frozenResidualNormLogarithmicRadius n D))ᶜ ≤
      ENNReal.ofReal (∑ _k : Fin n,
        2 * Real.exp (-amplitudeCap ^ 2 / (2 * (1 / 3 : ℝ)))) +
        ((initializationProbabilitySpace n r :
          Measure (InitializationCoordinate n r → ℝ)).map
            (nonAmplitudeEnvironmentTuple n r))
          (scheduledAdaptedChordGoodEnvironmentEvent n r M N deltaEnv environmentBiasCap)ᶜ +
        ENNReal.ofReal (logarithmicTailTolerance n D) := by
  have hresidual := measure_frozenResidualUnmultipliedNormFailure_le_of_goodEnvironment
    (r := r) (M := M) (N := N) hn target deltaEnv environmentBiasCap D
      henvironmentBiasCap hD hlog
  have hresidual' :
      (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
        {z | environmentBiasCap + target.coefficientSum +
          frozenResidualNormLogarithmicRadius n D <
          ‖frozenHiddenTaylorConditionalResidualSectionL2 n r M
            (nonAmplitudeEnvironmentTuple n r z)
            (initializationStandardizedOutputAmplitudeEuclideanVector n r z) target.eval
            (fun _ ↦ 1) target.continuous_eval continuous_const‖} ≤
      ((initializationProbabilitySpace n r :
        Measure (InitializationCoordinate n r → ℝ)).map
          (nonAmplitudeEnvironmentTuple n r))
        (scheduledAdaptedChordGoodEnvironmentEvent n r M N deltaEnv environmentBiasCap)ᶜ +
        ENNReal.ofReal (logarithmicTailTolerance n D) := by
    exact hresidual
  have hresidualCap : 0 ≤ environmentBiasCap + target.coefficientSum +
      frozenResidualNormLogarithmicRadius n D :=
    add_nonneg (add_nonneg henvironmentBiasCap target.coefficientSum_nonneg)
      (frozenResidualNormLogarithmicRadius_nonneg n D)
  simpa only [add_assoc] using
    (measure_map_initializationActualPointKernelGridCommonEnergyUpperEvent_compl_le
      hn target grid hamplitudeCap hresidualCap
      (residualCharge :=
        ((initializationProbabilitySpace n r :
          Measure (InitializationCoordinate n r → ℝ)).map
            (nonAmplitudeEnvironmentTuple n r))
            (scheduledAdaptedChordGoodEnvironmentEvent n r M N deltaEnv environmentBiasCap)ᶜ +
          ENNReal.ofReal (logarithmicTailTolerance n D)) hresidual')

end

end MMNNTrain
