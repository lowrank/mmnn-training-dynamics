import MMNNTrain.Initialization.Fields.Score.InitializationActualPointKernelGridCommonEnergyUpperTail

/-!
# Shared point-score energy-band tail with one upper-energy charge

Combine the existing point-kernel lower-energy atlas with the finite-grid
amplitude/residual upper-energy event.  The lower-energy and margin costs are
summed over grid points, but the upper-energy failure is paid once because the
upper event already controls every grid point simultaneously.
-/

namespace MMNNTrain

open MeasureTheory Set
open scoped ENNReal

noncomputable section

/-- Bound failure of the literal shared point-kernel energy band using the
point-kernel conditional lower-tail estimate and the shared standardized-
amplitude/residual upper event.  The upper-energy failure is charged once for
the whole grid, rather than once per node. -/
theorem measure_initializationActualPointScoreCommonSectionEnergyBandEvent_preimage_compl_le_of_sharedUpperEvent
    {n r m M : ℕ} (hn : n ≠ 0) (target : RealTrigPolynomial)
    (grid : Fin m → ℝ) (A : Set (NonAmplitudeEnvironment n r))
    (hA : MeasurableSet A)
    {covarianceRadius biasCap envelopeRadius energyFloor energyCeiling marginSigma u
      amplitudeCap residualCap : ℝ}
    (hcovarianceRadius : 0 < covarianceRadius) (hbiasCap : 0 ≤ biasCap)
    (hbias : ∀ e ∈ A,
      |outerWeightMatrixEnvironmentOutputBias n r
        (outerWeightMatrixEnvironmentTuple n r (nonAmplitudeEnvironmentLift n r e))| ≤
          biasCap)
    (henvelopeRadius : 0 < envelopeRadius) (hu : 0 ≤ u)
    (hbudget : energyFloor + covarianceRadius *
      ((biasCap + target.coefficientSum) * 2 + envelopeRadius) ^ 2 ≤ u ^ 2 / 3)
    (hmarginSigma : 0 < marginSigma)
    (hmargin : ∀ e ∈ A, ∀ j : Fin m,
      marginSigma ≤ LinearMap.singularValues
        (initializationFrozenHiddenTaylorPointKernelAdaptedAnalysisMap n r M e (grid j)) 4)
    (hamplitudeCap : 0 ≤ amplitudeCap) (hresidualCap : 0 ≤ residualCap)
    (henergyCeiling : energyCeiling = 4 * amplitudeCap ^ 2 * residualCap ^ 2)
    {residualCharge : ℝ≥0∞}
    (hresidualTail :
      (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
        {z | residualCap <
          ‖frozenHiddenTaylorConditionalResidualSectionL2 n r M
            (nonAmplitudeEnvironmentTuple n r z)
            (initializationStandardizedOutputAmplitudeEuclideanVector n r z)
            target.eval (fun _ ↦ 1) target.continuous_eval continuous_const‖} ≤
        residualCharge) :
    (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
      ((fun z ↦
        (outerWeightMatrixEnvironmentTuple n r z,
          (initializationOuterWeightMatrixEnvironmentHiddenTaylorProjectionPairFunctional
            n r M z).fst)) ⁻¹'
        initializationActualPointScoreCommonSectionEnergyBandEvent
          (n := n) (r := r) (M := M) target grid energyFloor energyCeiling)ᶜ ≤
      (((initializationProbabilitySpace n r :
        Measure (InitializationCoordinate n r → ℝ)).map
          (nonAmplitudeEnvironmentTuple n r)) Aᶜ) +
        ((Finset.univ : Finset (Fin m)).sum fun _j : Fin m =>
          (ENNReal.ofReal (((2 / 9 : ℝ) * (n : ℝ)⁻¹) / covarianceRadius ^ 2) +
            ENNReal.ofReal (((1 / 3 : ℝ) * 2 ^ 2) / envelopeRadius ^ 2) +
            (ENNReal.ofReal ((√(2 * Real.pi) * marginSigma)⁻¹) *
              ENNReal.ofReal (2 * u)) ^ 5)) +
        (ENNReal.ofReal (∑ _k : Fin n,
          2 * Real.exp (-amplitudeCap ^ 2 / (2 * (1 / 3 : ℝ)))) + residualCharge) := by
  let μ : Measure (InitializationCoordinate n r → ℝ) := initializationProbabilitySpace n r
  let X := nonAmplitudeEnvironmentTuple n r
  let exposed : (InitializationCoordinate n r → ℝ) →
      OuterWeightMatrixEnvironment n r × (Fin n → Fin r → ℝ) := fun z ↦
    (outerWeightMatrixEnvironmentTuple n r z,
      (initializationOuterWeightMatrixEnvironmentHiddenTaylorProjectionPairFunctional
        n r M z).fst)
  let band := initializationActualPointScoreCommonSectionEnergyBandEvent
    (n := n) (r := r) (M := M) target grid energyFloor energyCeiling
  let upper := initializationActualPointKernelGridCommonEnergyUpperEvent
    n r m M target grid amplitudeCap residualCap
  let lowInA : Set (InitializationCoordinate n r → ℝ) :=
    ⋃ j ∈ (Finset.univ : Finset (Fin m)),
      X ⁻¹' A ∩ {z | initializationPointKernelConditionalCoefficientEnergy n r M
        target (grid j) (X z)
        (initializationStandardizedOutputAmplitudeEuclideanVector n r z) ≤ energyFloor}
  let lowCost : ℝ≥0∞ :=
    ENNReal.ofReal (((2 / 9 : ℝ) * (n : ℝ)⁻¹) / covarianceRadius ^ 2) +
      ENNReal.ofReal (((1 / 3 : ℝ) * 2 ^ 2) / envelopeRadius ^ 2) +
      (ENNReal.ofReal ((√(2 * Real.pi) * marginSigma)⁻¹) *
        ENNReal.ofReal (2 * u)) ^ 5
  have hcond := initialization_standardizedOutputAmplitudeEuclideanVector_hasCondDistrib n r
  have hX : AEMeasurable X μ := by
    simpa only [X, μ] using hcond.aemeasurable_fst
  have hAcomp : μ (X ⁻¹' Aᶜ) = (μ.map X) Aᶜ := by
    rw [Measure.map_apply_of_aemeasurable hX hA.compl]
  have hexposed : Measurable exposed :=
    (measurable_outerWeightMatrixEnvironmentTuple n r).prodMk
      (measurable_fst.comp
        (measurable_initializationOuterWeightMatrixEnvironmentHiddenTaylorProjectionPairFunctional
          n r M))
  have henergy (z : InitializationCoordinate n r → ℝ) (j : Fin m) :
      initializationEnvironmentDependentFrozenCommonSectionCoefficientEnergy n r M
        target.eval (initializationOuterWeightPointKernelScoreSectionFamily n r (grid j))
          (exposed z) =
        initializationPointKernelConditionalCoefficientEnergy n r M target (grid j)
          (X z) (initializationStandardizedOutputAmplitudeEuclideanVector n r z) := by
    have h :=
      initializationEnvironmentDependentFrozenCommonSectionCoefficientEnergy_pointKernel_eq
        (n := n) (r := r) (M := M) hn z target.eval (grid j)
    simpa [initializationPointKernelConditionalCoefficientEnergy,
      frozenHiddenTaylorStandardizedConditionalCoefficientEnergy,
      frozenHiddenTaylorStandardizedConditionalCoefficient,
      frozenHiddenTaylorConditionalCoefficientEnergy, exposed, X] using h
  have hlowNode (j : Fin m) :
      μ (X ⁻¹' A ∩ {z | initializationPointKernelConditionalCoefficientEnergy n r M
        target (grid j) (X z)
          (initializationStandardizedOutputAmplitudeEuclideanVector n r z) ≤ energyFloor}) ≤
        lowCost := by
    change μ {z | X z ∈ A ∧ initializationPointKernelConditionalCoefficientEnergy n r M
      target (grid j) (X z)
        (initializationStandardizedOutputAmplitudeEuclideanVector n r z) ≤ energyFloor} ≤
      lowCost
    simpa only [μ, X, lowCost] using
      measure_initializationPointKernelConditionalCoefficientEnergy_inter_environment_le
        hn target (grid j) A hA hcovarianceRadius hbiasCap hbias henvelopeRadius hu
        hmarginSigma (fun _ _ ↦ hbudget) (fun e he ↦ hmargin e he j)
  have hlow : μ lowInA ≤ ∑ j : Fin m, lowCost := by
    calc
      μ lowInA ≤ ∑ j ∈ (Finset.univ : Finset (Fin m)),
          μ (X ⁻¹' A ∩ {z | initializationPointKernelConditionalCoefficientEnergy n r M
            target (grid j) (X z)
              (initializationStandardizedOutputAmplitudeEuclideanVector n r z) ≤
                energyFloor}) := by
        simpa only [lowInA] using measure_biUnion_finset_le
          (Finset.univ : Finset (Fin m)) (fun j ↦ X ⁻¹' A ∩
            {z | initializationPointKernelConditionalCoefficientEnergy n r M target
              (grid j) (X z) (initializationStandardizedOutputAmplitudeEuclideanVector n r z) ≤
                energyFloor})
      _ ≤ ∑ j ∈ (Finset.univ : Finset (Fin m)), lowCost := by
        apply Finset.sum_le_sum
        intro j hj
        exact hlowNode j
      _ = ∑ j : Fin m, lowCost := by simp
  have hupperMeas : MeasurableSet upper :=
    measurableSet_initializationActualPointKernelGridCommonEnergyUpperEvent
      target grid amplitudeCap residualCap
  have hupperMap :=
    measure_map_initializationActualPointKernelGridCommonEnergyUpperEvent_compl_le
      (n := n) (r := r) (m := m) (M := M) hn target grid hamplitudeCap hresidualCap
      (residualCharge := residualCharge) hresidualTail
  have hupperCharge : (μ.map exposed) upperᶜ ≤
      ENNReal.ofReal (∑ _k : Fin n,
        2 * Real.exp (-amplitudeCap ^ 2 / (2 * (1 / 3 : ℝ)))) + residualCharge := by
    simpa only [μ, exposed, upper] using hupperMap
  have hupperBadMap : μ (exposed ⁻¹' upperᶜ) ≤
      ENNReal.ofReal (∑ _k : Fin n,
        2 * Real.exp (-amplitudeCap ^ 2 / (2 * (1 / 3 : ℝ)))) + residualCharge := by
    calc
      μ (exposed ⁻¹' upperᶜ) = (μ.map exposed) upperᶜ :=
        (Measure.map_apply_of_aemeasurable hexposed.aemeasurable hupperMeas.compl).symm
      _ ≤ _ := hupperCharge
  have hsubset : (exposed ⁻¹' band)ᶜ ⊆
      X ⁻¹' Aᶜ ∪ (lowInA ∪ (exposed ⁻¹' upperᶜ)) := by
    intro z hz
    change exposed z ∉ band at hz
    have hnot : ¬ ∀ j : Fin m,
        energyFloor ≤ initializationEnvironmentDependentFrozenCommonSectionCoefficientEnergy
            n r M target.eval
              (initializationOuterWeightPointKernelScoreSectionFamily n r (grid j))
              (exposed z) ∧
          initializationEnvironmentDependentFrozenCommonSectionCoefficientEnergy n r M
            target.eval
              (initializationOuterWeightPointKernelScoreSectionFamily n r (grid j))
              (exposed z) ≤ energyCeiling := by
      simpa only [band, initializationActualPointScoreCommonSectionEnergyBandEvent,
        Set.mem_ofPred_eq] using hz
    by_cases hAevent : X z ∈ A
    · by_cases hupper : exposed z ∈ upper
      · obtain ⟨j, hj⟩ := not_forall.mp hnot
        rcases not_and_or.mp hj with hlow | hhigh
        · right
          left
          change z ∈ lowInA
          refine Set.mem_iUnion.mpr ⟨j,
            Set.mem_iUnion.mpr ⟨Finset.mem_univ j, ?_⟩⟩
          refine ⟨hAevent, ?_⟩
          change initializationPointKernelConditionalCoefficientEnergy n r M target
            (grid j) (X z) (initializationStandardizedOutputAmplitudeEuclideanVector n r z) ≤
              energyFloor
          rw [← henergy z j]
          exact le_of_lt (lt_of_not_ge hlow)
        · have hnode := hupper j
          change initializationEnvironmentDependentFrozenCommonSectionCoefficientEnergy n r M
            target.eval (initializationOuterWeightPointKernelScoreSectionFamily n r (grid j))
              (exposed z) ≤ 4 * amplitudeCap ^ 2 * residualCap ^ 2 at hnode
          rw [← henergyCeiling] at hnode
          exact (hhigh hnode).elim
      · right
        right
        simpa only [Set.mem_preimage, Set.mem_compl_iff] using hupper
    · exact Or.inl hAevent
  calc
    μ (exposed ⁻¹' band)ᶜ ≤
        μ (X ⁻¹' Aᶜ ∪ (lowInA ∪ (exposed ⁻¹' upperᶜ))) := measure_mono hsubset
    _ ≤ μ (X ⁻¹' Aᶜ) + (μ lowInA + μ (exposed ⁻¹' upperᶜ)) := by
      calc
        μ (X ⁻¹' Aᶜ ∪ (lowInA ∪ (exposed ⁻¹' upperᶜ))) ≤
            μ (X ⁻¹' Aᶜ) + μ (lowInA ∪ (exposed ⁻¹' upperᶜ)) := measure_union_le _ _
        _ ≤ μ (X ⁻¹' Aᶜ) + (μ lowInA + μ (exposed ⁻¹' upperᶜ)) :=
          add_le_add_right (measure_union_le _ _) _
    _ ≤ (μ.map X) Aᶜ +
        ((∑ j : Fin m, lowCost) +
          (ENNReal.ofReal (∑ _k : Fin n,
            2 * Real.exp (-amplitudeCap ^ 2 / (2 * (1 / 3 : ℝ)))) + residualCharge)) := by
      rw [hAcomp]
      exact add_le_add le_rfl (add_le_add hlow hupperBadMap)
    _ ≤ _ := by
      simp [μ, X, lowCost, add_assoc]

end

end MMNNTrain
