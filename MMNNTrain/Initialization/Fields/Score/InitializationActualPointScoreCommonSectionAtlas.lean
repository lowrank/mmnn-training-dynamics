import MMNNTrain.Scaffold.Probability.Conditioning.ConditionalKernelTailIntegrationOnEvent
import MMNNTrain.Initialization.Fields.Score.InitializationEnvironmentDependentActualCommonSectionVolumeAtlasSmallBall
import MMNNTrain.Initialization.Fields.Score.InitializationEnvironmentDependentCompactifiedChordSection
import MMNNTrain.Initialization.Fields.Score.InitializationEnvironmentDependentScoreFamilyComparison
import MMNNTrain.Initialization.EntryEvent.InitializationFullEntryCompactifiedSectionMesh
import MMNNTrain.Initialization.Fields.FrozenTaylor.InitializationFrozenHiddenTaylorConditionalAmplitudeFactorization
import MMNNTrain.Initialization.Fields.FrozenTaylor.InitializationFrozenHiddenTaylorCoefficientTangential
import MMNNTrain.Initialization.Fields.FrozenTaylor.InitializationFrozenHiddenTaylorKernelAdaptedPointChartMargin
import MMNNTrain.Initialization.Fields.Score.InitializationFrozenPointKernelConditionalCoefficientEnergySmallBall
import MMNNTrain.Initialization.Conditioning.Amplitudes.InitializationNonAmplitudeAmplitudeReconstruction
import MMNNTrain.Initialization.Fields.Score.InitializationPointScoreSampleMeasurability
import MMNNTrain.Initialization.Fields.FrozenTaylor.InitializationFrozenHiddenTaylorConditionalCovarianceFiniteNetTransport
import MMNNTrain.Initialization.Fields.FrozenResidual.InitializationFrozenReferenceCosineConditionalNodeIntegration
import MMNNTrain.Initialization.Fields.Uniform.InitializationUniformSineFeatureGenericStrictQuadratic

/-!
# Common-section atlas transfer to the decoded point-score grid

The normal-volume atlas is already available for environment-selected source
sections.  This module specializes its selected-row detector to the literal
decoded point score on a finite grid, preserving one shared exposed-environment
failure charge.  The energy and covariance bounds on the shared event remain
explicit inputs: this file does not assert that their joint event has high
probability.
-/

namespace MMNNTrain

open MeasureTheory Set
open scoped ENNReal

noncomputable section

private theorem ae_mem_actualPointKernelSourceInterval :
    ∀ᵐ y ∂normalizedIntervalMeasure, y ∈ Set.Icc (-1 : ℝ) 1 := by
  rw [normalizedIntervalMeasure]
  exact Measure.ae_smul_measure (ae_restrict_mem measurableSet_Icc) (1 / 2 : ℝ≥0∞)

private abbrev pointScoreScaledTaylorComparison {n r q : ℕ}
    (B A W H R V : ℝ) {L : ℝ}
    {z : InitializationCoordinate n r → ℝ} :=
  @abs_initializationEnvironmentDependentActualHiddenKickScoreFamily_sub_scaledFactorialCandidate_le
    n r q B A W H R V L z

/-- The point-kernel section selected from the common outer-weight-free
environment, repeated in all five channels of the common-section atlas. -/
def initializationOuterWeightPointKernelScoreSectionFamily
    (n r : ℕ) (x : ℝ) (e : OuterWeightMatrixEnvironment n r) :
    Fin 5 → ℝ → ℝ :=
  fun _ y ↦ innerKernel
    (fixedParametersOfUniformFixedBlock (r := r)
      (uniformFixedBlockFromOuterWeightMatrixEnvironment n r e)) x y

/-- The point-kernel common-section energy is exactly the fourth-order
conditional amplitude energy from the point-chart small-ball argument. The
continuous-map extension only changes the section off the normalized source
interval, a null set for `normalizedIntervalMeasure`. -/
theorem initializationEnvironmentDependentFrozenCommonSectionCoefficientEnergy_pointKernel_eq
    {n r M : ℕ} (hn : n ≠ 0) (z : InitializationCoordinate n r → ℝ)
    (target : ℝ → ℝ) (x : ℝ) :
    initializationEnvironmentDependentFrozenCommonSectionCoefficientEnergy n r M target
      (initializationOuterWeightPointKernelScoreSectionFamily n r x)
      (outerWeightMatrixEnvironmentTuple n r z,
        (initializationOuterWeightMatrixEnvironmentHiddenTaylorProjectionPairFunctional
          n r M z).fst) =
      frozenHiddenTaylorStandardizedConditionalCoefficientEnergy n r M
        (nonAmplitudeEnvironmentTuple n r z)
        (initializationStandardizedOutputAmplitudeEuclideanVector n r z) target
        (uniformSineFeatureCompactDensityExtension
          (nonAmplitudeEnvironmentPointKernelCompactSection n r x
            (nonAmplitudeEnvironmentTuple n r z))) := by
  let e := nonAmplitudeEnvironmentTuple n r z
  let xi := initializationStandardizedOutputAmplitudeEuclideanVector n r z
  let v := initializationOuterWeightPointKernelScoreSectionFamily n r x
    (outerWeightMatrixEnvironmentTuple n r z) 0
  let w := uniformSineFeatureCompactDensityExtension
    (nonAmplitudeEnvironmentPointKernelCompactSection n r x e)
  have hraw (y : ℝ) :
      innerKernel
          (fixedParametersOfUniformFixedBlock (r := r)
            (initializationUniformFixedBlock n r z)) x y =
        innerKernel (decodeInitialization z).1 x y := by
    simp [innerKernel, innerKernelNumerator, innerFeature,
      fixedParametersOfUniformFixedBlock, initializationUniformFixedBlock,
      decodeInitialization]
  have hrec : nonAmplitudeEnvironmentAmplitudeLift n r e
      (initializationOutputAmplitudeVector n r z) = z := by
    simpa only [e] using nonAmplitudeEnvironmentAmplitudeLift_reconstruct z
  have hdecode : (decodeInitialization z).1 =
      (decodeInitialization (nonAmplitudeEnvironmentAmplitudeLift n r e
        (initializationOutputAmplitudeVector n r z))).1 := by
    exact (congrArg (fun q ↦ (decodeInitialization q).1) hrec).symm
  have hvw : ∀ᵐ y ∂normalizedIntervalMeasure, v y = w y := by
    filter_upwards [ae_mem_actualPointKernelSourceInterval] with y hy
    change innerKernel
        (fixedParametersOfUniformFixedBlock (r := r)
          (uniformFixedBlockFromOuterWeightMatrixEnvironment n r
            (outerWeightMatrixEnvironmentTuple n r z))) x y =
      uniformSineFeatureCompactDensityExtension
        (nonAmplitudeEnvironmentPointKernelCompactSection n r x e) y
    rw [uniformSineFeatureCompactDensityExtension_of_mem _ y hy]
    change innerKernel
        (fixedParametersOfUniformFixedBlock (r := r)
          (uniformFixedBlockFromOuterWeightMatrixEnvironment n r
            (outerWeightMatrixEnvironmentTuple n r z))) x y =
      innerKernel (nonAmplitudeEnvironmentZeroAmplitudeFixed e) x y
    rw [uniformFixedBlockFromOuterWeightMatrixEnvironment_apply]
    calc
      innerKernel
          (fixedParametersOfUniformFixedBlock (r := r)
            (initializationUniformFixedBlock n r z)) x y =
          innerKernel (decodeInitialization z).1 x y := hraw y
      _ = innerKernel
          (decodeInitialization (nonAmplitudeEnvironmentAmplitudeLift n r e
            (initializationOutputAmplitudeVector n r z))).1 x y := by rw [hdecode]
      _ = innerKernel (nonAmplitudeEnvironmentZeroAmplitudeFixed e) x y :=
        innerKernel_nonAmplitudeEnvironmentAmplitudeLift_eq_zero e
          (initializationOutputAmplitudeVector n r z) x y
  unfold initializationEnvironmentDependentFrozenCommonSectionCoefficientEnergy
    frozenHiddenTaylorStandardizedConditionalCoefficientEnergy
  apply Finset.sum_congr rfl
  intro k hk
  change
    (outerWeightMatrixEnvironmentFrozenHiddenTaylorCoefficient n r M
      (outerWeightMatrixEnvironmentTuple n r z)
      (initializationOuterWeightMatrixEnvironmentHiddenTaylorProjectionPairFunctional
        n r M z).fst target v k) ^ 2 =
    (frozenHiddenTaylorStandardizedConditionalCoefficient n r M e xi target w k) ^ 2
  have hprojected :
      (initializationOuterWeightMatrixEnvironmentHiddenTaylorProjectionPairFunctional
        n r M z).fst =
        fun l ↦ (outerWeightMatrixEnvironmentHiddenTaylorProjectionMatrix n r M
          (outerWeightMatrixEnvironmentTuple n r z)).mulVec
          (initializationOuterWeightMatrix n r z l) := by
    rfl
  rw [hprojected, outerWeightMatrixEnvironmentFrozenHiddenTaylorCoefficient_tangential_eq]
  rw [frozenHiddenTaylorCoefficient_eq_standardizedConditional hn z M target v k]
  change frozenHiddenTaylorStandardizedConditionalCoefficient n r M e xi target v k ^ 2 =
    frozenHiddenTaylorStandardizedConditionalCoefficient n r M e xi target w k ^ 2
  unfold frozenHiddenTaylorStandardizedConditionalCoefficient
    frozenHiddenTaylorConditionalCoefficient
  have hint :
      (∫ y,
        frozenHiddenTaylorAffineResidual n r M e
          (physicalInitialAmplitudeOfEuclidean xi) target y * v y *
          outerWeightMatrixEnvironmentFrozenHiddenTaylorCosineFeature n r M
            (outerWeightMatrixEnvironmentTuple n r
              (nonAmplitudeEnvironmentLift n r e))
            (initializationOuterWeightMatrix n r
              (nonAmplitudeEnvironmentLift n r e)) k y ∂normalizedIntervalMeasure) =
      ∫ y,
        frozenHiddenTaylorAffineResidual n r M e
          (physicalInitialAmplitudeOfEuclidean xi) target y * w y *
          outerWeightMatrixEnvironmentFrozenHiddenTaylorCosineFeature n r M
            (outerWeightMatrixEnvironmentTuple n r
              (nonAmplitudeEnvironmentLift n r e))
            (initializationOuterWeightMatrix n r
              (nonAmplitudeEnvironmentLift n r e)) k y ∂normalizedIntervalMeasure := by
    apply integral_congr_ae
    filter_upwards [hvw] with y hy
    rw [hy]
  rw [hint]

/-- The point-kernel fourth-order energy on a non-amplitude environment and a
standardized amplitude coordinate. -/
def initializationPointKernelConditionalCoefficientEnergy
    (n r M : ℕ) (target : RealTrigPolynomial) (x : ℝ)
    (e : NonAmplitudeEnvironment n r) (xi : InitialAmplitudeEuclideanSpace n) : ℝ :=
  frozenHiddenTaylorConditionalCoefficientEnergy n r M e
    (physicalInitialAmplitudeOfEuclidean xi) target.eval
    (uniformSineFeatureCompactDensityExtension
      (nonAmplitudeEnvironmentPointKernelCompactSection n r x e))

private theorem measurable_uncurry_outerWeightMatrixEnvironmentPointKernel
    (n r : ℕ) (x : ℝ) :
    Measurable (fun ex : OuterWeightMatrixEnvironment n r × ℝ ↦
      innerKernel
        (fixedParametersOfUniformFixedBlock (r := r)
          (uniformFixedBlockFromOuterWeightMatrixEnvironment n r ex.1)) x ex.2) := by
  have hfixed : Measurable (fun ex : OuterWeightMatrixEnvironment n r × ℝ ↦
      uniformFixedBlockFromOuterWeightMatrixEnvironment n r ex.1) :=
    (measurable_uniformFixedBlockFromOuterWeightMatrixEnvironment n r).comp measurable_fst
  have hfrequency (j : Fin n) : Measurable (fun ex : OuterWeightMatrixEnvironment n r × ℝ ↦
      (uniformFixedBlockFromOuterWeightMatrixEnvironment n r ex.1).1 j) :=
    (measurable_pi_apply j).comp (measurable_fst.comp hfixed)
  have hphase (j : Fin n) : Measurable (fun ex : OuterWeightMatrixEnvironment n r × ℝ ↦
      (uniformFixedBlockFromOuterWeightMatrixEnvironment n r ex.1).2.1 j) :=
    (measurable_pi_apply j).comp (measurable_fst.comp (measurable_snd.comp hfixed))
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
    exact Real.continuous_sin.measurable.comp
      ((hfrequency j).mul measurable_const |>.add (hphase j))
  unfold innerKernel innerKernelNumerator
  apply Measurable.mul measurable_const
  apply Measurable.add measurable_const
  apply Finset.measurable_sum
  intro j _
  exact (hfeatureAt j x).mul (hfeature j)

/-- The point-kernel conditional coefficient energy is measurable by its
identification with the exposed common-section energy at the amplitude lift. -/
theorem measurable_uncurry_initializationPointKernelConditionalCoefficientEnergy
    {n r M : ℕ} (hn : n ≠ 0) (target : RealTrigPolynomial) (x : ℝ) :
    Measurable (fun ex : NonAmplitudeEnvironment n r × InitialAmplitudeEuclideanSpace n ↦
      initializationPointKernelConditionalCoefficientEnergy n r M target x ex.1 ex.2) := by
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
  have hprojected :=
    (measurable_initializationOuterWeightMatrixEnvironmentHiddenTaylorProjectionPairFunctional
      n r M).comp hlift
  have hep : Measurable (fun ex :
      NonAmplitudeEnvironment n r × InitialAmplitudeEuclideanSpace n ↦
      (outerWeightMatrixEnvironmentTuple n r
          (nonAmplitudeEnvironmentAmplitudeLift n r ex.1
            (physicalInitialAmplitudeOfEuclidean ex.2)),
        (initializationOuterWeightMatrixEnvironmentHiddenTaylorProjectionPairFunctional n r M
          (nonAmplitudeEnvironmentAmplitudeLift n r ex.1
            (physicalInitialAmplitudeOfEuclidean ex.2))).fst)) := by
    exact ((measurable_outerWeightMatrixEnvironmentTuple n r).comp hlift).prodMk
      (measurable_fst.comp hprojected)
  have hraw : Measurable (fun ex :
      NonAmplitudeEnvironment n r × InitialAmplitudeEuclideanSpace n ↦
      initializationEnvironmentDependentFrozenCommonSectionCoefficientEnergy n r M target.eval
        (initializationOuterWeightPointKernelScoreSectionFamily n r x)
        (outerWeightMatrixEnvironmentTuple n r
            (nonAmplitudeEnvironmentAmplitudeLift n r ex.1
              (physicalInitialAmplitudeOfEuclidean ex.2)),
          (initializationOuterWeightMatrixEnvironmentHiddenTaylorProjectionPairFunctional
            n r M (nonAmplitudeEnvironmentAmplitudeLift n r ex.1
              (physicalInitialAmplitudeOfEuclidean ex.2))).fst)) := by
    exact (measurable_initializationEnvironmentDependentFrozenCommonSectionCoefficientEnergy
      n r M (initializationOuterWeightPointKernelScoreSectionFamily n r x)
      target.continuous_eval (fun j ↦ by
        change Measurable (fun ex : OuterWeightMatrixEnvironment n r × ℝ ↦
          innerKernel
            (fixedParametersOfUniformFixedBlock (r := r)
              (uniformFixedBlockFromOuterWeightMatrixEnvironment n r ex.1)) x ex.2)
        exact measurable_uncurry_outerWeightMatrixEnvironmentPointKernel n r x)).comp hep
  have hstd (ex : NonAmplitudeEnvironment n r × InitialAmplitudeEuclideanSpace n) :
      initializationStandardizedOutputAmplitudeEuclideanVector n r
        (nonAmplitudeEnvironmentAmplitudeLift n r ex.1
          (physicalInitialAmplitudeOfEuclidean ex.2)) = ex.2 := by
    exact initializationStandardizedOutputAmplitudeEuclideanVector_amplitudeLift
      hn ex.1 ex.2
  have hformula :
      (fun ex : NonAmplitudeEnvironment n r × InitialAmplitudeEuclideanSpace n ↦
        initializationPointKernelConditionalCoefficientEnergy n r M target x ex.1 ex.2) =
        fun ex ↦ initializationEnvironmentDependentFrozenCommonSectionCoefficientEnergy
          n r M target.eval (initializationOuterWeightPointKernelScoreSectionFamily n r x)
          (outerWeightMatrixEnvironmentTuple n r
              (nonAmplitudeEnvironmentAmplitudeLift n r ex.1
                (physicalInitialAmplitudeOfEuclidean ex.2)),
            (initializationOuterWeightMatrixEnvironmentHiddenTaylorProjectionPairFunctional
              n r M (nonAmplitudeEnvironmentAmplitudeLift n r ex.1
                (physicalInitialAmplitudeOfEuclidean ex.2))).fst) := by
    funext ex
    have h := initializationEnvironmentDependentFrozenCommonSectionCoefficientEnergy_pointKernel_eq
      (n := n) (r := r) (M := M) hn
      (nonAmplitudeEnvironmentAmplitudeLift n r ex.1
        (physicalInitialAmplitudeOfEuclidean ex.2)) target.eval x
    rw [nonAmplitudeEnvironmentTuple_nonAmplitudeEnvironmentAmplitudeLift, hstd ex] at h
    simpa [initializationPointKernelConditionalCoefficientEnergy,
      frozenHiddenTaylorStandardizedConditionalCoefficientEnergy,
      frozenHiddenTaylorStandardizedConditionalCoefficient,
      frozenHiddenTaylorConditionalCoefficientEnergy] using h.symm
  rw [hformula]
  exact hraw

/-- A pointwise conditional amplitude-energy lower-tail bound integrates over
one shared measurable non-amplitude environment event. -/
theorem measure_initializationPointKernelConditionalCoefficientEnergy_inter_environment_le
    {n r M : ℕ} (hn : n ≠ 0) (target : RealTrigPolynomial) (x : ℝ)
    (A : Set (NonAmplitudeEnvironment n r)) (hA : MeasurableSet A)
    {covarianceRadius biasCap envelopeRadius q sigma u : ℝ}
    (hcovarianceRadius : 0 < covarianceRadius) (hbiasCap : 0 ≤ biasCap)
    (hbias : ∀ e ∈ A,
      |outerWeightMatrixEnvironmentOutputBias n r
        (outerWeightMatrixEnvironmentTuple n r (nonAmplitudeEnvironmentLift n r e))| ≤ biasCap)
    (henvelopeRadius : 0 < envelopeRadius) (hu : 0 ≤ u) (hsigma : 0 < sigma)
    (hbudget : ∀ e ∈ A,
      q + covarianceRadius * ((biasCap + target.coefficientSum) * 2 + envelopeRadius) ^ 2 ≤
        u ^ 2 / 3)
    (hmargin : ∀ e ∈ A,
      sigma ≤ LinearMap.singularValues
        (initializationFrozenHiddenTaylorPointKernelAdaptedAnalysisMap n r M e x) 4) :
    (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
      {z | nonAmplitudeEnvironmentTuple n r z ∈ A ∧
        initializationPointKernelConditionalCoefficientEnergy n r M target x
          (nonAmplitudeEnvironmentTuple n r z)
          (initializationStandardizedOutputAmplitudeEuclideanVector n r z) ≤ q} ≤
      ENNReal.ofReal (((2 / 9 : ℝ) * (n : ℝ)⁻¹) / covarianceRadius ^ 2) +
        ENNReal.ofReal (((1 / 3 : ℝ) * 2 ^ 2) / envelopeRadius ^ 2) +
        (ENNReal.ofReal ((√(2 * Real.pi) * sigma)⁻¹) * ENNReal.ofReal (2 * u)) ^ 5 := by
  let E : Set (NonAmplitudeEnvironment n r × InitialAmplitudeEuclideanSpace n) :=
    {ex | initializationPointKernelConditionalCoefficientEnergy n r M target x
      ex.1 ex.2 ≤ q}
  have hE : MeasurableSet E :=
    measurableSet_le (measurable_uncurry_initializationPointKernelConditionalCoefficientEnergy
      hn target x) measurable_const
  let hcond := initialization_standardizedOutputAmplitudeEuclideanVector_hasCondDistrib n r
  apply HasCondDistrib.measure_inter_pair_le_of_forall_on hcond hA hE
  intro e he
  change ((initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).map
    (initializationStandardizedOutputAmplitudeEuclideanVector n r))
      (Prod.mk e ⁻¹' E) ≤ _
  change ((initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).map
    (initializationStandardizedOutputAmplitudeEuclideanVector n r))
      {xi | frozenHiddenTaylorConditionalCoefficientEnergy n r M e
        (physicalInitialAmplitudeOfEuclidean xi) target.eval
          (uniformSineFeatureCompactDensityExtension
            (nonAmplitudeEnvironmentPointKernelCompactSection n r x e)) ≤ q} ≤ _
  exact measure_frozenPointKernelConditionalCoefficientEnergy_le_of_adaptedPointMargin
    hn e target x hcovarianceRadius hbiasCap (hbias e he) henvelopeRadius hu hsigma
    (hbudget e he) (hmargin e he)

/-- On a shared environment event with uniform point-chart margins, the
conditional-energy failure over a finite grid pays that environment
complement once and sums only the nodewise amplitude small-ball charges. -/
theorem measure_initializationPointKernelConditionalCoefficientEnergy_grid_compl_le
    {n r m M : ℕ} (hn : n ≠ 0) (target : RealTrigPolynomial)
    (grid : Fin m → ℝ) (A : Set (NonAmplitudeEnvironment n r)) (hA : MeasurableSet A)
    {covarianceRadius biasCap envelopeRadius q sigma u : ℝ}
    (hcovarianceRadius : 0 < covarianceRadius) (hbiasCap : 0 ≤ biasCap)
    (hbias : ∀ e ∈ A,
      |outerWeightMatrixEnvironmentOutputBias n r
        (outerWeightMatrixEnvironmentTuple n r (nonAmplitudeEnvironmentLift n r e))| ≤ biasCap)
    (henvelopeRadius : 0 < envelopeRadius) (hu : 0 ≤ u) (hsigma : 0 < sigma)
    (hbudget : ∀ e ∈ A,
      q + covarianceRadius * ((biasCap + target.coefficientSum) * 2 + envelopeRadius) ^ 2 ≤
        u ^ 2 / 3)
    (hmargin : ∀ e ∈ A, ∀ j,
      sigma ≤ LinearMap.singularValues
        (initializationFrozenHiddenTaylorPointKernelAdaptedAnalysisMap n r M e (grid j)) 4) :
    (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
      {z | ∃ j, initializationPointKernelConditionalCoefficientEnergy n r M target (grid j)
        (nonAmplitudeEnvironmentTuple n r z)
        (initializationStandardizedOutputAmplitudeEuclideanVector n r z) ≤ q} ≤
      ((initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).map
        (nonAmplitudeEnvironmentTuple n r)) Aᶜ +
        ∑ j : Fin m,
          (ENNReal.ofReal (((2 / 9 : ℝ) * (n : ℝ)⁻¹) / covarianceRadius ^ 2) +
            ENNReal.ofReal (((1 / 3 : ℝ) * 2 ^ 2) / envelopeRadius ^ 2) +
            (ENNReal.ofReal ((√(2 * Real.pi) * sigma)⁻¹) *
              ENNReal.ofReal (2 * u)) ^ 5) := by
  let μ : Measure (InitializationCoordinate n r → ℝ) := initializationProbabilitySpace n r
  let X := nonAmplitudeEnvironmentTuple n r
  have hcond := initialization_standardizedOutputAmplitudeEuclideanVector_hasCondDistrib n r
  let badAt (j : Fin m) : Set (InitializationCoordinate n r → ℝ) :=
    X ⁻¹' A ∩
      {z | initializationPointKernelConditionalCoefficientEnergy n r M target (grid j)
        (X z) (initializationStandardizedOutputAmplitudeEuclideanVector n r z) ≤ q}
  let Q := ⋃ j ∈ (Finset.univ : Finset (Fin m)), badAt j
  let c : ℝ≥0∞ :=
    ENNReal.ofReal (((2 / 9 : ℝ) * (n : ℝ)⁻¹) / covarianceRadius ^ 2) +
      ENNReal.ofReal (((1 / 3 : ℝ) * 2 ^ 2) / envelopeRadius ^ 2) +
      (ENNReal.ofReal ((√(2 * Real.pi) * sigma)⁻¹) * ENNReal.ofReal (2 * u)) ^ 5
  have hnode (j : Fin m) : μ (badAt j) ≤ c := by
    change μ {z | X z ∈ A ∧
      initializationPointKernelConditionalCoefficientEnergy n r M target (grid j)
        (X z) (initializationStandardizedOutputAmplitudeEuclideanVector n r z) ≤ q} ≤ c
    simpa only [μ, X, c] using
      measure_initializationPointKernelConditionalCoefficientEnergy_inter_environment_le
        hn target (grid j) A hA hcovarianceRadius hbiasCap hbias henvelopeRadius hu hsigma
        hbudget (fun e he ↦ hmargin e he j)
  have hQ : μ Q ≤ ∑ j ∈ (Finset.univ : Finset (Fin m)), c := by
    calc
      μ Q ≤ ∑ j ∈ (Finset.univ : Finset (Fin m)), μ (badAt j) := by
        simpa only [Q] using measure_biUnion_finset_le
          (Finset.univ : Finset (Fin m)) (fun j ↦ badAt j)
      _ ≤ ∑ j ∈ (Finset.univ : Finset (Fin m)), c := by
        apply Finset.sum_le_sum
        intro j hj
        exact hnode j
  have hsubset :
      {z | ∃ j, initializationPointKernelConditionalCoefficientEnergy n r M target (grid j)
        (X z) (initializationStandardizedOutputAmplitudeEuclideanVector n r z) ≤ q} ⊆
        X ⁻¹' Aᶜ ∪ Q := by
    intro z hz
    rcases hz with ⟨j, hj⟩
    by_cases hAz : X z ∈ A
    · right
      change z ∈ Q
      simp only [Q, Set.mem_iUnion]
      refine ⟨j, Finset.mem_univ j, ?_⟩
      exact ⟨hAz, hj⟩
    · exact Or.inl hAz
  have hX : AEMeasurable X μ := by
    simpa only [X, μ] using hcond.aemeasurable_fst
  have hAcomp : μ (X ⁻¹' Aᶜ) = (μ.map X) Aᶜ := by
    rw [Measure.map_apply_of_aemeasurable hX hA.compl]
  calc
    μ {z | ∃ j, initializationPointKernelConditionalCoefficientEnergy n r M target (grid j)
        (X z) (initializationStandardizedOutputAmplitudeEuclideanVector n r z) ≤ q} ≤
        μ (X ⁻¹' Aᶜ ∪ Q) := measure_mono hsubset
    _ ≤ μ (X ⁻¹' Aᶜ) + μ Q := measure_union_le _ _
    _ ≤ (μ.map X) Aᶜ + ∑ j ∈ (Finset.univ : Finset (Fin m)), c := by
      rw [hAcomp]
      exact add_le_add (le_refl _) hQ
    _ = (μ.map X) Aᶜ + ∑ j : Fin m, c := by simp
    _ = _ := by simp only [μ, X, c]

/-- The shared exposed-energy band for the literal point-kernel section over
a finite grid. -/
def initializationActualPointScoreCommonSectionEnergyBandEvent
    {n r m M : ℕ} (target : RealTrigPolynomial) (grid : Fin m → ℝ)
    (energyFloor energyCeiling : ℝ) :
    Set (OuterWeightMatrixEnvironment n r × (Fin n → Fin r → ℝ)) :=
  {ep | ∀ j : Fin m,
    energyFloor ≤ initializationEnvironmentDependentFrozenCommonSectionCoefficientEnergy
        n r M target.eval
        (initializationOuterWeightPointKernelScoreSectionFamily n r (grid j)) ep ∧
      initializationEnvironmentDependentFrozenCommonSectionCoefficientEnergy
        n r M target.eval
        (initializationOuterWeightPointKernelScoreSectionFamily n r (grid j)) ep ≤
      energyCeiling}

/-- Measurability of the finite-grid shared point-kernel energy band. -/
theorem measurableSet_initializationActualPointScoreCommonSectionEnergyBandEvent
    {n r m M : ℕ} (target : RealTrigPolynomial) (grid : Fin m → ℝ)
    (energyFloor energyCeiling : ℝ) :
    MeasurableSet
      (initializationActualPointScoreCommonSectionEnergyBandEvent
        (n := n) (r := r) (M := M) target grid energyFloor energyCeiling) := by
  have henergy (j : Fin m) :
      Measurable (fun ep : OuterWeightMatrixEnvironment n r × (Fin n → Fin r → ℝ) ↦
        initializationEnvironmentDependentFrozenCommonSectionCoefficientEnergy n r M
          target.eval
          (initializationOuterWeightPointKernelScoreSectionFamily n r (grid j)) ep) := by
    exact measurable_initializationEnvironmentDependentFrozenCommonSectionCoefficientEnergy
      n r M (initializationOuterWeightPointKernelScoreSectionFamily n r (grid j))
      target.continuous_eval (fun i ↦ by
        simpa only [initializationOuterWeightPointKernelScoreSectionFamily] using
          measurable_uncurry_outerWeightMatrixEnvironmentPointKernel n r (grid j))
  have hnode (j : Fin m) : MeasurableSet
      {ep : OuterWeightMatrixEnvironment n r × (Fin n → Fin r → ℝ) |
        energyFloor ≤ initializationEnvironmentDependentFrozenCommonSectionCoefficientEnergy n r M
          target.eval (initializationOuterWeightPointKernelScoreSectionFamily n r (grid j)) ep ∧
        initializationEnvironmentDependentFrozenCommonSectionCoefficientEnergy n r M
          target.eval (initializationOuterWeightPointKernelScoreSectionFamily n r (grid j)) ep ≤
          energyCeiling} := by
    exact (measurableSet_le measurable_const (henergy j)).inter
      (measurableSet_le (henergy j) measurable_const)
  simpa only [initializationActualPointScoreCommonSectionEnergyBandEvent,
    Set.iInter_ofPred] using (MeasurableSet.iInter hnode)

/-- The fixed-environment conditional small-ball estimate and an explicit
upper-energy tail produce one shared exposed-energy band over the grid. The
environment complement is charged once; the upper-energy tails remain
explicit inputs until calibrated from the paper's moment bounds. -/
theorem measure_initializationActualPointScoreCommonSectionEnergyBandEvent_preimage_compl_le
    {n r m M : ℕ} (hn : n ≠ 0) (target : RealTrigPolynomial)
    (grid : Fin m → ℝ) (A : Set (NonAmplitudeEnvironment n r))
    (hA : MeasurableSet A)
    {covarianceRadius biasCap envelopeRadius energyFloor energyCeiling marginSigma u : ℝ}
    (hcovarianceRadius : 0 < covarianceRadius) (hbiasCap : 0 ≤ biasCap)
    (hbias : ∀ e ∈ A,
      |outerWeightMatrixEnvironmentOutputBias n r
        (outerWeightMatrixEnvironmentTuple n r (nonAmplitudeEnvironmentLift n r e))| ≤
        biasCap)
    (henvelopeRadius : 0 < envelopeRadius) (hu : 0 ≤ u)
    (hbudget : ∀ e ∈ A,
      energyFloor + covarianceRadius *
        ((biasCap + target.coefficientSum) * 2 + envelopeRadius) ^ 2 ≤ u ^ 2 / 3)
    (hmarginSigma : 0 < marginSigma)
    (hmargin : ∀ e ∈ A, ∀ j : Fin m,
      marginSigma ≤ LinearMap.singularValues
        (initializationFrozenHiddenTaylorPointKernelAdaptedAnalysisMap n r M e (grid j)) 4)
    (upperCharge : Fin m → ℝ≥0∞)
    (hupperTail : ∀ j : Fin m,
      (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
        {z | energyCeiling <
          initializationPointKernelConditionalCoefficientEnergy n r M target (grid j)
            (nonAmplitudeEnvironmentTuple n r z)
            (initializationStandardizedOutputAmplitudeEuclideanVector n r z)} ≤
        upperCharge j) :
    (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
      ((fun z ↦
        (outerWeightMatrixEnvironmentTuple n r z,
          (initializationOuterWeightMatrixEnvironmentHiddenTaylorProjectionPairFunctional
            n r M z).fst)) ⁻¹'
        initializationActualPointScoreCommonSectionEnergyBandEvent
          (n := n) (r := r) (M := M) target grid energyFloor energyCeiling)ᶜ ≤
      (((initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).map
        (nonAmplitudeEnvironmentTuple n r)) Aᶜ) +
        ((∑ j : Fin m,
          (ENNReal.ofReal (((2 / 9 : ℝ) * (n : ℝ)⁻¹) / covarianceRadius ^ 2) +
            ENNReal.ofReal (((1 / 3 : ℝ) * 2 ^ 2) / envelopeRadius ^ 2) +
            (ENNReal.ofReal ((√(2 * Real.pi) * marginSigma)⁻¹) *
              ENNReal.ofReal (2 * u)) ^ 5)) +
          ∑ j : Fin m, upperCharge j) := by
  let μ : Measure (InitializationCoordinate n r → ℝ) := initializationProbabilitySpace n r
  let X := nonAmplitudeEnvironmentTuple n r
  let exposed : (InitializationCoordinate n r → ℝ) →
      OuterWeightMatrixEnvironment n r × (Fin n → Fin r → ℝ) :=
    fun z ↦ (outerWeightMatrixEnvironmentTuple n r z,
      (initializationOuterWeightMatrixEnvironmentHiddenTaylorProjectionPairFunctional
        n r M z).fst)
  let band := initializationActualPointScoreCommonSectionEnergyBandEvent
    (n := n) (r := r) (M := M) target grid energyFloor energyCeiling
  let lowInA : Set (InitializationCoordinate n r → ℝ) :=
    ⋃ j ∈ (Finset.univ : Finset (Fin m)),
      X ⁻¹' A ∩ {z | initializationPointKernelConditionalCoefficientEnergy n r M target
        (grid j) (X z) (initializationStandardizedOutputAmplitudeEuclideanVector n r z) ≤
        energyFloor}
  let high : Set (InitializationCoordinate n r → ℝ) :=
    ⋃ j ∈ (Finset.univ : Finset (Fin m)),
      {z | energyCeiling < initializationPointKernelConditionalCoefficientEnergy n r M target
        (grid j) (X z) (initializationStandardizedOutputAmplitudeEuclideanVector n r z)}
  let lowCost : ℝ≥0∞ :=
    ENNReal.ofReal (((2 / 9 : ℝ) * (n : ℝ)⁻¹) / covarianceRadius ^ 2) +
      ENNReal.ofReal (((1 / 3 : ℝ) * 2 ^ 2) / envelopeRadius ^ 2) +
      (ENNReal.ofReal ((√(2 * Real.pi) * marginSigma)⁻¹) * ENNReal.ofReal (2 * u)) ^ 5
  have hcond := initialization_standardizedOutputAmplitudeEuclideanVector_hasCondDistrib n r
  have hX : AEMeasurable X μ := by
    simpa only [X, μ] using hcond.aemeasurable_fst
  have hAcomp : μ (X ⁻¹' Aᶜ) = (μ.map X) Aᶜ := by
    rw [Measure.map_apply_of_aemeasurable hX hA.compl]
  have henergy (z : InitializationCoordinate n r → ℝ) (j : Fin m) :
      initializationEnvironmentDependentFrozenCommonSectionCoefficientEnergy n r M
        target.eval (initializationOuterWeightPointKernelScoreSectionFamily n r (grid j))
          (exposed z) =
        initializationPointKernelConditionalCoefficientEnergy n r M target (grid j)
          (X z) (initializationStandardizedOutputAmplitudeEuclideanVector n r z) := by
    have h := initializationEnvironmentDependentFrozenCommonSectionCoefficientEnergy_pointKernel_eq
      (n := n) (r := r) (M := M) hn z target.eval (grid j)
    simpa [initializationPointKernelConditionalCoefficientEnergy,
      frozenHiddenTaylorStandardizedConditionalCoefficientEnergy,
      frozenHiddenTaylorStandardizedConditionalCoefficient,
      frozenHiddenTaylorConditionalCoefficientEnergy, exposed, X] using h
  have hlowNode (j : Fin m) :
      μ (X ⁻¹' A ∩ {z | initializationPointKernelConditionalCoefficientEnergy n r M target
        (grid j) (X z) (initializationStandardizedOutputAmplitudeEuclideanVector n r z) ≤
        energyFloor}) ≤ lowCost := by
    change μ {z | X z ∈ A ∧
      initializationPointKernelConditionalCoefficientEnergy n r M target (grid j)
        (X z) (initializationStandardizedOutputAmplitudeEuclideanVector n r z) ≤ energyFloor} ≤
        lowCost
    simpa only [μ, X, lowCost] using
      measure_initializationPointKernelConditionalCoefficientEnergy_inter_environment_le
        hn target (grid j) A hA hcovarianceRadius hbiasCap hbias henvelopeRadius hu
        hmarginSigma hbudget (fun e he ↦ hmargin e he j)
  have hlow : μ lowInA ≤ ∑ j : Fin m, lowCost := by
    calc
      μ lowInA ≤ ∑ j ∈ (Finset.univ : Finset (Fin m)),
          μ (X ⁻¹' A ∩ {z | initializationPointKernelConditionalCoefficientEnergy n r M
            target (grid j) (X z) (initializationStandardizedOutputAmplitudeEuclideanVector
              n r z) ≤ energyFloor}) := by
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
  have hhigh : μ high ≤ ∑ j : Fin m, upperCharge j := by
    calc
      μ high ≤ ∑ j ∈ (Finset.univ : Finset (Fin m)),
          μ {z | energyCeiling < initializationPointKernelConditionalCoefficientEnergy
            n r M target (grid j) (X z) (initializationStandardizedOutputAmplitudeEuclideanVector
              n r z)} := by
        simpa only [high] using measure_biUnion_finset_le
          (Finset.univ : Finset (Fin m)) (fun j ↦
            {z | energyCeiling < initializationPointKernelConditionalCoefficientEnergy n r M
              target (grid j) (X z) (initializationStandardizedOutputAmplitudeEuclideanVector
                n r z)})
      _ ≤ ∑ j ∈ (Finset.univ : Finset (Fin m)), upperCharge j := by
        apply Finset.sum_le_sum
        intro j hj
        simpa only [μ, X] using hupperTail j
      _ = ∑ j : Fin m, upperCharge j := by simp
  have hsubset : (exposed ⁻¹' band)ᶜ ⊆ X ⁻¹' Aᶜ ∪ (lowInA ∪ high) := by
    intro z hz
    change exposed z ∉ band at hz
    have hnot : ¬ ∀ j : Fin m,
        energyFloor ≤ initializationEnvironmentDependentFrozenCommonSectionCoefficientEnergy
            n r M target.eval
              (initializationOuterWeightPointKernelScoreSectionFamily n r (grid j)) (exposed z) ∧
          initializationEnvironmentDependentFrozenCommonSectionCoefficientEnergy n r M
            target.eval (initializationOuterWeightPointKernelScoreSectionFamily n r (grid j))
              (exposed z) ≤ energyCeiling := by
      simpa only [band, initializationActualPointScoreCommonSectionEnergyBandEvent,
        Set.mem_setOf_eq] using hz
    by_cases hAevent : X z ∈ A
    · obtain ⟨j, hj⟩ := not_forall.mp hnot
      rcases not_and_or.mp hj with hlow | hhigh
      · right
        left
        change z ∈ lowInA
        refine Set.mem_iUnion.mpr ⟨j,
          Set.mem_iUnion.mpr ⟨Finset.mem_univ j, ?_⟩⟩
        refine ⟨hAevent, ?_⟩
        change initializationPointKernelConditionalCoefficientEnergy n r M target (grid j)
          (X z) (initializationStandardizedOutputAmplitudeEuclideanVector n r z) ≤ energyFloor
        rw [← henergy z j]
        exact le_of_lt (lt_of_not_ge hlow)
      · right
        right
        change z ∈ high
        refine Set.mem_iUnion.mpr ⟨j,
          Set.mem_iUnion.mpr ⟨Finset.mem_univ j, ?_⟩⟩
        change energyCeiling < initializationPointKernelConditionalCoefficientEnergy n r M target
          (grid j) (X z) (initializationStandardizedOutputAmplitudeEuclideanVector n r z)
        rw [← henergy z j]
        exact lt_of_not_ge hhigh
    · exact Or.inl hAevent
  calc
    μ (exposed ⁻¹' band)ᶜ ≤ μ (X ⁻¹' Aᶜ ∪ (lowInA ∪ high)) := measure_mono hsubset
    _ ≤ μ (X ⁻¹' Aᶜ) + (μ lowInA + μ high) := by
      calc
        μ (X ⁻¹' Aᶜ ∪ (lowInA ∪ high)) ≤
            μ (X ⁻¹' Aᶜ) + μ (lowInA ∪ high) := measure_union_le _ _
        _ ≤ μ (X ⁻¹' Aᶜ) + (μ lowInA + μ high) := by
          calc
            _ = μ (lowInA ∪ high) + μ (X ⁻¹' Aᶜ) := by ac_rfl
            _ ≤ (μ lowInA + μ high) + μ (X ⁻¹' Aᶜ) :=
              add_le_add_left (measure_union_le _ _) _
            _ = _ := by ac_rfl
    _ ≤ (μ.map X) Aᶜ + (∑ j : Fin m, lowCost + ∑ j : Fin m, upperCharge j) := by
      rw [hAcomp]
      exact add_le_add_right (add_le_add hlow hhigh) ((μ.map X) Aᶜ)

/-- At every raw sample, the exposed point-kernel section gives the exact
decoded point-score family, for every choice of five output coordinates. -/
theorem initializationEnvironmentDependentPointKernelScoreFamily_eq_decoded
    {n r : ℕ} (target : ℝ → ℝ) (x : ℝ) (a : Fin 5 → Fin r)
    (z : InitializationCoordinate n r → ℝ) (i : Fin 5) :
    initializationEnvironmentDependentActualHiddenKickScoreFamily n r 5 target
      (initializationOuterWeightPointKernelScoreSectionFamily n r x) a z i =
    initialHiddenKickPointScore (nonAmplitudeEnvironmentTuple n r z) target
      (initializationOutputAmplitudeVector n r z) (decodeInitialization z).1 x (a i) := by
  unfold initializationEnvironmentDependentActualHiddenKickScoreFamily
    initializationActualHiddenKickScoreFamily
    initializationOuterWeightPointKernelScoreSectionFamily
    initialHiddenKickPointScore initialHiddenKickScore
  rw [uniformFixedBlockFromOuterWeightMatrixEnvironment_apply]
  rfl

/-- A common-section atlas box at each finite-grid point bounds failure of the
literal decoded point-score lower event.  The exposed-environment failure is
paid once, and each node contributes only its conditional five-dimensional
box charge. -/
theorem
    measure_initializationActualPointScoreFiniteGridLowerEvent_compl_le_of_commonSectionAtlasBoxes
    {n r m M : ℕ} (target : ℝ → ℝ) (grid : Fin m → ℝ)
    (G : Set (OuterWeightMatrixEnvironment n r × (Fin n → Fin r → ℝ)))
    (good : Set (InitializationCoordinate n r → ℝ)) {t : ℝ} (ht : 0 ≤ t)
    {c : ℝ≥0∞}
    (hboxes : ∀ j : Fin m,
      (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
        (initializationEnvironmentDependentActualCommonSectionVolumeAtlasSmallBoxEvent
          n r M target (initializationOuterWeightPointKernelScoreSectionFamily
            n r (grid j)) G t ∩ good) ≤ c) :
    (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
      (initializationActualPointScoreFiniteGridLowerEvent target grid (t ^ 2))ᶜ ≤
      (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
        ((fun z ↦
          (outerWeightMatrixEnvironmentTuple n r z,
            (initializationOuterWeightMatrixEnvironmentHiddenTaylorProjectionPairFunctional
              n r M z).fst)) ⁻¹' G)ᶜ +
      (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
        goodᶜ + ∑ j ∈ (Finset.univ : Finset (Fin m)), c := by
  let μ : Measure (InitializationCoordinate n r → ℝ) := initializationProbabilitySpace n r
  let exposed : (InitializationCoordinate n r → ℝ) →
      OuterWeightMatrixEnvironment n r × (Fin n → Fin r → ℝ) :=
    fun z ↦ (outerWeightMatrixEnvironmentTuple n r z,
      (initializationOuterWeightMatrixEnvironmentHiddenTaylorProjectionPairFunctional
        n r M z).fst)
  let envGood := exposed ⁻¹' G
  let badAt (j : Fin m) : Set (InitializationCoordinate n r → ℝ) :=
    {z | ∑ i, (initialHiddenKickPointScore (nonAmplitudeEnvironmentTuple n r z) target
      (initializationOutputAmplitudeVector n r z) (decodeInitialization z).1 (grid j) i) ^ 2 ≤
        t ^ 2}
  let badGrid := ⋃ j ∈ (Finset.univ : Finset (Fin m)), badAt j ∩ envGood ∩ good
  have hnode (j : Fin m) : μ (badAt j ∩ envGood ∩ good) ≤ c := by
    simpa only [μ, badAt, envGood, exposed] using
      (measure_sum_sq_inter_energyEvent_inter_good_le_of_envActual_volumeAtlasBox
        target (initializationOuterWeightPointKernelScoreSectionFamily n r (grid j))
        (fun z i ↦ initialHiddenKickPointScore (nonAmplitudeEnvironmentTuple n r z)
          target (initializationOutputAmplitudeVector n r z)
          (decodeInitialization z).1 (grid j) i)
        (by
          intro z a i
          exact initializationEnvironmentDependentPointKernelScoreFamily_eq_decoded
            target (grid j) a z i)
        G good ht (hboxes j))
  have hsubset :
      (initializationActualPointScoreFiniteGridLowerEvent target grid (t ^ 2))ᶜ ⊆
        envGoodᶜ ∪ (goodᶜ ∪ badGrid) := by
    intro z hz
    by_cases henv : z ∈ envGood
    · by_cases hgood : z ∈ good
      · have hfailure : ∃ j : Fin m, z ∈ badAt j := by
          change ¬ (∀ j : Fin m, t ^ 2 <
            ∑ i, (initialHiddenKickPointScore (nonAmplitudeEnvironmentTuple n r z) target
              (initializationOutputAmplitudeVector n r z) (decodeInitialization z).1
              (grid j) i) ^ 2) at hz
          rcases not_forall.mp hz with ⟨j, hj⟩
          refine ⟨j, ?_⟩
          change ∑ i, (initialHiddenKickPointScore (nonAmplitudeEnvironmentTuple n r z)
            target (initializationOutputAmplitudeVector n r z) (decodeInitialization z).1
            (grid j) i) ^ 2 ≤ t ^ 2
          exact not_lt.mp hj
        rcases hfailure with ⟨j, hj⟩
        have hj' : z ∈ badAt j := by simpa only [badAt] using hj
        right
        right
        change z ∈ badGrid
        simp only [badGrid, Set.mem_iUnion]
        exact ⟨j, Finset.mem_univ j, ⟨⟨hj', henv⟩, hgood⟩⟩
      · exact Or.inr (Or.inl hgood)
    · exact Or.inl henv
  have hbadGrid : μ badGrid ≤ ∑ j ∈ (Finset.univ : Finset (Fin m)), c := by
    calc
      μ badGrid ≤ ∑ j ∈ (Finset.univ : Finset (Fin m)), μ (badAt j ∩ envGood ∩ good) := by
        simpa only [badGrid] using
          (measure_biUnion_finset_le (Finset.univ : Finset (Fin m))
            (fun j ↦ badAt j ∩ envGood ∩ good) (μ := μ))
      _ ≤ ∑ j ∈ (Finset.univ : Finset (Fin m)), c := by
        apply Finset.sum_le_sum
        intro j hj
        exact hnode j
  calc
    μ (initializationActualPointScoreFiniteGridLowerEvent target grid (t ^ 2))ᶜ ≤
        μ (envGoodᶜ ∪ (goodᶜ ∪ badGrid)) := measure_mono hsubset
    _ ≤ μ envGoodᶜ + (μ goodᶜ + μ badGrid) := by
      calc
        μ (envGoodᶜ ∪ (goodᶜ ∪ badGrid)) ≤ μ envGoodᶜ + μ (goodᶜ ∪ badGrid) :=
          measure_union_le _ _
        _ ≤ μ envGoodᶜ + (μ goodᶜ + μ badGrid) :=
          add_le_add le_rfl (measure_union_le _ _)
    _ ≤ μ envGoodᶜ + (μ goodᶜ + ∑ j ∈ (Finset.univ : Finset (Fin m)), c) :=
      add_le_add le_rfl (add_le_add le_rfl hbadGrid)
    _ = μ envGoodᶜ + μ goodᶜ + ∑ j ∈ (Finset.univ : Finset (Fin m)), c := by
      rw [add_assoc]

/-- Energy-floor and trace-cap bounds on one shared exposed-environment event
instantiate every nodewise common-section atlas box. Only the probability of
that shared event and the Taylor-good-event complement remain to be charged
outside the summed Gaussian box terms. -/
theorem measure_initializationActualPointScoreFiniteGridLowerEvent_compl_le_of_sharedEnergyBand
    {n r m M : ℕ} (target : ℝ → ℝ) (htarget : Continuous target)
    (grid : Fin m → ℝ)
    (G : Set (OuterWeightMatrixEnvironment n r × (Fin n → Fin r → ℝ)))
    (hG : MeasurableSet G) (good : Set (InitializationCoordinate n r → ℝ))
    (hrank : 2 * (M + 3) < r) {epsilon energyFloor energyCeiling sigma t : ℝ}
    (hperturb : ∀ j z, z ∈ good →
      ∀ k : Fin (outerWeightMatrixEnvironmentHiddenTaylorNormalCoordinateChartCount r),
        ∀ i,
          |initializationEnvironmentDependentActualHiddenKickScoreFamily n r 5 target
              (initializationOuterWeightPointKernelScoreSectionFamily n r (grid j))
              (outerWeightMatrixEnvironmentHiddenTaylorNormalCoordinateChartTuple r k) z i -
            initializationEnvironmentDependentFrozenHiddenTaylorCandidateScoreFamilyWithCovectors
              n r M 5 target
                (initializationOuterWeightPointKernelScoreSectionFamily n r (grid j))
                (outerWeightNormalCoordinateTuple r
                  (outerWeightMatrixEnvironmentHiddenTaylorNormalCoordinateChartTuple r k))
                z i| ≤ epsilon)
    (henergyFloor : 0 ≤ energyFloor)
    (hlower : ∀ j ep, ep ∈ G →
      energyFloor ≤ initializationEnvironmentDependentFrozenCommonSectionCoefficientEnergy
        n r M target
          (initializationOuterWeightPointKernelScoreSectionFamily n r (grid j)) ep)
    (hupper : ∀ j ep, ep ∈ G →
      initializationEnvironmentDependentFrozenCommonSectionCoefficientEnergy
        n r M target
          (initializationOuterWeightPointKernelScoreSectionFamily n r (grid j)) ep ≤
        energyCeiling)
    (hT : 0 < 5 * (outerWeightVariance r : ℝ) * energyCeiling)
    (hsigmaSq : sigma ^ 2 ≤
      ((outerWeightVariance r : ℝ) * energyFloor) ^ 5 * (1 / 32 : ℝ) /
        (5 * (outerWeightVariance r : ℝ) * energyCeiling) ^ 4)
    (hthreshold : 0 ≤ t + epsilon) (hsigma : 0 < sigma) (ht : 0 ≤ t) :
    (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
      (initializationActualPointScoreFiniteGridLowerEvent target grid (t ^ 2))ᶜ ≤
      (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
        ((fun z ↦
          (outerWeightMatrixEnvironmentTuple n r z,
            (initializationOuterWeightMatrixEnvironmentHiddenTaylorProjectionPairFunctional
              n r M z).fst)) ⁻¹' G)ᶜ +
      (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
        goodᶜ +
      ∑ j ∈ (Finset.univ : Finset (Fin m)),
        (ENNReal.ofReal ((√(2 * Real.pi) * sigma)⁻¹) *
          ENNReal.ofReal (2 * (Real.sqrt (5 : ℝ) * (t + epsilon)))) ^ 5 := by
  let c : ℝ≥0∞ :=
    (ENNReal.ofReal ((√(2 * Real.pi) * sigma)⁻¹) *
      ENNReal.ofReal (2 * (Real.sqrt (5 : ℝ) * (t + epsilon)))) ^ 5
  have hvcont (j : Fin m) (e : OuterWeightMatrixEnvironment n r) (i : Fin 5) :
      Continuous (initializationOuterWeightPointKernelScoreSectionFamily n r
        (grid j) e i) :=
    continuous_innerKernel_right
      (fixedParametersOfUniformFixedBlock
        (uniformFixedBlockFromOuterWeightMatrixEnvironment n r e)) (grid j)
  have hvmeas (j : Fin m) :
      ∀ i, Measurable (fun ex : OuterWeightMatrixEnvironment n r × ℝ ↦
        initializationOuterWeightPointKernelScoreSectionFamily n r
          (grid j) ex.1 i ex.2) := by
    intro i
    exact measurable_uncurry_outerWeightMatrixEnvironmentPointKernel n r (grid j)
  have hsections (j : Fin m) :
      ∀ e i i', initializationOuterWeightPointKernelScoreSectionFamily n r
        (grid j) e i =
          initializationOuterWeightPointKernelScoreSectionFamily n r (grid j) e i' := by
    intro e i i'
    rfl
  have hbox (j : Fin m) :
      (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
        (initializationEnvironmentDependentActualCommonSectionVolumeAtlasSmallBoxEvent
          n r M target
            (initializationOuterWeightPointKernelScoreSectionFamily n r (grid j)) G t ∩
          good) ≤ c := by
    simpa only [c] using
      (measure_envActual_commonSectionVolumeAtlasBox_inter_good_le_of_perturbation
        (initializationOuterWeightPointKernelScoreSectionFamily n r (grid j)) htarget
        (hvcont j) (hvmeas j) (hsections j) hrank G hG good (epsilon := epsilon)
        (by
          intro z hz k i
          exact hperturb j z hz k i)
        henergyFloor (by
          intro ep hep
          exact hlower j ep hep) (by
          intro ep hep
          exact hupper j ep hep) hT hsigmaSq hthreshold hsigma)
  simpa only [c] using
    (measure_initializationActualPointScoreFiniteGridLowerEvent_compl_le_of_commonSectionAtlasBoxes
      target grid G good ht hbox)

/-- The point-grid atlas needs no bespoke exact-to-Taylor perturbation input:
the existing scaled-factorial comparison supplies it on the common entry
event.  The only remaining non-deterministic inputs are the shared energy and
trace bounds on `G` and the calibrated factorial-good-event complement. -/
theorem
    measure_initializationActualPointScoreGrid_compl_le_of_scaledTaylorEnergyBand
    {n r m M : ℕ} (hn : n ≠ 0) (target : ℝ → ℝ) (htarget : Continuous target)
    (grid : Fin m → ℝ)
    (G : Set (OuterWeightMatrixEnvironment n r × (Fin n → Fin r → ℝ)))
    (hG : MeasurableSet G) (hrank : 2 * (M + 3) < r)
    (B A W H targetCap energyFloor energyCeiling L sigma t : ℝ)
    (htargetBound : ∀ y, |target y| ≤ targetCap)
    (hcenter : 1 ≤ ((n : ℝ) + 1) * H)
    (hA : 0 ≤ A) (hW : 0 ≤ W) (hH : 0 ≤ H)
    (hB : 0 ≤ B) (htargetCapNonneg : 0 ≤ targetCap)
    (hL : 1 ≤ L) (henergyFloor : 0 ≤ energyFloor)
    (hlower : ∀ j ep, ep ∈ G →
      energyFloor ≤ initializationEnvironmentDependentFrozenCommonSectionCoefficientEnergy
        n r M target
          (fun e ↦ initializationOuterWeightPointKernelScoreSectionFamily n r (grid j) e) ep)
    (hupper : ∀ j ep, ep ∈ G →
      initializationEnvironmentDependentFrozenCommonSectionCoefficientEnergy
        n r M target
          (fun e ↦ initializationOuterWeightPointKernelScoreSectionFamily n r (grid j) e) ep ≤
        energyCeiling)
    (hT : 0 < 5 * (outerWeightVariance r : ℝ) * energyCeiling)
    (hsigmaSq : sigma ^ 2 ≤
      ((outerWeightVariance r : ℝ) * energyFloor) ^ 5 * (1 / 32 : ℝ) /
        (5 * (outerWeightVariance r : ℝ) * energyCeiling) ^ 4)
    (hthreshold : 0 ≤ t +
      initializationFullEntryScaledFactorialCauchyHiddenTaylorScoreComparisonEnvelope
        n r M A L W H (B + targetCap) 2)
    (hsigma : 0 < sigma) (ht : 0 ≤ t) :
    (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
      (initializationActualPointScoreFiniteGridLowerEvent target grid (t ^ 2))ᶜ ≤
      (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
        ((fun z ↦
          (outerWeightMatrixEnvironmentTuple n r z,
            (initializationOuterWeightMatrixEnvironmentHiddenTaylorProjectionPairFunctional
              n r M z).fst)) ⁻¹' G)ᶜ +
      (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
        (initializationFullEntryScaledFactorialCauchyHiddenGoodEvent n r B A W H L)ᶜ +
      ∑ j ∈ (Finset.univ : Finset (Fin m)),
        (ENNReal.ofReal ((√(2 * Real.pi) * sigma)⁻¹) *
          ENNReal.ofReal (2 * (Real.sqrt (5 : ℝ) *
            (t + initializationFullEntryScaledFactorialCauchyHiddenTaylorScoreComparisonEnvelope
              n r M A L W H (B + targetCap) 2)))) ^ 5 := by
  let μ : Measure (InitializationCoordinate n r → ℝ) := initializationProbabilitySpace n r
  let good := initializationFullEntryScaledFactorialCauchyHiddenGoodEvent n r B A W H L
  let epsilon := initializationFullEntryScaledFactorialCauchyHiddenTaylorScoreComparisonEnvelope
    n r M A L W H (B + targetCap) 2
  let v : Fin m → OuterWeightMatrixEnvironment n r → Fin 5 → ℝ → ℝ :=
    fun j e ↦ initializationOuterWeightPointKernelScoreSectionFamily n r (grid j) e
  let c : ℝ≥0∞ :=
    (ENNReal.ofReal ((√(2 * Real.pi) * sigma)⁻¹) *
      ENNReal.ofReal (2 * (Real.sqrt (5 : ℝ) * (t + epsilon)))) ^ 5
  have hR : 0 ≤ B + targetCap := add_nonneg hB htargetCapNonneg
  have hvcont (j : Fin m) : ∀ e i, Continuous (v j e i) := by
    intro e i
    exact continuous_innerKernel_right
      (fixedParametersOfUniformFixedBlock
        (uniformFixedBlockFromOuterWeightMatrixEnvironment n r e)) (grid j)
  have hvmeas (j : Fin m) : ∀ i,
      Measurable (fun ex : OuterWeightMatrixEnvironment n r × ℝ ↦ v j ex.1 i ex.2) := by
    intro i
    exact measurable_uncurry_outerWeightMatrixEnvironmentPointKernel n r (grid j)
  have hsections (j : Fin m) : ∀ e i i', v j e i = v j e i' := by
    intro e i i'
    rfl
  have hresidual : ∀ z ∈ good, ∀ y ∈ Icc (-1 : ℝ) 1,
      |initialResidualOffset (nonAmplitudeEnvironmentTuple n r z) target y| ≤ B + targetCap := by
    intro z hz y hy
    exact fullEntryEvent_abs_initialResidualOffset_le_target_envelope B A W H z hz.1
      target htargetBound y
  have hperturb (j : Fin m) : ∀ z ∈ good,
      ∀ k : Fin (outerWeightMatrixEnvironmentHiddenTaylorNormalCoordinateChartCount r),
        ∀ i,
          |initializationEnvironmentDependentActualHiddenKickScoreFamily n r 5 target
              (v j) (outerWeightMatrixEnvironmentHiddenTaylorNormalCoordinateChartTuple r k) z i -
            initializationEnvironmentDependentFrozenHiddenTaylorCandidateScoreFamilyWithCovectors
              n r M 5 target (v j)
              (outerWeightNormalCoordinateTuple r
                (outerWeightMatrixEnvironmentHiddenTaylorNormalCoordinateChartTuple r k)) z i|
            ≤ epsilon := by
    intro z hz k i
    have hz' : z ∈ initializationFullEntryScaledFactorialCauchyHiddenGoodEvent
        n r B A W H L := by
      simpa only [good] using hz
    have hsection' : ∀ j' : Fin 5, ∀ y ∈ Icc (-1 : ℝ) 1,
        |v j (outerWeightMatrixEnvironmentTuple n r z) j' y| ≤ 2 := by
      intro j' y hy
      change |innerKernel
        (fixedParametersOfUniformFixedBlock
          (uniformFixedBlockFromOuterWeightMatrixEnvironment n r
            (outerWeightMatrixEnvironmentTuple n r z))) (grid j) y| ≤ 2
      exact abs_innerKernel_le_two
        (fixedParametersOfUniformFixedBlock
          (uniformFixedBlockFromOuterWeightMatrixEnvironment n r
            (outerWeightMatrixEnvironmentTuple n r z)))
        (Nat.pos_of_ne_zero hn) (grid j) y
    have hcmp :=
      pointScoreScaledTaylorComparison B A W H (B + targetCap) 2 hL hcenter hW hR hz' M target (v j)
        (outerWeightMatrixEnvironmentHiddenTaylorNormalCoordinateChartTuple r k)
        htarget (hvcont j) (hresidual z hz') hsection' i
    have henvelope :=
      fullEntryEvent_initializationScoreComparisonErrorOfTail_le_scaledFactorialCauchyEnvelope
        B A W H (B + targetCap) 2 hA hW hH hR (by norm_num) hL z hz'.1 M
    simpa only [epsilon, v, initializationEnvironmentDependentActualHiddenKickScoreFamily,
      initializationEnvironmentDependentFrozenHiddenTaylorCandidateScoreFamily,
      initializationEnvironmentDependentFrozenHiddenTaylorCandidateScoreFamilyWithCovectors,
      initializationCoordinateCovectorFamily_eq_outerWeightNormalCoordinateTuple] using
      hcmp.trans henvelope
  have hbox (j : Fin m) :
      μ (initializationEnvironmentDependentActualCommonSectionVolumeAtlasSmallBoxEvent
        n r M target (v j) G t ∩ good) ≤ c := by
    simpa only [μ, c, epsilon] using
      (measure_envActual_commonSectionVolumeAtlasBox_inter_good_le_of_perturbation
        (v j) htarget (hvcont j) (hvmeas j) (hsections j) hrank G hG good
        (hperturb j) henergyFloor (hlower j) (hupper j) hT hsigmaSq hthreshold hsigma)
  simpa only [μ, good, c, epsilon, v] using
    (measure_initializationActualPointScoreFiniteGridLowerEvent_compl_le_of_commonSectionAtlasBoxes
      target grid G good ht hbox)

end

end MMNNTrain
