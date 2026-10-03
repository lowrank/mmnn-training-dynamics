import MMNNTrain.Initialization.Fields.Score.InitializationActualPointScoreScheduledTail
import MMNNTrain.Initialization.Fields.Score.InitializationActualPointScoreSharedEnergyBandTail
import MMNNTrain.Paper.ExactKickPointScoreH10GridPromotion
import MMNNTrain.Initialization.EntryKick.Fields.InitializationPostKickMixedAnalyticCurveNetSchedule
import MMNNTrain.Initialization.EntryEvent.InitializationFullEntryGaussianTrainableUniformBound
import MMNNTrain.Dynamics.Schedules.LogarithmicHiddenRankTailRate
import MMNNTrain.Initialization.Conditioning.Amplitudes.InitializationStandardizedAmplitudeEnergyShellLogThreshold
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Scheduled lower side of the literal shared point-score energy band

The scaled-factorial determinant schedule supplies a measurable common
environment event.  Its determinant floor and the trace bound give the exact
fifth singular-value margin required by the point-kernel energy estimate.
This module composes that existing charge with the shared two-sided energy
band, retaining the upper-energy and residual-tail inputs explicitly.
-/

namespace MMNNTrain

open Filter MeasureTheory Topology
open scoped ENNReal

noncomputable section

/-- The manuscript-calibrated point-kernel determinant schedule supplies the
environment margin needed for the literal shared coefficient-energy band.
The shared environment failure is paid once; the low-energy margin and upper
energy costs are summed over the finite score grid. -/
theorem
    measure_initializationActualPointScoreCommonSectionEnergyBandEvent_preimage_compl_le_of_scaledPointKernelSchedule
    {n r m sourceN referenceN M : ℕ} (k : Fin n)
    (B A W delta eta tau xEpsilon cosineEpsilon : ℝ)
    (grid : Fin m → ℝ) {sineEpsilon q : ℝ}
    (H L deviation : ℝ)
    (hn : n ≠ 0) (hr : r ≠ 0) (hsourceN : 0 < sourceN)
    (hrefN : 0 < referenceN) (hq : 0 < q) (hq_le_one : q ≤ 1)
    (hB : 0 ≤ B) (hA : 0 ≤ A) (hW : 0 ≤ W) (hH : 0 ≤ H)
    (hdelta : 0 ≤ delta) (hdelta_lt_one : delta < 1)
    (hdelta_rank : 2 / (9 * (r : ℝ) + 2) ≤ delta)
    (heta : 0 ≤ eta) (htau : 0 ≤ tau)
    (hxEpsilon : 0 ≤ xEpsilon) (hcosineEpsilon : 0 < cosineEpsilon)
    (hsineEpsilon : 0 ≤ sineEpsilon)
    (hLscheduled : L = factorialCauchyAllOrderCalibrationAmplitude r (q / 8))
    (hdeviationScheduled : deviation =
      initializationOuterFeatureMatrixFiberGaussianChordRelativeBandProfileMeshDeviation
        n delta eta)
    (hcenter : 1 ≤ ((n : ℝ) + 1) * H)
    (hsmall : initializationFrozenHiddenTaylorScaledGaussianChordUniformError
      n r M H L ≤ 1)
    (hL : 1 ≤ L) (d : ℝ) (hd : 0 < d)
    (hdetRef : ∀ x ∈ Set.Icc (-1 : ℝ) 1,
      d ≤ (initializationGaussianChordReferenceTripleKernelFiveTestMatrixGeneral n r
        (uniformSineFeatureLimitPointCompactSection x)).det)
    (hmarginBudget : 600 * initializationPointKernelScaledActualMarginError n r
      sourceN referenceN M H L deviation tau xEpsilon cosineEpsilon sineEpsilon *
        (1 + initializationPointKernelScaledActualMarginError n r sourceN referenceN M H L
          deviation tau xEpsilon cosineEpsilon sineEpsilon) ^ 4 ≤ d / (2 * 3 ^ 5))
    (hgridIcc : ∀ j, grid j ∈ Set.Icc (-1 : ℝ) 1)
    {target : RealTrigPolynomial}
    {covarianceRadius biasCap envelopeRadius energyFloor energyCeiling u
      amplitudeCap residualCap : ℝ}
    (hBcap : B ≤ biasCap)
    (hcovarianceRadius : 0 < covarianceRadius) (hbiasCap : 0 ≤ biasCap)
    (hbudget : energyFloor + covarianceRadius *
      ((biasCap + target.coefficientSum) * 2 + envelopeRadius) ^ 2 ≤ u ^ 2 / 3)
    (henvelopeRadius : 0 < envelopeRadius) (hu : 0 ≤ u)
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
          (n := n) (r := r) (M := M)
          target grid energyFloor energyCeiling)ᶜ ≤
      initializationPointKernelScaledActualMarginRelativeBandFailureCharge n r sourceN
        referenceN m B A W H delta eta tau xEpsilon cosineEpsilon sineEpsilon q +
        (∑ j : Fin m, (
          ENNReal.ofReal (((2 / 9 : ℝ) * (n : ℝ)⁻¹) / covarianceRadius ^ 2) +
            ENNReal.ofReal (((1 / 3 : ℝ) * 2 ^ 2) / envelopeRadius ^ 2) +
            (ENNReal.ofReal ((√(2 * Real.pi) *
              Real.sqrt ((d / (2 * 3 ^ 5)) / 20 ^ 4))⁻¹) *
              ENNReal.ofReal (2 * u)) ^ 5)) +
        (ENNReal.ofReal (∑ _k : Fin n,
          2 * Real.exp (-amplitudeCap ^ 2 / (2 * (1 / 3 : ℝ)))) + residualCharge) := by
  subst L
  subst deviation
  let marginFloor : ℝ := d / (2 * 3 ^ 5)
  let marginSigma : ℝ := Real.sqrt (marginFloor / 20 ^ 4)
  let E : Set (NonAmplitudeEnvironment n r) :=
    initializationPointKernelConditionalEnergyDeterminantEnvironmentGoodSet
      (n := n) (r := r) (m := m) (M := M) grid biasCap marginFloor
  let X := nonAmplitudeEnvironmentTuple n r
  let lowCost : ℝ≥0∞ :=
    ENNReal.ofReal (((2 / 9 : ℝ) * (n : ℝ)⁻¹) / covarianceRadius ^ 2) +
      ENNReal.ofReal (((1 / 3 : ℝ) * 2 ^ 2) / envelopeRadius ^ 2) +
      (ENNReal.ofReal ((√(2 * Real.pi) * marginSigma)⁻¹) *
        ENNReal.ofReal (2 * u)) ^ 5
  let upperCost : ℝ≥0∞ := ENNReal.ofReal (∑ _k : Fin n,
    2 * Real.exp (-amplitudeCap ^ 2 / (2 * (1 / 3 : ℝ)))) + residualCharge
  have hmarginFloor : 0 < marginFloor := by
    dsimp [marginFloor]
    positivity
  have hmarginSigma : 0 < marginSigma := by
    dsimp [marginSigma]
    positivity
  have hmarginSigmaSq : marginSigma ^ 2 = marginFloor / 20 ^ 4 := by
    dsimp [marginSigma]
    exact Real.sq_sqrt (by positivity)
  have hmarginFailure :=
    measure_map_initializationPointKernelConditionalEnergyDeterminantEnvironmentGoodSet_compl_le_relativeBand
      k B A W H delta eta tau xEpsilon cosineEpsilon d biasCap grid
      (sineEpsilon := sineEpsilon) (q := q)
      hn hr hsourceN hrefN hq hq_le_one hB hA hW hH hdelta hdelta_lt_one
      hdelta_rank heta htau hxEpsilon hcosineEpsilon hsineEpsilon hcenter hsmall hL
      hd hdetRef hmarginBudget hBcap hgridIcc
  have hE : MeasurableSet E := by
    exact measurableSet_initializationPointKernelConditionalEnergyDeterminantEnvironmentGoodSet
      (n := n) (r := r) (m := m) (M := M) grid biasCap marginFloor
  have hmarginFailure' :
      ((initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).map X)
        Eᶜ ≤ initializationPointKernelScaledActualMarginRelativeBandFailureCharge n r
          sourceN referenceN m B A W H delta eta tau xEpsilon cosineEpsilon sineEpsilon q := by
    simpa [E, X, marginFloor,
      initializationPointKernelScaledActualMarginRelativeBandFailureCharge] using hmarginFailure
  have hbias : ∀ e ∈ E,
      |outerWeightMatrixEnvironmentOutputBias n r
        (outerWeightMatrixEnvironmentTuple n r (nonAmplitudeEnvironmentLift n r e))| ≤ biasCap :=
    fun _ he ↦ he.1
  have hmargin : ∀ e ∈ E, ∀ j : Fin m,
      marginSigma ≤ LinearMap.singularValues
        (initializationFrozenHiddenTaylorPointKernelAdaptedAnalysisMap n r M e (grid j)) 4 := by
    intro e he j
    exact initializationPointKernelConditionalEnergyDeterminantEnvironmentGoodSet_margin
      hn grid biasCap marginFloor marginSigma hmarginFloor hmarginSigma
      (by rw [hmarginSigmaSq]) he j
  have hband :=
    measure_initializationActualPointScoreCommonSectionEnergyBandEvent_preimage_compl_le_of_sharedUpperEvent
      hn target grid E hE hcovarianceRadius hbiasCap hbias henvelopeRadius hu hbudget
      hmarginSigma hmargin hamplitudeCap hresidualCap henergyCeiling hresidualTail
  have hband' :
      (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
        ((fun z ↦
          (outerWeightMatrixEnvironmentTuple n r z,
            (initializationOuterWeightMatrixEnvironmentHiddenTaylorProjectionPairFunctional
              n r M z).fst)) ⁻¹'
          initializationActualPointScoreCommonSectionEnergyBandEvent
            (n := n) (r := r) (M := M)
            target grid energyFloor energyCeiling)ᶜ ≤
        ((initializationProbabilitySpace n r :
          Measure (InitializationCoordinate n r → ℝ)).map X) Eᶜ +
          (∑ j : Fin m, lowCost) + upperCost := by
    simpa [X, E, lowCost, upperCost, marginSigma, add_assoc] using hband
  calc
    _ ≤ (((initializationProbabilitySpace n r :
        Measure (InitializationCoordinate n r → ℝ)).map X) Eᶜ +
          (∑ j : Fin m, lowCost)) + upperCost := hband'
    _ ≤ (initializationPointKernelScaledActualMarginRelativeBandFailureCharge n r
          sourceN referenceN m B A W H delta eta tau xEpsilon cosineEpsilon sineEpsilon q +
          (∑ j : Fin m, lowCost)) + upperCost := by
      exact add_le_add_left
        (add_le_add_left hmarginFailure' (∑ j : Fin m, lowCost)) upperCost
    _ = _ := by
      simp only [lowCost, upperCost, marginSigma, marginFloor,
        add_assoc]

end

/-- Convert one already-charged shared coefficient-energy band into the
literal exact point-score finite-grid lower tail. The shared environment and
factorial-good-event failures are each paid once. -/
theorem measure_initializationActualPointScoreFiniteGridLowerEvent_compl_le_of_chargedSharedEnergyBand
    {n r m M : ℕ} (hn : n ≠ 0) (target : RealTrigPolynomial)
    (grid : Fin m → ℝ)
    (G : Set (OuterWeightMatrixEnvironment n r × (Fin n → Fin r → ℝ)))
    (hG : MeasurableSet G) (hrank : 2 * (M + 3) < r)
    {B A W H targetCap energyFloor energyCeiling L sigma t : ℝ}
    (htargetBound : ∀ y, |target.eval y| ≤ targetCap)
    (hcenter : 1 ≤ ((n : ℝ) + 1) * H)
    (hA : 0 ≤ A) (hW : 0 ≤ W) (hH : 0 ≤ H) (hB : 0 ≤ B)
    (htargetCapNonneg : 0 ≤ targetCap) (hL : 1 ≤ L)
    (henergyFloor : 0 ≤ energyFloor)
    (hlower : ∀ j ep, ep ∈ G →
      energyFloor ≤ initializationEnvironmentDependentFrozenCommonSectionCoefficientEnergy
        n r M target.eval
          (initializationOuterWeightPointKernelScoreSectionFamily n r (grid j)) ep)
    (hupper : ∀ j ep, ep ∈ G →
      initializationEnvironmentDependentFrozenCommonSectionCoefficientEnergy n r M target.eval
        (initializationOuterWeightPointKernelScoreSectionFamily n r (grid j)) ep ≤
        energyCeiling)
    (hT : 0 < 5 * (outerWeightVariance r : ℝ) * energyCeiling)
    (hsigmaSq : sigma ^ 2 ≤
      ((outerWeightVariance r : ℝ) * energyFloor) ^ 5 * (1 / 32 : ℝ) /
        (5 * (outerWeightVariance r : ℝ) * energyCeiling) ^ 4)
    (hthreshold : 0 ≤ t +
      initializationFullEntryScaledFactorialCauchyHiddenTaylorScoreComparisonEnvelope
        n r M A L W H (B + targetCap) 2)
    (hsigma : 0 < sigma) (ht : 0 ≤ t)
    {bandFailure goodFailure : ℝ≥0∞}
    (hbandFailure :
      (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
        ((fun z ↦
          (outerWeightMatrixEnvironmentTuple n r z,
            (initializationOuterWeightMatrixEnvironmentHiddenTaylorProjectionPairFunctional
              n r M z).fst)) ⁻¹' G)ᶜ ≤ bandFailure)
    (hgoodFailure :
      (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
        (initializationFullEntryScaledFactorialCauchyHiddenGoodEvent
          n r B A W H L)ᶜ ≤ goodFailure) :
    (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
      (initializationActualPointScoreFiniteGridLowerEvent target.eval grid (t ^ 2))ᶜ ≤
      bandFailure + goodFailure +
        ∑ j ∈ (Finset.univ : Finset (Fin m)),
          (ENNReal.ofReal ((√(2 * Real.pi) * sigma)⁻¹) *
            ENNReal.ofReal (2 * (Real.sqrt (5 : ℝ) *
              (t + initializationFullEntryScaledFactorialCauchyHiddenTaylorScoreComparisonEnvelope
                n r M A L W H (B + targetCap) 2)))) ^ 5 := by
  let μ : Measure (InitializationCoordinate n r → ℝ) := initializationProbabilitySpace n r
  let good := initializationFullEntryScaledFactorialCauchyHiddenGoodEvent n r B A W H L
  have hscore :=
    measure_initializationActualPointScoreGrid_compl_le_of_scaledTaylorEnergyBand
      hn target.eval target.continuous_eval grid G hG hrank B A W H targetCap
      energyFloor energyCeiling L sigma t htargetBound hcenter hA hW hH hB
      htargetCapNonneg hL henergyFloor hlower hupper hT hsigmaSq hthreshold hsigma ht
  calc
    μ (initializationActualPointScoreFiniteGridLowerEvent target.eval grid (t ^ 2))ᶜ ≤
        μ ((fun z ↦
          (outerWeightMatrixEnvironmentTuple n r z,
            (initializationOuterWeightMatrixEnvironmentHiddenTaylorProjectionPairFunctional
              n r M z).fst)) ⁻¹' G)ᶜ +
          μ goodᶜ +
          ∑ j ∈ (Finset.univ : Finset (Fin m)),
            (ENNReal.ofReal ((√(2 * Real.pi) * sigma)⁻¹) *
              ENNReal.ofReal (2 * (Real.sqrt (5 : ℝ) *
                (t + initializationFullEntryScaledFactorialCauchyHiddenTaylorScoreComparisonEnvelope
                  n r M A L W H (B + targetCap) 2)))) ^ 5 := by
      simpa only [μ, good] using hscore
    _ ≤ bandFailure + goodFailure +
          ∑ j ∈ (Finset.univ : Finset (Fin m)),
            (ENNReal.ofReal ((√(2 * Real.pi) * sigma)⁻¹) *
              ENNReal.ofReal (2 * (Real.sqrt (5 : ℝ) *
                (t + initializationFullEntryScaledFactorialCauchyHiddenTaylorScoreComparisonEnvelope
                  n r M A L W H (B + targetCap) 2)))) ^ 5 := by
      have hcharges := add_le_add hbandFailure hgoodFailure
      simpa only [add_assoc] using
        (add_le_add_left hcharges
          (∑ j ∈ (Finset.univ : Finset (Fin m)),
            (ENNReal.ofReal ((√(2 * Real.pi) * sigma)⁻¹) *
              ENNReal.ofReal (2 * (Real.sqrt (5 : ℝ) *
                (t + initializationFullEntryScaledFactorialCauchyHiddenTaylorScoreComparisonEnvelope
                  n r M A L W H (B + targetCap) 2)))) ^ 5))

/-- Discharge the shared band's residual-norm tail from the existing
logarithmic good-environment estimate. The Gaussian residual charge is thus
explicitly split into one scheduled environment failure and the logarithmic
fiber tail, while the standardized-amplitude charge remains shared over the
whole grid. -/
theorem
    measure_initializationActualPointScoreCommonSectionEnergyBandEvent_preimage_compl_le_of_sharedUpperEvent_goodEnvironment
    {n r m M N : ℕ} (hn : n ≠ 0) (target : RealTrigPolynomial)
    (grid : Fin m → ℝ) (A : Set (NonAmplitudeEnvironment n r)) (hA : MeasurableSet A)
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
    (hamplitudeCap : 0 ≤ amplitudeCap) (hresidualCapNonneg : 0 ≤ residualCap)
    (henergyCeiling : energyCeiling = 4 * amplitudeCap ^ 2 * residualCap ^ 2)
    (deltaEnv environmentBiasCap D : ℝ) (hBenv : 0 ≤ environmentBiasCap)
    (hD : 0 ≤ D) (hlog : 1 < Real.log (n : ℝ))
    (hresidualCap : residualCap = environmentBiasCap + target.coefficientSum +
      frozenResidualNormLogarithmicRadius n D) :
    (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
      ((fun z ↦
        (outerWeightMatrixEnvironmentTuple n r z,
          (initializationOuterWeightMatrixEnvironmentHiddenTaylorProjectionPairFunctional
            n r M z).fst)) ⁻¹'
        initializationActualPointScoreCommonSectionEnergyBandEvent
          (n := n) (r := r) (M := M) target grid energyFloor energyCeiling)ᶜ ≤
      (((initializationProbabilitySpace n r :
          Measure (InitializationCoordinate n r → ℝ)).map
            (nonAmplitudeEnvironmentTuple n r)) Aᶜ +
        ((Finset.univ : Finset (Fin m)).sum fun _j : Fin m =>
          ENNReal.ofReal (((2 / 9 : ℝ) * (n : ℝ)⁻¹) / covarianceRadius ^ 2) +
            ENNReal.ofReal (((1 / 3 : ℝ) * 2 ^ 2) / envelopeRadius ^ 2) +
            (ENNReal.ofReal ((√(2 * Real.pi) * marginSigma)⁻¹) *
              ENNReal.ofReal (2 * u)) ^ 5)) +
        (ENNReal.ofReal (∑ _k : Fin n,
          2 * Real.exp (-amplitudeCap ^ 2 / (2 * (1 / 3 : ℝ)))) +
          (((initializationProbabilitySpace n r :
            Measure (InitializationCoordinate n r → ℝ)).map
              (nonAmplitudeEnvironmentTuple n r))
            (scheduledAdaptedChordGoodEnvironmentEvent n r M N deltaEnv environmentBiasCap)ᶜ +
            ENNReal.ofReal (logarithmicTailTolerance n D))) := by
  let μ : Measure (InitializationCoordinate n r → ℝ) := initializationProbabilitySpace n r
  let X := nonAmplitudeEnvironmentTuple n r
  let G := scheduledAdaptedChordGoodEnvironmentEvent n r M N deltaEnv environmentBiasCap
  let residualCharge : ℝ≥0∞ := (μ.map X) Gᶜ + ENNReal.ofReal (logarithmicTailTolerance n D)
  have hresidual := measure_frozenResidualUnmultipliedNormFailure_le_of_goodEnvironment
    (r := r) (M := M) (N := N) hn target deltaEnv environmentBiasCap D hBenv hD hlog
  have hresidualTail :
      μ {z | residualCap <
        ‖frozenHiddenTaylorConditionalResidualSectionL2 n r M (X z)
          (initializationStandardizedOutputAmplitudeEuclideanVector n r z) target.eval
          (fun _ ↦ 1) target.continuous_eval continuous_const‖} ≤ residualCharge := by
    simpa only [μ, X, G, hresidualCap, residualCharge] using hresidual
  have hband :=
    measure_initializationActualPointScoreCommonSectionEnergyBandEvent_preimage_compl_le_of_sharedUpperEvent
      hn target grid A hA hcovarianceRadius hbiasCap hbias henvelopeRadius hu hbudget
      hmarginSigma hmargin hamplitudeCap hresidualCapNonneg henergyCeiling
      (residualCharge := residualCharge) hresidualTail
  simpa only [μ, X, G, residualCharge, add_assoc] using hband

/-- The H10 affine source grid is only polylogarithmic in width.  The fixed
rank-exponential normal-response charge therefore remains below every
inverse-logarithmic budget after union over all grid nodes.  This is the
nodewise term in the H10 shared-normal-band promotion, not an additional
small-ball union loss. -/
theorem eventually_exactKickPointScoreH10NormalResponseNodeCharge_lt
    {R D : ℝ} (hR : 2 ≤ R) (hD : 0 ≤ D) :
    ∀ᶠ n : ℕ in atTop,
      let r := logarithmicHiddenRank R n
      let Kkick := D / 3 + 3 / 8
      let KH10 := D / 3 + 3 / 4
      let u := logarithmicTailTolerance n Kkick / 40
      let N : ℕ := Nat.ceil (6 * (Real.log (n : ℝ)) ^ KH10 / u)
      (∑ _j : Fin (N + 1), ENNReal.ofReal (Real.exp (-(r : ℝ) / 32))) ≤
        ENNReal.ofReal (logarithmicTailTolerance n D) := by
  let Kkick : ℝ := D / 3 + 3 / 8
  let KH10 : ℝ := D / 3 + 3 / 4
  let P : ℝ := KH10 + Kkick
  have hP : 0 < P := by dsimp [P, KH10, Kkick]; linarith
  have hmesh := eventually_const_mul_log_rpow_lt_width_quarter 240 P
  have hnode :=
    eventually_natCast_pow_mul_exp_neg_logarithmicHiddenRank_lt_logarithmicTailTolerance
      hR 1 (1 / 32) D 1 (by norm_num) (by norm_num) hD
  have hlogAtTop : Tendsto (fun n : ℕ ↦ Real.log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [hmesh, hnode, hlogAtTop.eventually (eventually_gt_atTop 1),
    eventually_ge_atTop (16 : ℕ)] with n hmesh hnode hlog hn16
  let r := logarithmicHiddenRank R n
  let L := Real.log (n : ℝ)
  let u := logarithmicTailTolerance n Kkick / 40
  let N : ℕ := Nat.ceil (6 * L ^ KH10 / u)
  have hL : 1 < L := hlog
  have hLnonneg : 0 ≤ L := by linarith
  have hKkick : 0 < Kkick := by dsimp [Kkick]; linarith
  have hKH10 : 0 < KH10 := by dsimp [KH10]; linarith
  have hu : 0 < u := by
    dsimp [u]
    exact div_pos (logarithmicTailTolerance_pos (by omega) Kkick) (by norm_num)
  have htailRadius :
      6 * L ^ KH10 / u = 240 * L ^ P := by
    have huForm : u = L ^ (-Kkick) / 40 := by
      dsimp [u, logarithmicTailTolerance]
    have hLpos : 0 < L := by linarith
    rw [huForm, Real.rpow_neg hLnonneg]
    calc
      6 * L ^ KH10 / ((L ^ Kkick)⁻¹ / 40) =
          240 * (L ^ KH10 * L ^ Kkick) := by
        field_simp [ne_of_gt (Real.rpow_pos_of_pos hLpos Kkick)] <;> ring
      _ = 240 * L ^ P := by
        rw [← Real.rpow_add hLpos]
  have hceil : ((N + 1 : ℕ) : ℝ) < 240 * L ^ P + 2 := by
    dsimp only [N]
    have harg : 0 ≤ 6 * L ^ KH10 / u := by positivity
    have hceil' := Nat.ceil_lt_add_one harg
    have hcast : ((Nat.ceil (6 * L ^ KH10 / u) : ℕ) : ℝ) <
        6 * L ^ KH10 / u + 1 := hceil'
    rw [Nat.cast_add, Nat.cast_one]
    calc
      ((Nat.ceil (6 * L ^ KH10 / u) : ℕ) : ℝ) + 1 <
          (6 * L ^ KH10 / u + 1) + 1 := by
        linarith [hcast]
      _ = 240 * L ^ P + 2 := by rw [htailRadius]; ring
  have hquarter : (n : ℝ) ^ ((1 : ℝ) / 4) + 2 ≤ (n : ℝ) := by
    have hnReal : (16 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn16
    have hroot : (n : ℝ) ^ ((1 : ℝ) / 4) ≤ Real.sqrt (n : ℝ) := by
      rw [Real.sqrt_eq_rpow]
      exact Real.rpow_le_rpow_of_exponent_le (by nlinarith) (by norm_num)
    have hsqrt : Real.sqrt (n : ℝ) ≤ (n : ℝ) / 2 := by
      rw [Real.sqrt_le_iff]
      constructor
      · positivity
      · nlinarith [Real.sq_sqrt (show 0 ≤ (n : ℝ) by positivity), hnReal]
    calc
      (n : ℝ) ^ ((1 : ℝ) / 4) + 2 ≤ Real.sqrt (n : ℝ) + 2 := by gcongr
      _ ≤ (n : ℝ) / 2 + 2 := by gcongr
      _ ≤ (n : ℝ) := by nlinarith
  have hNle : N + 1 ≤ n := by
    have hmesh' : 240 * L ^ P < (n : ℝ) ^ ((1 : ℝ) / 4) := by
      simpa only [P] using hmesh
    have hcastLt : ((N + 1 : ℕ) : ℝ) < (n : ℝ) := by
      calc
        ((N + 1 : ℕ) : ℝ) ≤ 240 * L ^ P + 2 := hceil.le
        _ < (n : ℝ) ^ ((1 : ℝ) / 4) + 2 := by linarith
        _ ≤ (n : ℝ) := hquarter
    exact_mod_cast hcastLt.le
  have hnode' :
      ((N + 1 : ℕ) : ℝ) * Real.exp (-(r : ℝ) / 32) ≤
        logarithmicTailTolerance n D := by
    have hgridLe : ((N + 1 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast hNle
    have hmul : ((N + 1 : ℕ) : ℝ) * Real.exp (-(r : ℝ) / 32) ≤
        (n : ℝ) * Real.exp (-(r : ℝ) / 32) :=
      mul_le_mul_of_nonneg_right hgridLe (Real.exp_pos _).le
    dsimp only [r] at hmul ⊢
    have hnodeCast : (n : ℝ) *
        Real.exp (-((1 / 32 : ℝ) * (logarithmicHiddenRank R n : ℝ))) <
        logarithmicTailTolerance n D := by
      simpa only [one_mul, pow_one] using hnode
    have hexpNode : -((1 / 32 : ℝ) * (logarithmicHiddenRank R n : ℝ)) =
        -(logarithmicHiddenRank R n : ℝ) / 32 := by ring
    rw [hexpNode] at hnodeCast
    exact (hmul.trans_lt hnodeCast).le
  have hsum :
      (∑ _j : Fin (N + 1), ENNReal.ofReal (Real.exp (-(r : ℝ) / 32))) =
        ENNReal.ofReal (((N + 1 : ℕ) : ℝ) * Real.exp (-(r : ℝ) / 32)) := by
    rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
    rw [← ENNReal.ofReal_natCast (N + 1), ← ENNReal.ofReal_mul
      (by positivity : 0 ≤ ((N + 1 : ℕ) : ℝ))]
  have hsumLe :
      (∑ _j : Fin (N + 1), ENNReal.ofReal (Real.exp (-(r : ℝ) / 32))) ≤
        ENNReal.ofReal (logarithmicTailTolerance n D) := by
    rw [hsum]
    exact ENNReal.ofReal_le_ofReal hnode'
  simpa only [r, Kkick, KH10, u, N] using hsumLe

/-- The H10 grid cardinality consumes only `Kkick + KH10` logarithmic powers,
while the fifth-power node radius supplies `5 * Kkick`.  The difference is
`D + 3/4`, leaving enough logarithmic slack to absorb any fixed atlas
constant. -/
theorem eventually_exactKickPointScoreH10Grid_fifthPowerRadius_lt
    {D : ℝ} (hD : 0 ≤ D) (K : ℝ) (hK : 0 ≤ K) :
    ∀ᶠ n : ℕ in atTop,
      let Kkick := D / 3 + 3 / 8
      let KH10 := D / 3 + 3 / 4
      let u := logarithmicTailTolerance n Kkick / 40
      let N : ℕ := Nat.ceil (6 * (Real.log (n : ℝ)) ^ KH10 / u)
      ((N + 1 : ℕ) : ℝ) * (K * u ^ 5) ≤ logarithmicTailTolerance n D := by
  let Kkick : ℝ := D / 3 + 3 / 8
  let KH10 : ℝ := D / 3 + 3 / 4
  let P : ℝ := KH10 + Kkick
  have hP : 0 ≤ P := by dsimp [P, KH10, Kkick]; linarith
  have hmesh := eventually_const_mul_log_rpow_lt_width_quarter 240 P
  have hlog : Tendsto (fun n : ℕ ↦ Real.log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hslackBase : Tendsto (fun n : ℕ ↦ (Real.log (n : ℝ)) ^ (-(3 / 4 : ℝ)))
      atTop (𝓝 0) := by
    convert (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 3 / 4)).comp hlog using 1 <;> rfl
  let C : ℝ := 242 * (K / 40 ^ 5)
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hslackRate : Tendsto
      (fun n : ℕ ↦ C * (Real.log (n : ℝ)) ^ (-(3 / 4 : ℝ))) atTop (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_const_nhds.mul hslackBase :
      Tendsto (fun n : ℕ ↦ C * (Real.log (n : ℝ)) ^ (-(3 / 4 : ℝ))) atTop (𝓝 (C * 0)))
  filter_upwards [hmesh, hslackRate.eventually (Iio_mem_nhds zero_lt_one),
    hlog.eventually (eventually_gt_atTop 1)] with n hmesh hslack hn
  let L : ℝ := Real.log (n : ℝ)
  let u := logarithmicTailTolerance n Kkick / 40
  let N : ℕ := Nat.ceil (6 * L ^ KH10 / u)
  have hL : 1 < L := by dsimp [L]; exact hn
  have hLpos : 0 < L := zero_lt_one.trans hL
  have hLnonneg : 0 ≤ L := hLpos.le
  have hKkick : 0 < Kkick := by dsimp [Kkick]; linarith
  have hKH10 : 0 < KH10 := by dsimp [KH10]; linarith
  have hnNat : 1 < n := by
    by_contra hn'
    have hnle : n ≤ 1 := Nat.le_of_not_gt hn'
    interval_cases n <;> norm_num at hn
  have hu : 0 < u := by
    dsimp [u]
    exact div_pos (logarithmicTailTolerance_pos hnNat Kkick) (by norm_num)
  have huForm : u = L ^ (-Kkick) / 40 := by
    dsimp [u, logarithmicTailTolerance]
  have htailRadius : 6 * L ^ KH10 / u = 240 * L ^ P := by
    rw [huForm, Real.rpow_neg hLnonneg]
    calc
      6 * L ^ KH10 / ((L ^ Kkick)⁻¹ / 40) =
          240 * (L ^ KH10 * L ^ Kkick) := by
        field_simp [ne_of_gt (Real.rpow_pos_of_pos hLpos Kkick)] <;> ring
      _ = 240 * L ^ P := by
        rw [← Real.rpow_add hLpos]
  have hceil : ((N + 1 : ℕ) : ℝ) < 240 * L ^ P + 2 := by
    dsimp only [N]
    have harg : 0 ≤ 6 * L ^ KH10 / u := by positivity
    have hceil' := Nat.ceil_lt_add_one harg
    have hcast : ((Nat.ceil (6 * L ^ KH10 / u) : ℕ) : ℝ) <
        6 * L ^ KH10 / u + 1 := hceil'
    rw [Nat.cast_add, Nat.cast_one]
    calc
      ((Nat.ceil (6 * L ^ KH10 / u) : ℕ) : ℝ) + 1 <
          (6 * L ^ KH10 / u + 1) + 1 := by linarith
      _ = 240 * L ^ P + 2 := by rw [htailRadius]; ring
  have hu5 : u ^ 5 = (1 / 40 : ℝ) ^ 5 * L ^ (-5 * Kkick) := by
    rw [huForm, div_pow]
    have hpow : (L ^ (-Kkick)) ^ 5 = L ^ (-5 * Kkick) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hLnonneg]
      congr 1
      ring
    rw [hpow]
    ring
  have hexp : P - 5 * Kkick = -(D + 3 / 4) := by
    dsimp [P, KH10, Kkick]
    ring
  have hexp_le : -5 * Kkick ≤ -(D + 3 / 4) := by
    dsimp [Kkick]
    linarith
  have hsecondPow : L ^ (-5 * Kkick) ≤ L ^ (-(D + 3 / 4)) :=
    Real.rpow_le_rpow_of_exponent_le (by linarith : 1 ≤ L) hexp_le
  have hsmallSlack : C * L ^ (-(3 / 4 : ℝ)) < 1 := by
    simpa only [L] using hslack
  have hmain : C * L ^ (-(D + 3 / 4)) < L ^ (-D) := by
    rw [show -(D + 3 / 4) = -D + -(3 / 4 : ℝ) by ring,
      Real.rpow_add hLpos]
    calc
      C * (L ^ (-D) * L ^ (-(3 / 4 : ℝ))) =
          L ^ (-D) * (C * L ^ (-(3 / 4 : ℝ))) := by ring
      _ <
          L ^ (-D) * 1 := by
        exact mul_lt_mul_of_pos_left hsmallSlack (Real.rpow_pos_of_pos hLpos _)
      _ = L ^ (-D) := by ring
  have hreal : ((N + 1 : ℕ) : ℝ) * (K * u ^ 5) < L ^ (-D) := by
    rw [hu5]
    calc
      ((N + 1 : ℕ) : ℝ) * (K * ((1 / 40 : ℝ) ^ 5 * L ^ (-5 * Kkick))) ≤
          (240 * L ^ P + 2) * (K * ((1 / 40 : ℝ) ^ 5 * L ^ (-5 * Kkick))) := by
        gcongr
      _ ≤ C * L ^ (-(D + 3 / 4)) := by
        dsimp only [C]
        have hfirst : L ^ P * L ^ (-5 * Kkick) = L ^ (-(D + 3 / 4)) := by
          rw [← Real.rpow_add hLpos]
          congr 1
          linarith [hexp]
        have hsum : 240 * (L ^ P * L ^ (-5 * Kkick)) +
            2 * L ^ (-5 * Kkick) ≤ 242 * L ^ (-(D + 3 / 4)) := by
          rw [hfirst]
          nlinarith [hsecondPow]
        calc
          (240 * L ^ P + 2) * (K * ((1 / 40 : ℝ) ^ 5 * L ^ (-5 * Kkick))) =
              (K / 40 ^ 5) *
                (240 * (L ^ P * L ^ (-5 * Kkick)) +
                  2 * L ^ (-5 * Kkick)) := by ring
          _ ≤ (K / 40 ^ 5) *
                (242 * L ^ (-(D + 3 / 4))) :=
            mul_le_mul_of_nonneg_left hsum (by positivity)
          _ = C * L ^ (-(D + 3 / 4)) := by
            dsimp [C]
            ring
      _ < L ^ (-D) := hmain
  simpa only [Kkick, KH10, u, N, logarithmicTailTolerance, L] using hreal.le

/-- The fixed-margin fifth-power anti-concentration term, unioned over the
H10 affine grid, fits the paper's inverse-logarithmic failure budget. -/
theorem eventually_exactKickPointScoreH10SmallBallGridCharge_le
    {D d : ℝ} (hD : 0 ≤ D) (hd : 0 < d) :
    ∀ᶠ n : ℕ in atTop,
      let Kkick := D / 3 + 3 / 8
      let KH10 := D / 3 + 3 / 4
      let u := logarithmicTailTolerance n Kkick / 40
      let N : ℕ := Nat.ceil (6 * (Real.log (n : ℝ)) ^ KH10 / u)
      let sigma := Real.sqrt ((d / (2 * 3 ^ 5)) / 20 ^ 4)
      (∑ _j : Fin (N + 1),
        (ENNReal.ofReal ((√(2 * Real.pi) * sigma)⁻¹) *
          ENNReal.ofReal (2 * (100 * u))) ^ 5) ≤
        ENNReal.ofReal (logarithmicTailTolerance n D) := by
  let Kkick : ℝ := D / 3 + 3 / 8
  let KH10 : ℝ := D / 3 + 3 / 4
  let sigma : ℝ := Real.sqrt ((d / (2 * 3 ^ 5)) / 20 ^ 4)
  let alpha : ℝ := (√(2 * Real.pi) * sigma)⁻¹
  have hsigma : 0 < sigma := by dsimp [sigma]; positivity
  have halpha : 0 < alpha := by dsimp [alpha]; positivity
  have hscalar := eventually_exactKickPointScoreH10Grid_fifthPowerRadius_lt
    hD ((200 * alpha) ^ 5) (by positivity)
  filter_upwards [hscalar, eventually_gt_atTop (1 : ℕ)] with n hscalar hn
  let u := logarithmicTailTolerance n Kkick / 40
  let N : ℕ := Nat.ceil (6 * (Real.log (n : ℝ)) ^ KH10 / u)
  have hKkick : 0 < Kkick := by dsimp [Kkick]; linarith
  have hu : 0 < u := by
    dsimp [u]
    exact div_pos (logarithmicTailTolerance_pos hn Kkick) (by norm_num)
  have hscalar' : ((N + 1 : ℕ) : ℝ) * ((200 * alpha) ^ 5 * u ^ 5) ≤
      logarithmicTailTolerance n D := by
    simpa only [Kkick, KH10, u, N] using hscalar
  have hcharge :
      (ENNReal.ofReal alpha * ENNReal.ofReal (2 * (100 * u))) ^ 5 =
        ENNReal.ofReal ((200 * alpha) ^ 5 * u ^ 5) := by
    have hpositive : 0 ≤ alpha * (200 * u) :=
      mul_nonneg halpha.le (by positivity)
    convert (ENNReal.ofReal_pow hpositive 5).symm using 1
    · rw [← ENNReal.ofReal_mul (by positivity : 0 ≤ alpha)]
      congr 1
      ring
    · congr 1
      ring
  have hsum :
      (∑ _j : Fin (N + 1),
        (ENNReal.ofReal alpha * ENNReal.ofReal (2 * (100 * u))) ^ 5) =
        ENNReal.ofReal (((N + 1 : ℕ) : ℝ) * ((200 * alpha) ^ 5 * u ^ 5)) := by
    rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, hcharge,
      ← ENNReal.ofReal_natCast (N + 1), ← ENNReal.ofReal_mul
        (by positivity : 0 ≤ ((N + 1 : ℕ) : ℝ))]
  calc
    (∑ _j : Fin (N + 1),
      (ENNReal.ofReal ((√(2 * Real.pi) * sigma)⁻¹) *
        ENNReal.ofReal (2 * (100 * u))) ^ 5) =
      ENNReal.ofReal (((N + 1 : ℕ) : ℝ) * ((200 * alpha) ^ 5 * u ^ 5)) := by
        dsimp only [Kkick, KH10, u, N, sigma]
        rw [show (√(2 * Real.pi) * sigma)⁻¹ = alpha by rfl]
        exact hsum
    _ ≤ ENNReal.ofReal (logarithmicTailTolerance n D) :=
      ENNReal.ofReal_le_ofReal hscalar'

/-- The H10 source grid has logarithmic cardinality, despite the reciprocal
score radius in its definition. -/
theorem eventually_exactKickPointScoreH10GridCardinality_le_width_tenth
    {D : ℝ} (hD : 0 ≤ D) :
    ∀ᶠ n : ℕ in atTop,
      let Kkick := D / 3 + 3 / 8
      let KH10 := D / 3 + 3 / 4
      let u := logarithmicTailTolerance n Kkick / 40
      let N : ℕ := Nat.ceil (6 * (Real.log (n : ℝ)) ^ KH10 / u)
      ((N + 1 : ℕ) : ℝ) ≤ (n : ℝ) ^ ((1 : ℝ) / 10) := by
  let Kkick : ℝ := D / 3 + 3 / 8
  let KH10 : ℝ := D / 3 + 3 / 4
  let P : ℝ := KH10 + Kkick
  have hP : 0 ≤ P := by dsimp [P, KH10, Kkick]; linarith
  have hlogAtTop : Tendsto (fun n : ℕ ↦ Real.log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hsmallBase : (fun n : ℕ ↦ (Real.log (n : ℝ)) ^ P) =o[atTop]
      (fun n : ℕ ↦ (n : ℝ) ^ ((1 : ℝ) / 10)) :=
    (isLittleO_log_rpow_rpow_atTop P (by norm_num : (0 : ℝ) < 1 / 10)).comp_tendsto
      tendsto_natCast_atTop_atTop
  have hsmall := hsmallBase.const_mul_left (480 : ℝ)
  have hpowAtTop : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ ((1 : ℝ) / 10)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 10)).comp
      tendsto_natCast_atTop_atTop
  have hpowLarge := hpowAtTop.eventually (eventually_ge_atTop (4 : ℝ))
  have hlogLarge := hlogAtTop.eventually (eventually_gt_atTop (1 : ℝ))
  filter_upwards [hsmall.eventuallyLE, hpowLarge, hlogLarge] with n hsmall hpow hlog
  let L : ℝ := Real.log (n : ℝ)
  let u := logarithmicTailTolerance n Kkick / 40
  let N : ℕ := Nat.ceil (6 * L ^ KH10 / u)
  have hL : 1 < L := by dsimp [L]; exact hlog
  have hLpos : 0 < L := by linarith
  have hLnonneg : 0 ≤ L := hLpos.le
  have hKkick : 0 < Kkick := by dsimp [Kkick]; linarith
  have hKH10 : 0 < KH10 := by dsimp [KH10]; linarith
  have hnNat : 1 < n := by
    by_contra hn'
    have hnle : n ≤ 1 := Nat.le_of_not_gt hn'
    interval_cases n <;> norm_num at hlog
  have hu : 0 < u := by
    dsimp [u]
    exact div_pos (logarithmicTailTolerance_pos hnNat Kkick) (by norm_num)
  have huForm : u = L ^ (-Kkick) / 40 := by
    dsimp [u, logarithmicTailTolerance]
  have htailRadius : 6 * L ^ KH10 / u = 240 * L ^ P := by
    rw [huForm, Real.rpow_neg hLnonneg]
    calc
      6 * L ^ KH10 / ((L ^ Kkick)⁻¹ / 40) =
          240 * (L ^ KH10 * L ^ Kkick) := by
        field_simp [ne_of_gt (Real.rpow_pos_of_pos hLpos Kkick)] <;> ring
      _ = 240 * L ^ P := by rw [← Real.rpow_add hLpos]
  have hceil : ((N + 1 : ℕ) : ℝ) < 240 * L ^ P + 2 := by
    dsimp only [N]
    have harg : 0 ≤ 6 * L ^ KH10 / u := by positivity
    have hceil' := Nat.ceil_lt_add_one harg
    have hcast : ((Nat.ceil (6 * L ^ KH10 / u) : ℕ) : ℝ) <
        6 * L ^ KH10 / u + 1 := hceil'
    rw [Nat.cast_add, Nat.cast_one]
    calc
      ((Nat.ceil (6 * L ^ KH10 / u) : ℕ) : ℝ) + 1 <
          (6 * L ^ KH10 / u + 1) + 1 := by linarith
      _ = 240 * L ^ P + 2 := by rw [htailRadius]; ring
  have hpoly : 480 * L ^ P ≤ (n : ℝ) ^ ((1 : ℝ) / 10) := by
    have hsmallAbs : |480 * L ^ P| ≤ |(n : ℝ) ^ ((1 : ℝ) / 10)| := by
      simpa only [Real.norm_eq_abs] using hsmall
    calc
      480 * L ^ P ≤ |480 * L ^ P| := le_abs_self _
      _ ≤ |(n : ℝ) ^ ((1 : ℝ) / 10)| := hsmallAbs
      _ = (n : ℝ) ^ ((1 : ℝ) / 10) :=
        abs_of_pos (Real.rpow_pos_of_pos (by positivity : 0 < (n : ℝ)) _)
  have hgrid : 240 * L ^ P + 2 ≤ (n : ℝ) ^ ((1 : ℝ) / 10) := by
    nlinarith
  have hbound : ((N + 1 : ℕ) : ℝ) ≤ (n : ℝ) ^ ((1 : ℝ) / 10) :=
    hceil.le.trans hgrid
  simpa only [Kkick, KH10, u, N, L] using hbound

/-- Every fixed polynomial width loss is eventually dominated by the
manuscript's inverse-logarithmic tolerance. -/
private theorem eventually_const_div_width_rpow_lt_logarithmicTailTolerance
    (K alpha D : ℝ) (halpha : 0 < alpha) :
    ∀ᶠ n : ℕ in atTop, K / (n : ℝ) ^ alpha < logarithmicTailTolerance n D := by
  have hsmallBase : (fun n : ℕ ↦ (Real.log (n : ℝ)) ^ D) =o[atTop]
      (fun n : ℕ ↦ (n : ℝ) ^ alpha) :=
    (isLittleO_log_rpow_rpow_atTop D halpha).comp_tendsto tendsto_natCast_atTop_atTop
  have hsmall := hsmallBase.const_mul_left (K + 1)
  filter_upwards [hsmall.eventuallyLE, eventually_gt_atTop 1] with n hsmall hn
  have hnReal : 0 < (n : ℝ) := by exact_mod_cast (Nat.zero_lt_of_lt hn)
  have hlog : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast hn)
  have hlogPow : 0 < (Real.log (n : ℝ)) ^ D := Real.rpow_pos_of_pos hlog D
  have hnPow : 0 < (n : ℝ) ^ alpha := Real.rpow_pos_of_pos hnReal alpha
  have hbound : (K + 1) * (Real.log (n : ℝ)) ^ D ≤ (n : ℝ) ^ alpha := by
    calc
      (K + 1) * (Real.log (n : ℝ)) ^ D ≤
          |(K + 1) * (Real.log (n : ℝ)) ^ D| := le_abs_self _
      _ ≤ |(n : ℝ) ^ alpha| := by simpa only [Real.norm_eq_abs] using hsmall
      _ = (n : ℝ) ^ alpha := abs_of_pos hnPow
  have hstrict : K * (Real.log (n : ℝ)) ^ D < (n : ℝ) ^ alpha := by
    nlinarith
  unfold logarithmicTailTolerance
  rw [Real.rpow_neg hlog.le, ← one_div]
  exact (div_lt_div_iff₀ hnPow hlogPow).mpr (by simpa only [one_mul] using hstrict)

/-- The two polynomial node charges and the fifth-power node charge in the
scheduled common-section band all fit one inverse-logarithmic ledger. -/
theorem eventually_exactKickPointScoreH10SharedBandGridLocalCharges_le
    {R D d : ℝ} (hD : 0 ≤ D) (hd : 0 < d) (target : RealTrigPolynomial) :
    ∀ᶠ n : ℕ in atTop,
      let r := logarithmicHiddenRank R n
      let Kkick := D / 3 + 3 / 8
      let KH10 := D / 3 + 3 / 4
      let u := logarithmicTailTolerance n Kkick / 40
      let N : ℕ := Nat.ceil (6 * (Real.log (n : ℝ)) ^ KH10 / u)
      let q := logarithmicTailTolerance n (D + 5)
      let B := fullEntryGaussianTrainableThreshold n r q
      let Benv := fullEntryGaussianTrainableThreshold n r
        (logarithmicTailTolerance n (D + 2))
      let envelopeRadius := (n : ℝ) ^ ((1 : ℝ) / 10)
      let biasCap := B + Benv
      let covarianceRadius := u ^ 2 /
        (100 * ((biasCap + target.coefficientSum) * 2 + envelopeRadius) ^ 2)
      let sigma := Real.sqrt ((d / (2 * 3 ^ 5)) / 20 ^ 4)
      (∑ _j : Fin (N + 1),
        (ENNReal.ofReal (((2 / 9 : ℝ) * (n : ℝ)⁻¹) / covarianceRadius ^ 2) +
          ENNReal.ofReal (((1 / 3 : ℝ) * 2 ^ 2) / envelopeRadius ^ 2) +
          (ENNReal.ofReal ((√(2 * Real.pi) * sigma)⁻¹) *
            ENNReal.ofReal (2 * (100 * u))) ^ 5)) ≤
        ENNReal.ofReal (3 * logarithmicTailTolerance n D) := by
  have hgridEvent := eventually_exactKickPointScoreH10GridCardinality_le_width_tenth hD
  have htrainEvent := eventually_fullEntryGaussianTrainableThreshold_logarithmicRank_le_two
    (R := R) (D := D + 5) (by linarith)
  have henvEvent := eventually_fullEntryGaussianTrainableThreshold_logarithmicRank_le_two
    (R := R) (D := D + 2) (by linarith)
  have hwidthEvent :=
    eventually_const_mul_log_rpow_lt_width_quarter ((40 : ℝ) ^ 4)
      (4 * (D / 3 + 3 / 8))
  have hpowAtTop : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ ((1 : ℝ) / 10)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 10)).comp
      tendsto_natCast_atTop_atTop
  have hcapEvent := hpowAtTop.eventually
    (eventually_ge_atTop (2 * (4 + target.coefficientSum)))
  have hcovEvent := eventually_const_div_width_rpow_lt_logarithmicTailTolerance
    (320000 / 9) (1 / 4) D (by norm_num)
  have henvRate := eventually_const_div_width_rpow_lt_logarithmicTailTolerance
    (4 / 3) (1 / 10) D (by norm_num)
  have hsmallballEvent := eventually_exactKickPointScoreH10SmallBallGridCharge_le hD hd
  filter_upwards [hgridEvent, htrainEvent, henvEvent, hwidthEvent, hcapEvent,
    hcovEvent, henvRate, hsmallballEvent, eventually_gt_atTop (1 : ℕ)] with
      n hgridEvent htrainEvent henvEvent hwidthEvent hcapEvent hcovEvent henvRate
        hsmallballEvent hn
  let r := logarithmicHiddenRank R n
  let Kkick : ℝ := D / 3 + 3 / 8
  let KH10 : ℝ := D / 3 + 3 / 4
  let u := logarithmicTailTolerance n Kkick / 40
  let N : ℕ := Nat.ceil (6 * (Real.log (n : ℝ)) ^ KH10 / u)
  let q := logarithmicTailTolerance n (D + 5)
  let B := fullEntryGaussianTrainableThreshold n r q
  let Benv := fullEntryGaussianTrainableThreshold n r
    (logarithmicTailTolerance n (D + 2))
  let envelopeRadius := (n : ℝ) ^ ((1 : ℝ) / 10)
  let biasCap := B + Benv
  let A := (biasCap + target.coefficientSum) * 2 + envelopeRadius
  let covarianceRadius := u ^ 2 / (100 * A ^ 2)
  let sigma := Real.sqrt ((d / (2 * 3 ^ 5)) / 20 ^ 4)
  have hnReal : 0 < (n : ℝ) := by exact_mod_cast (Nat.zero_lt_of_lt hn)
  have hlog : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast hn)
  have hq : 0 < logarithmicTailTolerance n D := logarithmicTailTolerance_pos hn D
  have hgrid : ((N + 1 : ℕ) : ℝ) ≤ envelopeRadius := by
    simpa only [Kkick, KH10, u, N, envelopeRadius] using hgridEvent
  have hB : B ≤ 2 := by simpa only [r, q, B] using htrainEvent
  have hBenv : Benv ≤ 2 := by simpa only [r, Benv] using henvEvent
  have hcap : 2 * (4 + target.coefficientSum) ≤ envelopeRadius := by
    simpa only [envelopeRadius] using hcapEvent
  have hu : 0 < u := by
    dsimp [u]
    exact div_pos (logarithmicTailTolerance_pos hn Kkick) (by norm_num)
  have hUinv : (u ^ 4)⁻¹ ≤ (n : ℝ) ^ ((1 : ℝ) / 4) := by
    have hwidth : 40 ^ 4 * (Real.log (n : ℝ)) ^ (4 * Kkick) <
        (n : ℝ) ^ ((1 : ℝ) / 4) := by simpa only [Kkick] using hwidthEvent
    have huForm : u = (Real.log (n : ℝ)) ^ (-Kkick) / 40 := by
      dsimp [u, logarithmicTailTolerance]
    have hlogNonneg : 0 ≤ Real.log (n : ℝ) := hlog.le
    have hpow : ((Real.log (n : ℝ)) ^ (-Kkick)) ^ 4 =
        (Real.log (n : ℝ)) ^ (-4 * Kkick) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hlogNonneg]
      congr 1
      ring
    have huInvEq : (u ^ 4)⁻¹ =
        40 ^ 4 * (Real.log (n : ℝ)) ^ (4 * Kkick) := by
      rw [huForm, div_pow, hpow, inv_div,
        show -4 * Kkick = -(4 * Kkick) by ring,
        Real.rpow_neg hlogNonneg, div_eq_mul_inv, inv_inv]
    calc
      (u ^ 4)⁻¹ = 40 ^ 4 * (Real.log (n : ℝ)) ^ (4 * Kkick) := huInvEq
      _ ≤ (n : ℝ) ^ ((1 : ℝ) / 4) := hwidth.le
  have hA : A ≤ 2 * envelopeRadius := by
    dsimp only [A, biasCap]
    nlinarith [hB, hBenv, target.coefficientSum_nonneg, hcap]
  have hApos : 0 < A := by
    have hBnonneg : 0 ≤ B := by
      dsimp [B, fullEntryGaussianTrainableThreshold]
      positivity
    have hBenvnonneg : 0 ≤ Benv := by
      dsimp [Benv, fullEntryGaussianTrainableThreshold]
      positivity
    have hEnvelopePos : 0 < envelopeRadius := by
      dsimp [envelopeRadius]
      exact Real.rpow_pos_of_pos hnReal _
    dsimp only [A, biasCap]
    nlinarith [target.coefficientSum_nonneg]
  have hcovEq :
      (((2 / 9 : ℝ) * (n : ℝ)⁻¹) / covarianceRadius ^ 2) =
        (20000 / 9) * (n : ℝ)⁻¹ * A ^ 4 * (u ^ 4)⁻¹ := by
    dsimp only [covarianceRadius]
    field_simp [ne_of_gt hnReal, ne_of_gt hu, ne_of_gt hApos] <;> ring
  have hE4 : envelopeRadius ^ 4 = (n : ℝ) ^ ((2 : ℝ) / 5) := by
    dsimp only [envelopeRadius]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hnReal.le]
    congr 1
    norm_num
  have hwidthProduct : envelopeRadius * (n : ℝ)⁻¹ *
      (n : ℝ) ^ ((2 : ℝ) / 5) * (n : ℝ) ^ ((1 : ℝ) / 4) =
        (n : ℝ) ^ (-(1 : ℝ) / 4) := by
    rw [← Real.rpow_neg_one (n : ℝ)]
    calc
      (n : ℝ) ^ ((1 : ℝ) / 10) * (n : ℝ) ^ (-1 : ℝ) *
          (n : ℝ) ^ ((2 : ℝ) / 5) * (n : ℝ) ^ ((1 : ℝ) / 4) =
        ((n : ℝ) ^ ((1 : ℝ) / 10) * (n : ℝ) ^ (-1 : ℝ)) *
          ((n : ℝ) ^ ((2 : ℝ) / 5) * (n : ℝ) ^ ((1 : ℝ) / 4)) := by ring
      _ = (n : ℝ) ^ ((1 : ℝ) / 10 - 1) *
          (n : ℝ) ^ ((2 : ℝ) / 5 + (1 : ℝ) / 4) := by
        rw [← Real.rpow_add hnReal, ← Real.rpow_add hnReal]
        congr 1
      _ = (n : ℝ) ^ (-(1 : ℝ) / 4) := by
        rw [← Real.rpow_add hnReal]
        congr 1
        norm_num
  have hcovSum : ((N + 1 : ℕ) : ℝ) *
      (((2 / 9 : ℝ) * (n : ℝ)⁻¹) / covarianceRadius ^ 2) <
        logarithmicTailTolerance n D := by
    have hbound : ((N + 1 : ℕ) : ℝ) *
        (((2 / 9 : ℝ) * (n : ℝ)⁻¹) / covarianceRadius ^ 2) ≤
          (320000 / 9) / (n : ℝ) ^ ((1 : ℝ) / 4) := by
      rw [hcovEq]
      calc
        ((N + 1 : ℕ) : ℝ) *
            ((20000 / 9) * (n : ℝ)⁻¹ * A ^ 4 * (u ^ 4)⁻¹) ≤
          envelopeRadius * ((20000 / 9) * (n : ℝ)⁻¹ *
            (2 * envelopeRadius) ^ 4 * (n : ℝ) ^ ((1 : ℝ) / 4)) := by
              gcongr
        _ = (320000 / 9) / (n : ℝ) ^ ((1 : ℝ) / 4) := by
          rw [show (2 * envelopeRadius) ^ 4 = 16 * envelopeRadius ^ 4 by ring,
            hE4]
          have hfactor : envelopeRadius *
              ((20000 / 9) * (n : ℝ)⁻¹ *
                (16 * (n : ℝ) ^ ((2 : ℝ) / 5)) * (n : ℝ) ^ ((1 : ℝ) / 4)) =
              (320000 / 9) *
                (envelopeRadius * (n : ℝ)⁻¹ *
                  (n : ℝ) ^ ((2 : ℝ) / 5) * (n : ℝ) ^ ((1 : ℝ) / 4)) := by
            ring
          rw [hfactor, hwidthProduct,
            show -(1 : ℝ) / 4 = -((1 : ℝ) / 4) by ring,
            Real.rpow_neg hnReal.le, div_eq_mul_inv]
          rfl
    exact hbound.trans_lt hcovEvent
  have henvSum : ((N + 1 : ℕ) : ℝ) *
      (((1 / 3 : ℝ) * 2 ^ 2) / envelopeRadius ^ 2) <
        logarithmicTailTolerance n D := by
    have hbound : ((N + 1 : ℕ) : ℝ) *
        (((1 / 3 : ℝ) * 2 ^ 2) / envelopeRadius ^ 2) ≤
          (4 / 3) / (n : ℝ) ^ ((1 : ℝ) / 10) := by
      rw [show ((1 / 3 : ℝ) * 2 ^ 2) = 4 / 3 by norm_num]
      dsimp only [envelopeRadius]
      have hpow : ((n : ℝ) ^ ((1 : ℝ) / 10)) ^ 2 =
          (n : ℝ) ^ ((1 : ℝ) / 5) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hnReal.le]
        congr 1
        norm_num
      rw [hpow]
      have hgrid' : ((N + 1 : ℕ) : ℝ) ≤ (n : ℝ) ^ ((1 : ℝ) / 10) := by
        simpa only [envelopeRadius] using hgrid
      have hpowPos : 0 < (n : ℝ) ^ ((1 : ℝ) / 10) :=
        Real.rpow_pos_of_pos hnReal _
      have hratio : (n : ℝ) ^ ((1 : ℝ) / 10) *
          ((4 / 3 : ℝ) / (n : ℝ) ^ ((1 : ℝ) / 5)) =
          (4 / 3 : ℝ) / (n : ℝ) ^ ((1 : ℝ) / 10) := by
        rw [← hpow]
        field_simp [ne_of_gt hpowPos] <;> ring
      calc
        ((N + 1 : ℕ) : ℝ) *
            ((4 / 3 : ℝ) / (n : ℝ) ^ ((1 : ℝ) / 5)) ≤
          (n : ℝ) ^ ((1 : ℝ) / 10) *
            ((4 / 3 : ℝ) / (n : ℝ) ^ ((1 : ℝ) / 5)) :=
          mul_le_mul_of_nonneg_right hgrid'
            (div_nonneg (by norm_num : (0 : ℝ) ≤ 4 / 3)
              (Real.rpow_nonneg hnReal.le _))
        _ = (4 / 3 : ℝ) / (n : ℝ) ^ ((1 : ℝ) / 10) := hratio
    exact hbound.trans_lt henvRate
  have hcovENN :
      (∑ _j : Fin (N + 1),
        ENNReal.ofReal (((2 / 9 : ℝ) * (n : ℝ)⁻¹) / covarianceRadius ^ 2)) ≤
        ENNReal.ofReal (logarithmicTailTolerance n D) := by
    have hsum :
        (∑ _j : Fin (N + 1),
          ENNReal.ofReal (((2 / 9 : ℝ) * (n : ℝ)⁻¹) / covarianceRadius ^ 2)) =
          ENNReal.ofReal (((N + 1 : ℕ) : ℝ) *
            (((2 / 9 : ℝ) * (n : ℝ)⁻¹) / covarianceRadius ^ 2)) := by
      rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul,
        ← ENNReal.ofReal_natCast (N + 1), ← ENNReal.ofReal_mul
          (by positivity : 0 ≤ ((N + 1 : ℕ) : ℝ))]
    rw [hsum]
    exact ENNReal.ofReal_le_ofReal hcovSum.le
  have henvENN :
      (∑ _j : Fin (N + 1),
        ENNReal.ofReal (((1 / 3 : ℝ) * 2 ^ 2) / envelopeRadius ^ 2)) ≤
        ENNReal.ofReal (logarithmicTailTolerance n D) := by
    have hsum :
        (∑ _j : Fin (N + 1),
          ENNReal.ofReal (((1 / 3 : ℝ) * 2 ^ 2) / envelopeRadius ^ 2)) =
          ENNReal.ofReal (((N + 1 : ℕ) : ℝ) *
            (((1 / 3 : ℝ) * 2 ^ 2) / envelopeRadius ^ 2)) := by
      rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul,
        ← ENNReal.ofReal_natCast (N + 1), ← ENNReal.ofReal_mul
          (by positivity : 0 ≤ ((N + 1 : ℕ) : ℝ))]
    rw [hsum]
    exact ENNReal.ofReal_le_ofReal henvSum.le
  have hsmallball :
      (∑ _j : Fin (N + 1),
        (ENNReal.ofReal ((√(2 * Real.pi) * sigma)⁻¹) *
          ENNReal.ofReal (2 * (100 * u))) ^ 5) ≤
        ENNReal.ofReal (logarithmicTailTolerance n D) := by
    simpa only [Kkick, KH10, u, N, sigma] using hsmallballEvent
  have hsplit :
      (∑ _j : Fin (N + 1),
        (ENNReal.ofReal (((2 / 9 : ℝ) * (n : ℝ)⁻¹) / covarianceRadius ^ 2) +
          ENNReal.ofReal (((1 / 3 : ℝ) * 2 ^ 2) / envelopeRadius ^ 2) +
          (ENNReal.ofReal ((√(2 * Real.pi) * sigma)⁻¹) *
            ENNReal.ofReal (2 * (100 * u))) ^ 5)) =
      (∑ _j : Fin (N + 1),
        ENNReal.ofReal (((2 / 9 : ℝ) * (n : ℝ)⁻¹) / covarianceRadius ^ 2)) +
      (∑ _j : Fin (N + 1),
        ENNReal.ofReal (((1 / 3 : ℝ) * 2 ^ 2) / envelopeRadius ^ 2)) +
      (∑ _j : Fin (N + 1),
        (ENNReal.ofReal ((√(2 * Real.pi) * sigma)⁻¹) *
          ENNReal.ofReal (2 * (100 * u))) ^ 5) := by
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
  have hthree :
      ENNReal.ofReal (logarithmicTailTolerance n D) +
        ENNReal.ofReal (logarithmicTailTolerance n D) +
        ENNReal.ofReal (logarithmicTailTolerance n D) =
          ENNReal.ofReal (3 * logarithmicTailTolerance n D) := by
    rw [← ENNReal.ofReal_add hq.le hq.le,
      ← ENNReal.ofReal_add (by positivity) hq.le]
    congr 1
    ring
  calc
    _ = _ := hsplit
    _ ≤ ENNReal.ofReal (logarithmicTailTolerance n D) +
        ENNReal.ofReal (logarithmicTailTolerance n D) +
        ENNReal.ofReal (logarithmicTailTolerance n D) := by
      exact add_le_add (add_le_add hcovENN henvENN) hsmallball
    _ = _ := hthree

/-- The explicit shared-band failure ledger at the H10 mesh.  Its terms are
the scheduled point-kernel determinant charge, the three finite-grid
conditional-energy charges, the standardized-amplitude cap, and the two
shared residual/environment logarithmic charges. -/
noncomputable def initializationActualPointScoreH10SharedBandFailureCharge
    {R D : ℝ} (target : RealTrigPolynomial) (d delta rho : ℝ)
    (sourceN : ℕ) (n : ℕ) : ℝ≥0∞ := by
  let r := logarithmicHiddenRank R n
  let Kkick := D / 3 + 3 / 8
  let KH10 := D / 3 + 3 / 4
  let uScore := logarithmicTailTolerance n Kkick / 40
  let N : ℕ := Nat.ceil (6 * (Real.log (n : ℝ)) ^ KH10 / uScore)
  let q := logarithmicTailTolerance n (D + 5)
  let B := fullEntryGaussianTrainableThreshold n r q
  let W := fullEntryGaussianOuterThreshold n r q
  let L := factorialCauchyAllOrderCalibrationAmplitude r (q / 8)
  let a := min 1 (d / 10000000000)
  let referenceN :=
    initializationOuterFeatureMatrixFiberGaussianChordReferenceMeshResolutionChoice
      n r (n : ℝ) a
  let m := N + 1
  let eta := 9 * rho * (n : ℝ)
  let deviation :=
    initializationOuterFeatureMatrixFiberGaussianChordRelativeBandProfileMeshDeviation
      n delta eta
  let marginSigma := Real.sqrt ((d / (2 * 3 ^ 5)) / 20 ^ 4)
  let Benv := fullEntryGaussianTrainableThreshold n r
    (logarithmicTailTolerance n (D + 2))
  let biasCap := B + Benv
  let envelopeRadius := (n : ℝ) ^ ((1 : ℝ) / 10)
  let covarianceRadius := uScore ^ 2 /
    (100 * ((biasCap + target.coefficientSum) * 2 + envelopeRadius) ^ 2)
  let amplitudeCap := standardizedAmplitudeEnergyShellLogThreshold n
  let residualCap := Benv + target.coefficientSum +
    frozenResidualNormLogarithmicRadius n D
  let bandScale := 100 * uScore
  exact initializationPointKernelScaledActualMarginRelativeBandFailureCharge n r sourceN
      referenceN m B B W B delta eta (n : ℝ) (a / 16) (a / 2) (a / 2) q +
    (∑ _j : Fin (N + 1),
      (ENNReal.ofReal (((2 / 9 : ℝ) * (n : ℝ)⁻¹) / covarianceRadius ^ 2) +
        ENNReal.ofReal (((1 / 3 : ℝ) * 2 ^ 2) / envelopeRadius ^ 2) +
        (ENNReal.ofReal ((√(2 * Real.pi) * marginSigma)⁻¹) *
          ENNReal.ofReal (2 * bandScale)) ^ 5)) +
    (ENNReal.ofReal (∑ _k : Fin n,
      2 * Real.exp (-amplitudeCap ^ 2 / (2 * (1 / 3 : ℝ)))) +
      (ENNReal.ofReal (logarithmicTailTolerance n D) +
        ENNReal.ofReal (logarithmicTailTolerance n D)))

/-- Every summand in the explicit shared-band ledger is finite.  This lets a
consumer safely convert the scheduled charge to a real measure. -/
theorem initializationActualPointScoreH10SharedBandFailureCharge_ne_top
    {R D : ℝ} (target : RealTrigPolynomial) (d delta rho : ℝ)
    (sourceN n : ℕ) :
    initializationActualPointScoreH10SharedBandFailureCharge
      (R := R) (D := D) target d delta rho sourceN n ≠ ⊤ := by
  simp [initializationActualPointScoreH10SharedBandFailureCharge,
    initializationPointKernelScaledActualMarginRelativeBandFailureCharge]
  repeat' constructor
  all_goals finiteness

/-- At the paper H10 score radius, the exact point-kernel common section band
has an explicit scheduled probability bound.  The point-chart margin uses
the existing determinant schedule at quantile `D+5`; the upper-energy tail
uses the existing logarithmic good-environment event.  No new margin or
tail hypothesis is introduced. -/
theorem exists_eventually_initializationActualPointScoreH10SharedBandFailureBudget
    {R D : ℝ} (hR : 2 ≤ R) (hD : 0 ≤ D) (target : RealTrigPolynomial)
    (htarget : populationNormSq target.eval = 1) :
    ∃ d delta rho : ℝ, ∃ sourceN : ℕ,
      0 < d ∧ 0 < sourceN ∧ 0 < delta ∧ delta < 1 ∧ 0 < rho ∧
      ∀ᶠ n : ℕ in atTop,
        let r := logarithmicHiddenRank R n
        let Kkick := D / 3 + 3 / 8
        let KH10 := D / 3 + 3 / 4
        let uScore := logarithmicTailTolerance n Kkick / 40
        let N : ℕ := Nat.ceil (6 * (Real.log (n : ℝ)) ^ KH10 / uScore)
        let M := r / 4
        (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
          ((fun z ↦
            (outerWeightMatrixEnvironmentTuple n r z,
              (initializationOuterWeightMatrixEnvironmentHiddenTaylorProjectionPairFunctional
                n r M z).fst)) ⁻¹'
            initializationActualPointScoreCommonSectionEnergyBandEvent
              (n := n) (r := r) (m := N + 1) (M := M) target
              (exactKickPointScoreUniformSourceGrid N)
              (500 * uScore ^ 2)
              (4 * (standardizedAmplitudeEnergyShellLogThreshold n) ^ 2 *
                (fullEntryGaussianTrainableThreshold n r
                    (logarithmicTailTolerance n (D + 2)) + target.coefficientSum +
                  frozenResidualNormLogarithmicRadius n D) ^ 2))ᶜ ≤
          initializationActualPointScoreH10SharedBandFailureCharge
            (R := R) (D := D) target d delta rho sourceN n := by
  have hDmargin : 0 ≤ D + 4 := by linarith
  obtain ⟨d, delta, rho, sourceN, hd, hsourceN, hdelta, hdeltaOne, hrho,
      hmarginSchedule⟩ :=
    exists_eventually_pointKernelScaledActualMarginDeterminantBudget_logarithmicRank
      hR hDmargin
  have hDenv : 0 ≤ D := hD
  obtain ⟨dEnv, NEnv, deltaEnv, rhoEnv, hdEnv, hNEnv, hmeshEnv, hdeltaEnv,
      hdeltaEnvOne, hrhoEnv, hgoodEnvironment⟩ :=
    exists_eventually_scheduledAdaptedChordGoodEnvironment_tail_logarithmicRank_quarterRank
      hR hDenv
  have hscales := eventually_exactKickPointScoreH10SharedBandScaleCalibration
    hR hD target htarget
  have hqle : ∀ᶠ n : ℕ in atTop,
      logarithmicTailTolerance n (D + 5) ≤ 1 := by
    have h := eventually_logarithmicTailTolerance_lt
      (show 0 < D + 5 by linarith) (by norm_num : (0 : ℝ) < 1)
    filter_upwards [h] with n hn
    exact hn.le
  refine ⟨d, delta, rho, sourceN, hd, hsourceN, hdelta, hdeltaOne, hrho, ?_⟩
  filter_upwards [hmarginSchedule, hgoodEnvironment, hscales, hqle,
      eventually_gt_atTop (1 : ℕ)] with n hmarginSchedule hgoodEnvironment hscales hqle hn
  let r := logarithmicHiddenRank R n
  let Kkick := D / 3 + 3 / 8
  let KH10 := D / 3 + 3 / 4
  let uScore := logarithmicTailTolerance n Kkick / 40
  let N : ℕ := Nat.ceil (6 * (Real.log (n : ℝ)) ^ KH10 / uScore)
  let M := r / 4
  let q := logarithmicTailTolerance n (D + 5)
  let B := fullEntryGaussianTrainableThreshold n r q
  let W := fullEntryGaussianOuterThreshold n r q
  let L := factorialCauchyAllOrderCalibrationAmplitude r (q / 8)
  let a := min 1 (d / 10000000000)
  let referenceN :=
    initializationOuterFeatureMatrixFiberGaussianChordReferenceMeshResolutionChoice
      n r (n : ℝ) a
  let eta := 9 * rho * (n : ℝ)
  let deviation :=
    initializationOuterFeatureMatrixFiberGaussianChordRelativeBandProfileMeshDeviation
      n delta eta
  let marginSigma := Real.sqrt ((d / (2 * 3 ^ 5)) / 20 ^ 4)
  let Benv := fullEntryGaussianTrainableThreshold n r
    (logarithmicTailTolerance n (D + 2))
  let biasCap := B + Benv
  let envelopeRadius := (n : ℝ) ^ ((1 : ℝ) / 10)
  let covarianceRadius := uScore ^ 2 /
    (100 * ((biasCap + target.coefficientSum) * 2 + envelopeRadius) ^ 2)
  let amplitudeCap := standardizedAmplitudeEnergyShellLogThreshold n
  let residualCap := Benv + target.coefficientSum +
    frozenResidualNormLogarithmicRadius n D
  let bandScale := 100 * uScore
  have hDmarginTail : D + 4 + 1 = D + 5 := by ring
  rw [hDmarginTail] at hmarginSchedule
  rcases hmarginSchedule with
    ⟨hnmargin, hdeltaRank, hdetRef, Mmargin, hMmargin, hwidthMargin,
      hreferenceN, hLmargin, hcenter, hsmall, hmarginBudget⟩
  rcases hgoodEnvironment with ⟨Menv, hMenv, hwidthEnv, hgoodTail⟩
  rcases hscales with ⟨hrank, huScore, hN, hmesh, hTaylor, hlog, hthreshold, hH10⟩
  have hnpos : 0 < n := Nat.zero_lt_of_lt hn
  have hrankPos : 0 < r := by omega
  have hr : r ≠ 0 := Nat.ne_of_gt hrankPos
  have hMmargin' : Mmargin = M := by
    simpa only [M, r] using hMmargin
  have hMenv' : Menv = M := by
    simpa only [M, r] using hMenv
  subst Mmargin
  subst Menv
  have hqpos : 0 < q := logarithmicTailTolerance_pos hn (D + 5)
  have hqone : q ≤ 1 := by simpa only [q] using hqle
  have hB : 0 ≤ B := Real.sqrt_nonneg _
  have hW : 0 ≤ W := Real.sqrt_nonneg _
  have hLscheduled : L = factorialCauchyAllOrderCalibrationAmplitude r (q / 8) := rfl
  have hdeviationScheduled : deviation =
      initializationOuterFeatureMatrixFiberGaussianChordRelativeBandProfileMeshDeviation
        n delta eta := rfl
  have hxeps : 0 ≤ a / 16 := by positivity
  have hcosEps : 0 < a / 2 := by
    dsimp [a]
    positivity
  have hsineEps : 0 ≤ a / 2 := hcosEps.le
  have heta : 0 ≤ eta := by dsimp [eta]; positivity
  have htau : 0 ≤ (n : ℝ) := by positivity
  have hgridIcc : ∀ j : Fin (N + 1),
      exactKickPointScoreUniformSourceGrid N j ∈ Set.Icc (-1 : ℝ) 1 := by
    intro j
    have hNreal : 0 < (N : ℝ) := by exact_mod_cast hN
    have hjnonneg : 0 ≤ (j.1 : ℝ) := by positivity
    have hjle : (j.1 : ℝ) ≤ (N : ℝ) := by
      exact_mod_cast (Nat.le_of_lt_succ j.2)
    change -1 ≤ 2 * (j.1 : ℝ) / (N : ℝ) - 1 ∧
      2 * (j.1 : ℝ) / (N : ℝ) - 1 ≤ 1
    constructor
    · have hratio : 0 ≤ 2 * (j.1 : ℝ) / (N : ℝ) := by positivity
      linarith
    · have hratio : 2 * (j.1 : ℝ) / (N : ℝ) ≤ 2 := by
        apply (div_le_iff₀ hNreal).2
        nlinarith
      linarith
  have hlogOne : 1 < Real.log (n : ℝ) := hlog
  have hdeltaNonneg : 0 ≤ delta := hdelta.le
  have hEnvelopePos : 0 < envelopeRadius := by
    dsimp [envelopeRadius]
    exact Real.rpow_pos_of_pos (by positivity) _
  have hCpos : 0 < (biasCap + target.coefficientSum) * 2 + envelopeRadius := by
    have hBenv : 0 ≤ Benv := Real.sqrt_nonneg _
    have hbias : 0 ≤ biasCap := by dsimp [biasCap]; positivity
    nlinarith [target.coefficientSum_nonneg]
  have hcovRadius : 0 < covarianceRadius := by
    dsimp [covarianceRadius]
    positivity
  have hcovMul : covarianceRadius *
      ((biasCap + target.coefficientSum) * 2 + envelopeRadius) ^ 2 =
        uScore ^ 2 / 100 := by
    dsimp [covarianceRadius]
    field_simp [hCpos.ne']
  have hbudget : 500 * uScore ^ 2 + covarianceRadius *
      ((biasCap + target.coefficientSum) * 2 + envelopeRadius) ^ 2 ≤
        bandScale ^ 2 / 3 := by
    have hcoeff : (500 : ℝ) + 1 / 100 ≤ (100 : ℝ) ^ 2 / 3 := by norm_num
    have hsq : 0 ≤ uScore ^ 2 := sq_nonneg _
    have hbudgetEq :
        500 * uScore ^ 2 + covarianceRadius *
            ((biasCap + target.coefficientSum) * 2 + envelopeRadius) ^ 2 =
          (500 + 1 / 100) * uScore ^ 2 := by
      calc
        _ = 500 * uScore ^ 2 + uScore ^ 2 / 100 :=
          congrArg (fun x : ℝ ↦ 500 * uScore ^ 2 + x) hcovMul
        _ = _ := by ring
    calc
      _ = (500 + 1 / 100) * uScore ^ 2 := hbudgetEq
      _ ≤ ((100 : ℝ) ^ 2 / 3) * uScore ^ 2 := mul_le_mul_of_nonneg_right hcoeff hsq
      _ = bandScale ^ 2 / 3 := by dsimp [bandScale]; ring
  have hBcap : B ≤ biasCap := by
    dsimp [biasCap]
    have : 0 ≤ Benv := Real.sqrt_nonneg _
    linarith
  have hambCap : 0 ≤ amplitudeCap := by
    dsimp only [amplitudeCap]
    exact Real.sqrt_nonneg _
  have hBenv : 0 ≤ Benv := Real.sqrt_nonneg _
  have hresCap : 0 ≤ residualCap := by
    dsimp [residualCap]
    exact add_nonneg (add_nonneg hBenv target.coefficientSum_nonneg)
      (frozenResidualNormLogarithmicRadius_nonneg n D)
  have henergyCeil : 4 * amplitudeCap ^ 2 * residualCap ^ 2 =
      4 * amplitudeCap ^ 2 * residualCap ^ 2 := rfl
  let G := scheduledAdaptedChordGoodEnvironmentEvent n r M NEnv
    (dEnv / (2 * 3 ^ 5)) Benv
  let X := nonAmplitudeEnvironmentTuple n r
  let μ : Measure (InitializationCoordinate n r → ℝ) := initializationProbabilitySpace n r
  let residualCharge : ℝ≥0∞ := (μ.map X) Gᶜ + ENNReal.ofReal
    (logarithmicTailTolerance n D)
  have hlog : 1 < Real.log (n : ℝ) := hlogOne
  have hresidual := measure_frozenResidualUnmultipliedNormFailure_le_of_goodEnvironment
    (r := r) (M := M) (N := NEnv) (Nat.ne_of_gt (Nat.zero_lt_of_lt hn)) target
      (dEnv / (2 * 3 ^ 5)) Benv D
      hBenv hD hlog
  have hresidualTail : μ {z | residualCap <
      ‖frozenHiddenTaylorConditionalResidualSectionL2 n r M (X z)
        (initializationStandardizedOutputAmplitudeEuclideanVector n r z)
        target.eval (fun _ ↦ 1) target.continuous_eval continuous_const‖} ≤
        residualCharge := by
    simpa only [μ, X, G, residualCharge, residualCap] using hresidual
  have hband :=
    measure_initializationActualPointScoreCommonSectionEnergyBandEvent_preimage_compl_le_of_scaledPointKernelSchedule
      (n := n) (r := r) (m := N + 1) (sourceN := sourceN)
      (referenceN := referenceN) (M := M) (k := ⟨0, hnmargin⟩)
      (B := B) (A := B) (W := W) (delta := delta) (eta := eta) (tau := (n : ℝ))
      (xEpsilon := a / 16) (cosineEpsilon := a / 2)
      (grid := exactKickPointScoreUniformSourceGrid N)
      (sineEpsilon := a / 2) (q := q) (H := B) (L := L)
      (deviation := deviation) (hn := Nat.ne_of_gt hnmargin) (hr := hr)
      (hsourceN := hsourceN) (hrefN := hreferenceN) (hq := hqpos)
      (hq_le_one := hqone) (hB := hB) (hA := hB) (hW := hW)
      (hH := (by positivity)) (hdelta := hdeltaNonneg)
      (hdelta_lt_one := hdeltaOne) (hdelta_rank := hdeltaRank)
      (heta := heta) (htau := htau) (hxEpsilon := hxeps)
      (hcosineEpsilon := hcosEps) (hsineEpsilon := hsineEps)
      (hLscheduled := hLscheduled) (hdeviationScheduled := hdeviationScheduled)
      (hcenter := hcenter) (hsmall := hsmall) (hL := hLmargin)
      (d := d) (hd := hd) (hdetRef := by
        intro x hx
        exact hdetRef ⟨x, hx⟩) (hmarginBudget := hmarginBudget)
      (hgridIcc := hgridIcc) (target := target) (hBcap := hBcap)
      (covarianceRadius := covarianceRadius) (biasCap := biasCap)
      (envelopeRadius := envelopeRadius) (energyFloor := 500 * uScore ^ 2)
      (energyCeiling := 4 * amplitudeCap ^ 2 * residualCap ^ 2)
      (u := bandScale) (amplitudeCap := amplitudeCap) (residualCap := residualCap)
      (hcovarianceRadius := hcovRadius) (hbiasCap := (by positivity))
      (hbudget := hbudget) (henvelopeRadius := hEnvelopePos) (hu := (by positivity))
      (hamplitudeCap := hambCap) (hresidualCap := hresCap)
      (henergyCeiling := henergyCeil)
      (residualCharge := residualCharge) hresidualTail
  have hgoodCharge : (μ.map X) Gᶜ ≤ ENNReal.ofReal (logarithmicTailTolerance n D) := by
    simpa only [μ, X, G, r, M, Benv] using hgoodTail.le
  have hresidualCharge : residualCharge ≤
      ENNReal.ofReal (logarithmicTailTolerance n D) +
        ENNReal.ofReal (logarithmicTailTolerance n D) := by
    dsimp only [residualCharge]
    exact add_le_add hgoodCharge le_rfl
  have hAmplitudeResidual :
      ENNReal.ofReal (∑ _k : Fin n,
          2 * Real.exp (-amplitudeCap ^ 2 / (2 * (1 / 3 : ℝ)))) + residualCharge ≤
        ENNReal.ofReal (∑ _k : Fin n,
          2 * Real.exp (-amplitudeCap ^ 2 / (2 * (1 / 3 : ℝ)))) +
          (ENNReal.ofReal (logarithmicTailTolerance n D) +
            ENNReal.ofReal (logarithmicTailTolerance n D)) :=
    add_le_add le_rfl hresidualCharge
  have hfinal' :
      (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
          ((fun z ↦
            (outerWeightMatrixEnvironmentTuple n r z,
              (initializationOuterWeightMatrixEnvironmentHiddenTaylorProjectionPairFunctional
                n r M z).fst)) ⁻¹'
            initializationActualPointScoreCommonSectionEnergyBandEvent
              (n := n) (r := r) (m := N + 1) (M := M) target
              (exactKickPointScoreUniformSourceGrid N)
              (500 * uScore ^ 2)
              (4 * amplitudeCap ^ 2 * residualCap ^ 2))ᶜ ≤
        initializationPointKernelScaledActualMarginRelativeBandFailureCharge n r sourceN
          referenceN (N + 1) B B W B delta eta (n : ℝ) (a / 16) (a / 2) (a / 2) q +
          ((Finset.univ : Finset (Fin (N + 1))).sum fun _j ↦
            ENNReal.ofReal (((2 / 9 : ℝ) * (n : ℝ)⁻¹) / covarianceRadius ^ 2) +
              ENNReal.ofReal (((1 / 3 : ℝ) * 2 ^ 2) / envelopeRadius ^ 2) +
              (ENNReal.ofReal ((√(2 * Real.pi) *
                Real.sqrt ((d / (2 * 3 ^ 5)) / 20 ^ 4))⁻¹) *
                ENNReal.ofReal (2 * bandScale)) ^ 5) +
          (ENNReal.ofReal (∑ _k : Fin n,
            2 * Real.exp (-amplitudeCap ^ 2 / (2 * (1 / 3 : ℝ)))) +
            (ENNReal.ofReal (logarithmicTailTolerance n D) +
              ENNReal.ofReal (logarithmicTailTolerance n D))) := by
    calc
      _ ≤ initializationPointKernelScaledActualMarginRelativeBandFailureCharge n r sourceN
          referenceN (N + 1) B B W B delta eta (n : ℝ) (a / 16) (a / 2) (a / 2) q +
            ((Finset.univ : Finset (Fin (N + 1))).sum fun _j ↦
              ENNReal.ofReal (((2 / 9 : ℝ) * (n : ℝ)⁻¹) / covarianceRadius ^ 2) +
                ENNReal.ofReal (((1 / 3 : ℝ) * 2 ^ 2) / envelopeRadius ^ 2) +
                (ENNReal.ofReal ((√(2 * Real.pi) *
                  Real.sqrt ((d / (2 * 3 ^ 5)) / 20 ^ 4))⁻¹) *
                  ENNReal.ofReal (2 * bandScale)) ^ 5) +
            (ENNReal.ofReal (∑ _k : Fin n,
              2 * Real.exp (-amplitudeCap ^ 2 / (2 * (1 / 3 : ℝ)))) + residualCharge) := by
        simpa only [add_assoc] using hband
      _ ≤ _ := add_le_add le_rfl hAmplitudeResidual
  calc
    _ ≤ _ := hfinal'
    _ = _ := by
      simp only [initializationActualPointScoreH10SharedBandFailureCharge,
        r, Kkick, KH10, uScore, N, q, B, W, a, referenceN, eta,
        Benv, biasCap, envelopeRadius, covarianceRadius, amplitudeCap,
        bandScale]

end MMNNTrain
