import MMNNTrain.Initialization.Fields.Score.InitializationPointKernelScaledActualMarginSchedule
import MMNNTrain.Initialization.Fields.Score.InitializationActualPointScoreChargedMarginGridTail

/-!
# Scheduled determinant charge for the literal point-score grid

This module composes the scaled-factorial point-kernel margin schedule with
the exact finite-grid point-score tail.  The determinant event supplies the
singular-value margin via the trace cap.  All remaining analytic inputs,
especially the conditional-energy upper tail and the scaled-Taylor good-event
failure, stay explicit hypotheses.
-/

namespace MMNNTrain

open MeasureTheory
open scoped ENNReal

noncomputable section

/-- The manuscript relative-band charge for the shared literal point-kernel
margin event.  The point-square, full-entry, reference-mesh, cosine, and
finite-grid weighted-sine failures are all retained. -/
def initializationPointKernelScaledActualMarginRelativeBandFailureCharge
    (n r sourceN referenceN m : ℕ)
    (B A W H delta eta tau xEpsilon cosineEpsilon sineEpsilon q : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal ((((sourceN + 1 : ℕ) : ℝ) ^ 2) *
    (2 * Real.exp (-((n : ℝ) * xEpsilon) ^ 2 /
      (2 * ∑ _j ∈ (Finset.univ : Finset (Fin n)),
        boundedIntervalSubgaussianVariance (-1) 1)))) +
    (ENNReal.ofReal (fullEntryGaussianFailureBudget n r B A W H + q / 8) +
      ENNReal.ofReal
        ((((referenceN + 1 : ℕ) : ℝ) ^ 2 *
            initializationOuterFeatureMatrixFiberGaussianChordRelativeBandReferenceTailRankCharge
              n r delta eta) +
          2 * (r : ℝ) * (n : ℝ) * Real.exp (-(3 * tau / 2))) +
      ENNReal.ofReal (20 / ((n : ℝ) * cosineEpsilon ^ 2))) +
    ∑ _j : Fin m, ENNReal.ofReal (∑ _ij : Fin 5 × Fin 5,
      4 * Real.exp (-(2 * sineEpsilon) ^ 2 /
        (2 * ∑ _k : Fin n,
          boundedIntervalSubgaussianVariance 0 ((n : ℝ)⁻¹ * (2 * 1) ^ 2))))

/-- A one-step paper-scale splice: the relative-band point-kernel schedule
controls the shared determinant event, whose trace-based singular-value
margin then feeds the exact decoded point-score grid tail.

The schedule hypotheses are deliberately explicit so this theorem can be
instantiated with the eventual rank/mesh schedule.  The upper coefficient
energy tails and the scaled-Taylor comparison failure are not hidden in the
margin charge and remain separate inputs. -/
theorem measure_initializationActualPointScoreFiniteGridLowerEvent_compl_le_of_scaledPointKernelSchedule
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
    {covarianceRadius biasCap envelopeRadius energyFloor energyCeiling u
      featureCap weightCap targetCap sigma t : ℝ}
    (hBcap : B ≤ biasCap)
    (hrank : 2 * (M + 3) < r)
    (target : RealTrigPolynomial)
    (hcovarianceRadius : 0 < covarianceRadius) (hbiasCap : 0 ≤ biasCap)
    (hbudget : energyFloor + covarianceRadius *
      ((biasCap + target.coefficientSum) * 2 + envelopeRadius) ^ 2 ≤ u ^ 2 / 3)
    (henvelopeRadius : 0 < envelopeRadius) (hu : 0 ≤ u)
    (henergyFloor : 0 ≤ energyFloor)
    (hT : 0 < 5 * (outerWeightVariance r : ℝ) * energyCeiling)
    (hsigmaSq : sigma ^ 2 ≤
      ((outerWeightVariance r : ℝ) * energyFloor) ^ 5 * (1 / 32 : ℝ) /
        (5 * (outerWeightVariance r : ℝ) * energyCeiling) ^ 4)
    (htargetBound : ∀ y, |target.eval y| ≤ targetCap)
    (htargetCap : 0 ≤ targetCap) (hfeatureCap : 0 ≤ featureCap)
    (hweightCap : 0 ≤ weightCap)
    (hthreshold : 0 ≤ t +
      initializationFullEntryScaledFactorialCauchyHiddenTaylorScoreComparisonEnvelope
        n r M featureCap L weightCap H (B + targetCap) 2)
    (hsigma : 0 < sigma) (ht : 0 ≤ t)
    (upperCharge : Fin m → ℝ≥0∞)
    (hupperTail : ∀ j : Fin m,
      (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
        {z | energyCeiling < initializationPointKernelConditionalCoefficientEnergy
          n r M target (grid j) (nonAmplitudeEnvironmentTuple n r z)
            (initializationStandardizedOutputAmplitudeEuclideanVector n r z)} ≤
        upperCharge j)
    {goodFailure : ℝ≥0∞}
    (hgoodFailure :
      (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
        (initializationFullEntryScaledFactorialCauchyHiddenGoodEvent
          n r B featureCap weightCap H L)ᶜ ≤ goodFailure) :
    (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
      (initializationActualPointScoreFiniteGridLowerEvent target.eval grid (t ^ 2))ᶜ ≤
      initializationPointKernelScaledActualMarginRelativeBandFailureCharge n r sourceN
        referenceN m B A W H delta eta tau xEpsilon cosineEpsilon sineEpsilon q +
        ((∑ j : Fin m, (
          ENNReal.ofReal (((2 / 9 : ℝ) * (n : ℝ)⁻¹) / covarianceRadius ^ 2) +
            ENNReal.ofReal (((1 / 3 : ℝ) * 2 ^ 2) / envelopeRadius ^ 2) +
            (ENNReal.ofReal ((√(2 * Real.pi) *
              Real.sqrt ((d / (2 * 3 ^ 5)) / 20 ^ 4))⁻¹) *
              ENNReal.ofReal (2 * u)) ^ 5)) +
          (∑ j : Fin m, upperCharge j)) +
        (goodFailure +
          ∑ j ∈ (Finset.univ : Finset (Fin m)),
            (ENNReal.ofReal ((√(2 * Real.pi) * sigma)⁻¹) *
              ENNReal.ofReal (2 * (Real.sqrt (5 : ℝ) *
                (t + initializationFullEntryScaledFactorialCauchyHiddenTaylorScoreComparisonEnvelope
                  n r M featureCap L weightCap H (B + targetCap) 2)))) ^ 5) := by
  subst L
  subst deviation
  let marginFloor : ℝ := d / (2 * 3 ^ 5)
  let marginSigma : ℝ := Real.sqrt (marginFloor / 20 ^ 4)
  let E : Set (NonAmplitudeEnvironment n r) :=
    initializationPointKernelConditionalEnergyDeterminantEnvironmentGoodSet
      (n := n) (r := r) (m := m) (M := M) grid biasCap marginFloor
  let X := nonAmplitudeEnvironmentTuple n r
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
      hn hr hsourceN hrefN hq hq_le_one hB hA hW (by exact hH) hdelta
      hdelta_lt_one hdelta_rank heta htau hxEpsilon hcosineEpsilon hsineEpsilon
      hcenter hsmall hL hd hdetRef hmarginBudget hBcap hgridIcc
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
  simpa only [marginSigma, marginFloor] using
    (measure_initializationActualPointScoreFiniteGridLowerEvent_compl_le_of_chargedPointKernelMargin
      hn target grid E hE hmarginFailure' hcovarianceRadius hbiasCap hbias
      henvelopeRadius hu hbudget hmarginSigma hmargin upperCharge hupperTail
      hrank henergyFloor htargetBound hcenter hfeatureCap hweightCap hH
      hB htargetCap hL hT hsigmaSq hthreshold hsigma ht hgoodFailure)

end

end MMNNTrain
