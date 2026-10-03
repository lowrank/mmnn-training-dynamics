import MMNNTrain.Initialization.Fields.Score.InitializationActualPointScoreCommonSectionAtlas

/-!
# Unconditional finite-grid tail from a charged point-kernel margin

This is the probability-level splice for the *literal decoded point score*.
It converts a measurable non-amplitude event carrying the actual point-kernel
singular-value margin into a common coefficient-energy band, then feeds that
band to the existing exact-score normal-volume atlas.  The margin event's
failure probability is an explicit summand, not a free uniform Gram-floor
hypothesis.  The caller can obtain that charge from the determinant bridge
and the point-chart margin ledger; upper-energy and factorial-good-event
failures remain separately explicit.
-/

namespace MMNNTrain

open MeasureTheory Set
open scoped ENNReal

noncomputable section

/-- A finite-grid lower-tail bound for the exact, sample-decoded point score.

The event `E` is a shared non-amplitude environment on which the actual
point-kernel adapted analysis map has a uniform fifth singular-value margin.
Its complement is paid once through `marginFailure`; conditional-amplitude
small-ball costs are summed over the grid.  The upper coefficient-energy
tail and the scaled-factorial comparison failure are also charged explicitly.
Thus this lemma does not assume a deterministic Gram floor over all
environments, and the score in the conclusion is not a derivative or a
chord-jet surrogate.
-/
theorem measure_initializationActualPointScoreFiniteGridLowerEvent_compl_le_of_chargedPointKernelMargin
    {n r m M : ℕ} (hn : n ≠ 0) (target : RealTrigPolynomial)
    (grid : Fin m → ℝ) (E : Set (NonAmplitudeEnvironment n r))
    (hE : MeasurableSet E) {marginFailure : ℝ≥0∞}
    (hmarginFailure :
      ((initializationProbabilitySpace n r :
        Measure (InitializationCoordinate n r → ℝ)).map
          (nonAmplitudeEnvironmentTuple n r)) Eᶜ ≤ marginFailure)
    {covarianceRadius biasCap envelopeRadius energyFloor energyCeiling
      marginSigma u B featureCap weightCap H targetCap L sigma t : ℝ}
    (hcovarianceRadius : 0 < covarianceRadius) (hbiasCap : 0 ≤ biasCap)
    (hbias : ∀ e ∈ E,
      |outerWeightMatrixEnvironmentOutputBias n r
        (outerWeightMatrixEnvironmentTuple n r (nonAmplitudeEnvironmentLift n r e))| ≤
        biasCap)
    (henvelopeRadius : 0 < envelopeRadius) (hu : 0 ≤ u)
    (henergyBudget : energyFloor + covarianceRadius *
      ((biasCap + target.coefficientSum) * 2 + envelopeRadius) ^ 2 ≤ u ^ 2 / 3)
    (hmarginSigma : 0 < marginSigma)
    (hmargin : ∀ e ∈ E, ∀ j : Fin m,
      marginSigma ≤ LinearMap.singularValues
        (initializationFrozenHiddenTaylorPointKernelAdaptedAnalysisMap n r M e (grid j)) 4)
    (upperCharge : Fin m → ℝ≥0∞)
    (hupperTail : ∀ j : Fin m,
      (initializationProbabilitySpace n r :
        Measure (InitializationCoordinate n r → ℝ))
        {z | energyCeiling < initializationPointKernelConditionalCoefficientEnergy
          n r M target (grid j) (nonAmplitudeEnvironmentTuple n r z)
            (initializationStandardizedOutputAmplitudeEuclideanVector n r z)} ≤
        upperCharge j)
    (hrank : 2 * (M + 3) < r) (henergyFloor : 0 ≤ energyFloor)
    (htargetBound : ∀ y, |target.eval y| ≤ targetCap)
    (hcenter : 1 ≤ ((n : ℝ) + 1) * H)
    (hfeatureCap : 0 ≤ featureCap) (hweightCap : 0 ≤ weightCap)
    (hH : 0 ≤ H) (hB : 0 ≤ B) (htargetCap : 0 ≤ targetCap)
    (hL : 1 ≤ L) (hT : 0 < 5 * (outerWeightVariance r : ℝ) * energyCeiling)
    (hsigmaSq : sigma ^ 2 ≤
      ((outerWeightVariance r : ℝ) * energyFloor) ^ 5 * (1 / 32 : ℝ) /
        (5 * (outerWeightVariance r : ℝ) * energyCeiling) ^ 4)
    (hthreshold : 0 ≤ t +
      initializationFullEntryScaledFactorialCauchyHiddenTaylorScoreComparisonEnvelope
        n r M featureCap L weightCap H (B + targetCap) 2)
    (hsigma : 0 < sigma) (ht : 0 ≤ t)
    {goodFailure : ℝ≥0∞}
    (hgoodFailure :
      (initializationProbabilitySpace n r :
        Measure (InitializationCoordinate n r → ℝ))
        (initializationFullEntryScaledFactorialCauchyHiddenGoodEvent
          n r B featureCap weightCap H L)ᶜ ≤ goodFailure) :
    (initializationProbabilitySpace n r :
      Measure (InitializationCoordinate n r → ℝ))
      (initializationActualPointScoreFiniteGridLowerEvent
        target.eval grid (t ^ 2))ᶜ ≤
      marginFailure +
        ((∑ j : Fin m, (
          ENNReal.ofReal (((2 / 9 : ℝ) * (n : ℝ)⁻¹) / covarianceRadius ^ 2) +
            ENNReal.ofReal (((1 / 3 : ℝ) * 2 ^ 2) / envelopeRadius ^ 2) +
            (ENNReal.ofReal ((√(2 * Real.pi) * marginSigma)⁻¹) *
              ENNReal.ofReal (2 * u)) ^ 5)) +
          (∑ j : Fin m, upperCharge j)) +
        (goodFailure +
          ∑ j ∈ (Finset.univ : Finset (Fin m)),
            (ENNReal.ofReal ((√(2 * Real.pi) * sigma)⁻¹) *
              ENNReal.ofReal (2 * (Real.sqrt (5 : ℝ) *
                (t + initializationFullEntryScaledFactorialCauchyHiddenTaylorScoreComparisonEnvelope
                  n r M featureCap L weightCap H (B + targetCap) 2)))) ^ 5) := by
  let μ : Measure (InitializationCoordinate n r → ℝ) := initializationProbabilitySpace n r
  let X := nonAmplitudeEnvironmentTuple n r
  let exposed : (InitializationCoordinate n r → ℝ) →
      OuterWeightMatrixEnvironment n r × (Fin n → Fin r → ℝ) := fun z ↦
    (outerWeightMatrixEnvironmentTuple n r z,
      (initializationOuterWeightMatrixEnvironmentHiddenTaylorProjectionPairFunctional
        n r M z).fst)
  let band := initializationActualPointScoreCommonSectionEnergyBandEvent
    (n := n) (r := r) (M := M)
    target grid energyFloor energyCeiling
  let lowCost : ℝ≥0∞ :=
    ENNReal.ofReal (((2 / 9 : ℝ) * (n : ℝ)⁻¹) / covarianceRadius ^ 2) +
      ENNReal.ofReal (((1 / 3 : ℝ) * 2 ^ 2) / envelopeRadius ^ 2) +
      (ENNReal.ofReal ((√(2 * Real.pi) * marginSigma)⁻¹) * ENNReal.ofReal (2 * u)) ^ 5
  have hbandMeas : MeasurableSet band := by
    exact measurableSet_initializationActualPointScoreCommonSectionEnergyBandEvent
      (n := n) (r := r) (M := M)
      target grid energyFloor energyCeiling
  have hbandTail :=
    measure_initializationActualPointScoreCommonSectionEnergyBandEvent_preimage_compl_le
      hn target grid E hE hcovarianceRadius hbiasCap hbias henvelopeRadius hu
      (fun _ _ ↦ henergyBudget) hmarginSigma hmargin upperCharge hupperTail
  have hbandLower (j : Fin m) (ep : OuterWeightMatrixEnvironment n r ×
      (Fin n → Fin r → ℝ)) (hep : ep ∈ band) :
      energyFloor ≤ initializationEnvironmentDependentFrozenCommonSectionCoefficientEnergy
        n r M target.eval
          (fun e ↦ initializationOuterWeightPointKernelScoreSectionFamily n r (grid j) e) ep := by
    exact (hep j).1
  have hbandUpper (j : Fin m) (ep : OuterWeightMatrixEnvironment n r ×
      (Fin n → Fin r → ℝ)) (hep : ep ∈ band) :
      initializationEnvironmentDependentFrozenCommonSectionCoefficientEnergy n r M
        target.eval
          (fun e ↦ initializationOuterWeightPointKernelScoreSectionFamily n r (grid j) e) ep ≤
        energyCeiling := by
    exact (hep j).2
  have hscore :=
    measure_initializationActualPointScoreGrid_compl_le_of_scaledTaylorEnergyBand
      hn target.eval target.continuous_eval grid band hbandMeas hrank
      B featureCap weightCap H targetCap energyFloor energyCeiling L sigma t
      htargetBound hcenter hfeatureCap hweightCap hH hB htargetCap hL henergyFloor
      hbandLower hbandUpper hT hsigmaSq hthreshold hsigma ht
  have hgood := hgoodFailure
  change μ (initializationActualPointScoreFiniteGridLowerEvent
      target.eval grid (t ^ 2))ᶜ ≤ _ at hscore
  change μ (initializationFullEntryScaledFactorialCauchyHiddenGoodEvent
      n r B featureCap weightCap H L)ᶜ ≤ _ at hgood
  have hbandTailExposed :
      μ (exposed ⁻¹' band)ᶜ ≤
        (μ.map X) Eᶜ + ((∑ j : Fin m, lowCost) + ∑ j : Fin m, upperCharge j) := by
    simpa only [μ, X, exposed, band, lowCost] using hbandTail
  have hsumLowCost :
      (∑ j : Fin m, lowCost) =
        ∑ j : Fin m,
          (ENNReal.ofReal (((2 / 9 : ℝ) * (n : ℝ)⁻¹) / covarianceRadius ^ 2) +
            ENNReal.ofReal (((1 / 3 : ℝ) * 2 ^ 2) / envelopeRadius ^ 2) +
            (ENNReal.ofReal ((√(2 * Real.pi) * marginSigma)⁻¹) *
              ENNReal.ofReal (2 * u)) ^ 5) := by
    apply Finset.sum_congr rfl
    intro j hj
    simp only [lowCost]
  have hsumCharged :
      (∑ j : Fin m, lowCost) + (∑ j : Fin m, upperCharge j) =
      (∑ j : Fin m,
          (ENNReal.ofReal (((2 / 9 : ℝ) * (n : ℝ)⁻¹) / covarianceRadius ^ 2) +
            ENNReal.ofReal (((1 / 3 : ℝ) * 2 ^ 2) / envelopeRadius ^ 2) +
            (ENNReal.ofReal ((√(2 * Real.pi) * marginSigma)⁻¹) *
              ENNReal.ofReal (2 * u)) ^ 5)) +
          (∑ j : Fin m, upperCharge j) := by
    rw [hsumLowCost]
  have hbandTail' :
      μ (exposed ⁻¹' band)ᶜ ≤ marginFailure +
        ((∑ j : Fin m, (
          ENNReal.ofReal (((2 / 9 : ℝ) * (n : ℝ)⁻¹) / covarianceRadius ^ 2) +
            ENNReal.ofReal (((1 / 3 : ℝ) * 2 ^ 2) / envelopeRadius ^ 2) +
            (ENNReal.ofReal ((√(2 * Real.pi) * marginSigma)⁻¹) *
              ENNReal.ofReal (2 * u)) ^ 5)) +
          (∑ j : Fin m, upperCharge j)) := by
    calc
      μ (exposed ⁻¹' band)ᶜ ≤
          (μ.map X) Eᶜ + ((∑ j : Fin m, lowCost) + ∑ j : Fin m, upperCharge j) :=
        hbandTailExposed
      _ ≤ marginFailure +
            ((∑ j : Fin m, lowCost) + ∑ j : Fin m, upperCharge j) :=
        add_le_add_left hmarginFailure _
      _ = marginFailure +
            ((∑ j : Fin m, (
              ENNReal.ofReal (((2 / 9 : ℝ) * (n : ℝ)⁻¹) / covarianceRadius ^ 2) +
                ENNReal.ofReal (((1 / 3 : ℝ) * 2 ^ 2) / envelopeRadius ^ 2) +
                (ENNReal.ofReal ((√(2 * Real.pi) * marginSigma)⁻¹) *
                  ENNReal.ofReal (2 * u)) ^ 5)) +
              (∑ j : Fin m, upperCharge j)) := by
        exact congrArg (fun q : ℝ≥0∞ => marginFailure + q) hsumCharged
  calc
    μ (initializationActualPointScoreFiniteGridLowerEvent
        target.eval grid (t ^ 2))ᶜ ≤
        μ (exposed ⁻¹' band)ᶜ +
          μ (initializationFullEntryScaledFactorialCauchyHiddenGoodEvent
            n r B featureCap weightCap H L)ᶜ +
          ∑ j ∈ (Finset.univ : Finset (Fin m)),
            (ENNReal.ofReal ((√(2 * Real.pi) * sigma)⁻¹) *
              ENNReal.ofReal (2 * (Real.sqrt (5 : ℝ) *
                (t + initializationFullEntryScaledFactorialCauchyHiddenTaylorScoreComparisonEnvelope
                  n r M featureCap L weightCap H (B + targetCap) 2)))) ^ 5 := by
      simpa only [μ, exposed, band] using hscore
    _ ≤ marginFailure +
          ((∑ j : Fin m, (
            ENNReal.ofReal (((2 / 9 : ℝ) * (n : ℝ)⁻¹) / covarianceRadius ^ 2) +
              ENNReal.ofReal (((1 / 3 : ℝ) * 2 ^ 2) / envelopeRadius ^ 2) +
              (ENNReal.ofReal ((√(2 * Real.pi) * marginSigma)⁻¹) *
                ENNReal.ofReal (2 * u)) ^ 5)) +
            (∑ j : Fin m, upperCharge j)) +
          (goodFailure +
            ∑ j ∈ (Finset.univ : Finset (Fin m)),
              (ENNReal.ofReal ((√(2 * Real.pi) * sigma)⁻¹) *
                ENNReal.ofReal (2 * (Real.sqrt (5 : ℝ) *
                  (t + initializationFullEntryScaledFactorialCauchyHiddenTaylorScoreComparisonEnvelope
                    n r M featureCap L weightCap H (B + targetCap) 2)))) ^ 5) := by
      let scoreCharge : ℝ≥0∞ :=
        ∑ j ∈ (Finset.univ : Finset (Fin m)),
          (ENNReal.ofReal ((√(2 * Real.pi) * sigma)⁻¹) *
            ENNReal.ofReal (2 * (Real.sqrt (5 : ℝ) *
              (t + initializationFullEntryScaledFactorialCauchyHiddenTaylorScoreComparisonEnvelope
                n r M featureCap L weightCap H (B + targetCap) 2)))) ^ 5
      have hcombined := add_le_add hbandTail' hgood
      calc
        _ ≤
            ((marginFailure +
                ((∑ j : Fin m, (
                  ENNReal.ofReal (((2 / 9 : ℝ) * (n : ℝ)⁻¹) / covarianceRadius ^ 2) +
                    ENNReal.ofReal (((1 / 3 : ℝ) * 2 ^ 2) / envelopeRadius ^ 2) +
                    (ENNReal.ofReal ((√(2 * Real.pi) * marginSigma)⁻¹) *
                      ENNReal.ofReal (2 * u)) ^ 5)) +
                  (∑ j : Fin m, upperCharge j))) +
              goodFailure) + scoreCharge := by
          simpa only [add_assoc, scoreCharge] using
            (add_le_add_left hcombined scoreCharge)
        _ = marginFailure +
              ((∑ j : Fin m, (
                ENNReal.ofReal (((2 / 9 : ℝ) * (n : ℝ)⁻¹) / covarianceRadius ^ 2) +
                  ENNReal.ofReal (((1 / 3 : ℝ) * 2 ^ 2) / envelopeRadius ^ 2) +
                  (ENNReal.ofReal ((√(2 * Real.pi) * marginSigma)⁻¹) *
                    ENNReal.ofReal (2 * u)) ^ 5)) +
                (∑ j : Fin m, upperCharge j)) +
                (goodFailure +
                  ∑ j ∈ (Finset.univ : Finset (Fin m)),
                    (ENNReal.ofReal ((√(2 * Real.pi) * sigma)⁻¹) *
                      ENNReal.ofReal (2 * (Real.sqrt (5 : ℝ) *
                        (t + initializationFullEntryScaledFactorialCauchyHiddenTaylorScoreComparisonEnvelope
                          n r M featureCap L weightCap H (B + targetCap) 2)))) ^ 5) := by
          simp only [scoreCharge]
          ac_rfl

end

end MMNNTrain
