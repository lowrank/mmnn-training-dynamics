import MMNNTrain.InitializationFrozenHiddenTaylorConditionalReferenceCosineFiveRowMinorAdaptiveBias
import MMNNTrain.InitializationReferenceCosineAnchorPopulationAdaptiveMarginTail

/-! Population-margin transport to the literal compactified common-energy tail. -/

namespace MMNNTrain

open MeasureTheory Set
open scoped ENNReal

noncomputable section

/-- A measurable anchored population margin supplies the remaining environmental term in the
literal adaptive-minor common-energy lower tail. -/
theorem measure_compactifiedEnergy_anchorPopulationMargin_frequencyUnit_outputBias
    {n r M : ℕ} (hn : n ≠ 0) (target : RealTrigPolynomial) (x y : ℝ)
    (S : Finset (Fin n)) (s : Fin 5 → Fin n) (hs : Function.Injective s)
    (hanchor : ∀ i, s i ∈ S) {anchorEpsilon q delta covarianceRadius biasCap envelopeRadius
      sigma u : ℝ} (hanchorEpsilon : 0 ≤ anchorEpsilon) (hdelta : 0 < delta)
    (hcovarianceRadius : 0 < covarianceRadius) (hbiasCap : 0 ≤ biasCap)
    (henvelopeRadius : 0 < envelopeRadius) (hu : 0 ≤ u) (hsigma : 0 < sigma)
    (henergy : q + covarianceRadius *
      (biasCap + target.coefficientSum + envelopeRadius) ^ 2 ≤ u ^ 2 / 3)
    (hsigmaSq : sigma ^ 2 ≤ delta / (5 / (n : ℝ)) ^ 4)
    (E : Set (((Finset.univ \ initializationOuterFeatureCoordinates n r :
      Finset (InitializationCoordinate n r)) → ℝ) × (S → ℝ × (Fin r → ℝ))))
    (hE : MeasurableSet E) (rho :
      ((Finset.univ \ initializationOuterFeatureCoordinates n r :
        Finset (InitializationCoordinate n r)) → ℝ) × (S → ℝ × (Fin r → ℝ)) →
        Matrix (Fin 5) (Fin 5) ℝ)
    (hsupport : ∀ p ∈ E, p.1 ∈ outerFeatureMatrixEnvironmentInnerFrequencyUnitEvent n r)
    (hbudget : ∀ p ∈ E, ∀ i j, anchorEpsilon < rho p i j)
    (hstable : ∀ p ∈ E, ∀ B : Matrix (Fin 5) (Fin 5) ℝ,
      finiteFiveMatrixEntrywiseClose
        (frozenHiddenTaylorConditionalReferenceCosineAnchorPopulationMatrix
          (M := M) p.1 S p.2 x y s) B (rho p) → delta ≤ B.det) :
    (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
      {z | compactifiedChordConditionalCoefficientEnergy n r M target x y
        (nonAmplitudeEnvironmentTuple n r z)
        (initializationStandardizedOutputAmplitudeEuclideanVector n r z) ≤ q} ≤
      (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).map
          (fun z ↦ (outerFeatureMatrixEnvironmentTuple n r z,
            initializationOuterFeatureAnchorRows n r S z)) Eᶜ +
        ENNReal.ofReal (50 * Real.exp (-anchorEpsilon ^ 2 /
          (2 * ∑ _k : (Finset.univ \ S : Finset (Fin n)),
            boundedIntervalSubgaussianVariance (-((n : ℝ)⁻¹) ^ 2) (((n : ℝ)⁻¹) ^ 2)))) +
        ENNReal.ofReal (2 * Real.exp (-biasCap ^ 2 / (2 * (trainableVariance n : ℝ)))) +
          (ENNReal.ofReal (((2 / 9 : ℝ) * (n : ℝ)⁻¹) / covarianceRadius ^ 2) +
            ENNReal.ofReal ((1 / 3 : ℝ) / envelopeRadius ^ 2) +
            (ENNReal.ofReal ((√(2 * Real.pi) * sigma)⁻¹) * ENNReal.ofReal (2 * u)) ^ 5) := by
  have hminor :=
    measure_map_referenceCosineAdaptiveFiveRowMinorDetEvent_compl_le_of_populationMargin
      hn S x y s hs hanchor hanchorEpsilon E hE rho hsupport hbudget hstable
  have htail := measure_compactifiedEnergy_adaptiveMinor_frequencyUnit_outputBias
    (r := r) (M := M) hn target x y hdelta hcovarianceRadius hbiasCap henvelopeRadius hu hsigma
      henergy hsigmaSq
  exact htail.trans (add_le_add (add_le_add hminor (le_refl _)) (le_refl _))

end

end MMNNTrain
