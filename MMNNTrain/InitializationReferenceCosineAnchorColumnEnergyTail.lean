import MMNNTrain.InitializationReferenceCosineAnchorColumnEvent
import MMNNTrain.InitializationReferenceCosineAnchorDeterminantEnergyTail

/-! The compactified energy tail with its literal anchor-determinant remainder. -/

namespace MMNNTrain

open MeasureTheory Set
open scoped ENNReal

noncomputable section

/-- The only undischarged term in this literal common-energy bound is the probability of the
measurable anchor-column determinant margin event's complement. -/
theorem measure_compactifiedEnergy_anchorColumnMargin_frequencyUnit_outputBias
    {n r M : ℕ} (hn : n ≠ 0) (target : RealTrigPolynomial) (x y : ℝ)
    (S : Finset (Fin n)) (s : Fin 5 → Fin n) (hs : Function.Injective s)
    (hanchor : ∀ i, s i ∈ S) {a epsilon q delta covarianceRadius biasCap envelopeRadius sigma u : ℝ}
    (hdelta : 0 < delta) (hcovarianceRadius : 0 < covarianceRadius) (hbiasCap : 0 ≤ biasCap)
    (henvelopeRadius : 0 < envelopeRadius) (hu : 0 ≤ u) (hsigma : 0 < sigma)
    (henergy : q + covarianceRadius *
      (biasCap + target.coefficientSum + envelopeRadius) ^ 2 ≤ u ^ 2 / 3)
    (hsigmaSq : sigma ^ 2 ≤ delta / (5 / (n : ℝ)) ^ 4)
    (hmargin : 0 ≤ a / (5 * (S.card : ℝ) * ((n : ℝ)⁻¹) ^ 2) ^ 4 - 5 * epsilon)
    (hepsilon : 0 ≤ epsilon)
    (hdet : delta ≤ (a / (5 * (S.card : ℝ) * ((n : ℝ)⁻¹) ^ 2) ^ 4 - 5 * epsilon) ^ 5) :
    (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
      {z | compactifiedChordConditionalCoefficientEnergy n r M target x y
        (nonAmplitudeEnvironmentTuple n r z)
        (initializationStandardizedOutputAmplitudeEuclideanVector n r z) ≤ q} ≤
      (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).map
          (fun z ↦ (outerFeatureMatrixEnvironmentTuple n r z,
            initializationOuterFeatureAnchorRows n r S z))
          (frozenHiddenTaylorConditionalReferenceCosineAnchorColumnGramMarginEvent
            (M := M) S x y a s)ᶜ +
        ENNReal.ofReal (50 * Real.exp (-epsilon ^ 2 /
          (2 * ∑ _k : (Finset.univ \ S : Finset (Fin n)),
            boundedIntervalSubgaussianVariance (-((n : ℝ)⁻¹) ^ 2) (((n : ℝ)⁻¹) ^ 2)))) +
        ENNReal.ofReal (2 * Real.exp (-biasCap ^ 2 / (2 * (trainableVariance n : ℝ)))) +
          (ENNReal.ofReal (((2 / 9 : ℝ) * (n : ℝ)⁻¹) / covarianceRadius ^ 2) +
            ENNReal.ofReal ((1 / 3 : ℝ) / envelopeRadius ^ 2) +
            (ENNReal.ofReal ((√(2 * Real.pi) * sigma)⁻¹) * ENNReal.ofReal (2 * u)) ^ 5) := by
  exact measure_compactifiedEnergy_anchorDeterminant_frequencyUnit_outputBias
    hn target x y S s hs hanchor hdelta hcovarianceRadius hbiasCap henvelopeRadius hu hsigma
      henergy hsigmaSq
      (frozenHiddenTaylorConditionalReferenceCosineAnchorColumnGramMarginEvent
        (M := M) S x y a s)
      (measurableSet_frozenHiddenTaylorConditionalReferenceCosineAnchorColumnGramMarginEvent
        (M := M) S x y a s)
      (fun p hp ↦ hp.1) (fun p hp ↦ hp.2) hmargin hepsilon hdet

end

end MMNNTrain
