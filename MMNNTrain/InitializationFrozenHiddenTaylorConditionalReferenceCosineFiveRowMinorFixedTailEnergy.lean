import MMNNTrain.InitializationFrozenHiddenTaylorConditionalReferenceCosineFiveRowMinorAdaptiveBias
import MMNNTrain.InitializationReferenceCosineAnchorPopulationAdaptiveTail

/-!
Transfer a fixed literal five-row determinant tail through the measurable
adaptive-minor and conditional small-ball layers.  This is the short bridge
used when the analytic argument controls one prescribed injective minor.
-/

namespace MMNNTrain

open MeasureTheory Set
open scoped ENNReal

noncomputable section

/-- A tail for one prescribed injective reference-cosine minor gives the
literal compactified conditional-energy lower tail.  The remaining charges
are exactly the output-bias, covariance, section-envelope, and five-dimensional
Gaussian terms already present in the adaptive-minor estimate. -/
theorem measure_compactifiedEnergy_referenceCosineFixedMinorTail
    {n r M : ℕ} (hn : n ≠ 0) (target : RealTrigPolynomial) (x y : ℝ)
    (s : Fin 5 → Fin n) (hs : Function.Injective s)
    {delta covarianceRadius biasCap envelopeRadius q sigma u : ℝ} {c : ℝ≥0∞}
    (hdelta : 0 < delta) (hcovarianceRadius : 0 < covarianceRadius)
    (hbiasCap : 0 ≤ biasCap) (henvelopeRadius : 0 < envelopeRadius)
    (hu : 0 ≤ u) (hsigma : 0 < sigma)
    (hbudget : q + covarianceRadius *
      (biasCap + target.coefficientSum + envelopeRadius) ^ 2 ≤ u ^ 2 / 3)
    (hsigmaSq : sigma ^ 2 ≤ delta / (5 / (n : ℝ)) ^ 4)
    (htail :
      (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
        {z | (frozenHiddenTaylorConditionalReferenceCosineFiveRowMinorGram
          (n := n) (r := r) (M := M) (nonAmplitudeEnvironmentTuple n r z)
          (nonAmplitudeEnvironmentCompactifiedChordSection n r x y
            (nonAmplitudeEnvironmentTuple n r z))
          (continuous_nonAmplitudeEnvironmentCompactifiedChordSection n r x y
            (nonAmplitudeEnvironmentTuple n r z)) s).det < delta} ≤ c) :
    (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
      {z | compactifiedChordConditionalCoefficientEnergy n r M target x y
        (nonAmplitudeEnvironmentTuple n r z)
        (initializationStandardizedOutputAmplitudeEuclideanVector n r z) ≤ q} ≤
      c + ENNReal.ofReal (2 * Real.exp (-biasCap ^ 2 /
        (2 * (trainableVariance n : ℝ)))) +
        (ENNReal.ofReal (((2 / 9 : ℝ) * (n : ℝ)⁻¹) /
          covarianceRadius ^ 2) +
          ENNReal.ofReal ((1 / 3 : ℝ) / envelopeRadius ^ 2) +
          (ENNReal.ofReal ((√(2 * Real.pi) * sigma)⁻¹) *
            ENNReal.ofReal (2 * u)) ^ 5) := by
  have hadaptive :=
    measure_map_referenceCosineAdaptiveFiveRowMinorDetEvent_compl_le_of_anchorTail
      (n := n) (r := r) (M := M) x y delta s hs htail
  have henergy := measure_compactifiedEnergy_adaptiveMinor_frequencyUnit_outputBias
    (n := n) (r := r) (M := M) hn target x y hdelta hcovarianceRadius hbiasCap
      henvelopeRadius hu hsigma hbudget hsigmaSq
  exact henergy.trans
    (add_le_add (add_le_add hadaptive (le_refl _)) (le_refl _))

end

end MMNNTrain
