import
  MMNNTrain.InitializationFrozenHiddenTaylorConditionalReferenceCosineFiveRowMinorAdaptiveBias
import MMNNTrain.AdaptiveCompactMargin

/-!
The literal compactified conditional-energy tail with a compact adaptive-rank
certificate.  It leaves the mass of that compact certificate explicit.
-/

namespace MMNNTrain

open MeasureTheory Set

noncomputable section

/-- A compact set on which some literal selected five-row Gram is pointwise
positive supplies the whole conditional-energy lower tail.  The only
unresolved probability term is exactly the complement of that compact set. -/
theorem exists_pos_measure_compactifiedEnergy_adaptiveMinor_of_compact_rank
    {n r M : ℕ} (hn : n ≠ 0) (target : RealTrigPolynomial) (x y : ℝ)
    (K : Set (NonAmplitudeEnvironment n r)) (hK : IsCompact K) (hKne : K.Nonempty)
    (hdet : ∀ e ∈ K, ∃ s : Fin 5 → Fin n, Function.Injective s ∧
      0 < (frozenHiddenTaylorConditionalReferenceCosineFiveRowMinorGram
        (n := n) (r := r) (M := M) e
        (nonAmplitudeEnvironmentCompactifiedChordSection n r x y e)
        (continuous_nonAmplitudeEnvironmentCompactifiedChordSection n r x y e) s).det)
    {covarianceRadius biasCap envelopeRadius q u : ℝ}
    (hcovarianceRadius : 0 < covarianceRadius) (hbiasCap : 0 ≤ biasCap)
    (henvelopeRadius : 0 < envelopeRadius) (hu : 0 ≤ u)
    (hbudget : q + covarianceRadius *
      (biasCap + target.coefficientSum + envelopeRadius) ^ 2 ≤ u ^ 2 / 3) :
    ∃ delta > 0, ∀ sigma : ℝ, 0 < sigma → sigma ^ 2 ≤ delta / (5 / (n : ℝ)) ^ 4 →
      (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
        {z | compactifiedChordConditionalCoefficientEnergy n r M target x y
          (nonAmplitudeEnvironmentTuple n r z)
          (initializationStandardizedOutputAmplitudeEuclideanVector n r z) ≤ q} ≤
        (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).map
            (nonAmplitudeEnvironmentTuple n r) Kᶜ +
          ENNReal.ofReal (2 * Real.exp (-biasCap ^ 2 / (2 * (trainableVariance n : ℝ)))) +
            (ENNReal.ofReal (((2 / 9 : ℝ) * (n : ℝ)⁻¹) / covarianceRadius ^ 2) +
              ENNReal.ofReal ((1 / 3 : ℝ) / envelopeRadius ^ 2) +
                (ENNReal.ofReal ((√(2 * Real.pi) * sigma)⁻¹) *
                  ENNReal.ofReal (2 * u)) ^ 5) := by
  let μ : Measure (NonAmplitudeEnvironment n r) :=
    (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).map
      (nonAmplitudeEnvironmentTuple n r)
  obtain ⟨delta, hdelta, htailK⟩ :=
    exists_pos_measure_adaptiveFiveRowMinorDetEvent_compl_le_compact_compl K hK hKne x y hdet μ
  refine ⟨delta, hdelta, ?_⟩
  intro sigma hsigma hsigmaSq
  have htail := measure_compactifiedEnergy_adaptiveMinor_frequencyUnit_outputBias
    (n := n) (r := r) (M := M) hn target x y hdelta hcovarianceRadius hbiasCap henvelopeRadius
      hu hsigma hbudget hsigmaSq
  refine htail.trans ?_
  exact add_le_add (add_le_add htailK (le_refl _)) (le_refl _)

end

end MMNNTrain
