import MMNNTrain.AdaptiveCompactMargin
import
  MMNNTrain.InitializationFrozenHiddenTaylorConditionalReferenceCosineFiveRowMinorAdaptiveBias

/-!
The compact adaptive-rank certificate transported through the literal
compactified common-energy band used by the score-transfer layer.
-/

namespace MMNNTrain

open MeasureTheory Set

noncomputable section

/-- A compact pointwise positive adaptive minor supplies the full literal
common-energy band tail.  Its only non-explicit charge is the complement of
the compact rank certificate. -/
theorem exists_pos_measure_preimage_compactifiedChordCommonEnergyBand_of_compact_rank
    {n r M : ℕ} (hn : n ≠ 0) (target : RealTrigPolynomial) (x y : ℝ)
    (K : Set (NonAmplitudeEnvironment n r)) (hK : IsCompact K) (hKne : K.Nonempty)
    (hdet : ∀ e ∈ K, ∃ s : Fin 5 → Fin n, Function.Injective s ∧
      0 < (frozenHiddenTaylorConditionalReferenceCosineFiveRowMinorGram
        (n := n) (r := r) (M := M) e
        (nonAmplitudeEnvironmentCompactifiedChordSection n r x y e)
        (continuous_nonAmplitudeEnvironmentCompactifiedChordSection n r x y e) s).det)
    {covarianceRadius biasCap envelopeRadius q u amplitudeCap radius : ℝ}
    (hcovarianceRadius : 0 < covarianceRadius) (hbiasCap : 0 ≤ biasCap)
    (henvelopeRadius : 0 < envelopeRadius) (hu : 0 ≤ u)
    (hbudget : q + covarianceRadius *
      (biasCap + target.coefficientSum + envelopeRadius) ^ 2 ≤ u ^ 2 / 3)
    (hamplitudeCap : 0 ≤ amplitudeCap) (hradius : 0 < radius) :
    ∃ delta > 0, ∀ sigma : ℝ, 0 < sigma → sigma ^ 2 ≤ delta / (5 / (n : ℝ)) ^ 4 →
      (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
      ((fun z ↦
        (outerWeightMatrixEnvironmentTuple n r z,
          (initializationOuterWeightMatrixEnvironmentHiddenTaylorProjectionPairFunctional
            n r M z).fst)) ⁻¹'
        (initializationEnvironmentDependentFrozenCommonSectionEnergyBandEvent n r M target.eval
          (outerWeightMatrixEnvironmentCompactifiedChordSectionFamily n r 5 x y) q
          (amplitudeCap ^ 2 * (biasCap + target.coefficientSum + radius) ^ 2)))ᶜ ≤
        ((initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).map
            (nonAmplitudeEnvironmentTuple n r) Kᶜ +
          ENNReal.ofReal (2 * Real.exp (-biasCap ^ 2 / (2 * (trainableVariance n : ℝ)))) +
            (ENNReal.ofReal (((2 / 9 : ℝ) * (n : ℝ)⁻¹) / covarianceRadius ^ 2) +
              ENNReal.ofReal ((1 / 3 : ℝ) / envelopeRadius ^ 2) +
                (ENNReal.ofReal ((√(2 * Real.pi) * sigma)⁻¹) *
                  ENNReal.ofReal (2 * u)) ^ 5)) +
          (ENNReal.ofReal (2 * Real.exp (-biasCap ^ 2 / (2 * (trainableVariance n : ℝ)))) +
            ENNReal.ofReal (∑ _k : Fin n,
              2 * Real.exp (-amplitudeCap ^ 2 / (2 * (1 / 3 : ℝ)))) +
            ENNReal.ofReal ((1 / 3 : ℝ) / radius ^ 2)) := by
  let μ : Measure (NonAmplitudeEnvironment n r) :=
    (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).map
      (nonAmplitudeEnvironmentTuple n r)
  obtain ⟨delta, hdelta, htailK⟩ :=
    exists_pos_measure_adaptiveFiveRowMinorDetEvent_compl_le_compact_compl K hK hKne x y hdet μ
  refine ⟨delta, hdelta, ?_⟩
  intro sigma hsigma hsigmaSq
  have htail := measure_preimage_compactifiedChordCommonEnergyBand_compl_le_of_adaptiveFiveRowMinor
    (n := n) (r := r) (M := M) hn target x y hdelta hcovarianceRadius hbiasCap
      henvelopeRadius hu hsigma hbudget hsigmaSq hamplitudeCap hradius
  refine htail.trans ?_
  exact add_le_add (add_le_add (add_le_add htailK (le_refl _)) (le_refl _)) (le_refl _)

end

end MMNNTrain
