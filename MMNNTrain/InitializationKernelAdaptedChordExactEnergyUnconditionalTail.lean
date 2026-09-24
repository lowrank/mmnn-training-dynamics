import MMNNTrain.InitializationKernelAdaptedChordExactEnergyBudget
import MMNNTrain.InitializationKernelAdaptedChordSharedLogarithmicTail

/-!
# Unconditional inverse-logarithmic exact coefficient-energy tail

The scheduled environment and continuum reference-field witnesses use the
same grid index, closing the probability budget for the literal compactified
coefficient-energy sublevel at a shrinking threshold.
-/

namespace MMNNTrain

open Filter MeasureTheory
open scoped ENNReal Real

noncomputable section

/-- At logarithmic hidden rank, some common finite-grid index gives a pure
inverse-logarithmic bound for the exact compactified coefficient-energy
sublevel, with no conditional probability hypotheses. -/
theorem exists_eventually_compactifiedChordConditionalCoefficientEnergy_continuum_tail_quarterRank
    {R D : ℝ} (hR : 2 ≤ R) (hD : 0 ≤ D) (target : RealTrigPolynomial) :
    ∀ᶠ n : ℕ in atTop,
      ∃ M : ℕ,
        let r := logarithmicHiddenRank R n
        M = r / 4 ∧
        2 * (M + 3) < r ∧
        let B := fullEntryGaussianTrainableThreshold n r
          (logarithmicTailTolerance n (D + 5))
        let L := B + target.coefficientSum +
          frozenResidualNormLogarithmicRadius n (D + 3)
        let u := logarithmicTailTolerance n (D + 2) / (8 * (1 + L))
        (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
          {z | ∃ p : CompactifiedChordEndpoint,
            compactifiedChordConditionalCoefficientEnergy n r M target p.1.1 p.1.2
              (nonAmplitudeEnvironmentTuple n r z)
              (initializationStandardizedOutputAmplitudeEuclideanVector n r z) ≤
                u ^ 2 / 6} <
          ENNReal.ofReal (logarithmicTailTolerance n D) := by
  obtain ⟨N, delta, _, _, hshared⟩ :=
    exists_eventually_shared_scheduledEnvironment_referenceField_tail_logarithmicRank_quarterRank
      hR hD target
  have hbudget := eventually_exactEnergy_continuumTail_of_common_goodAndField
    (R := R) target hD
  filter_upwards [hshared, hbudget] with n hshared hbudget
  obtain ⟨M, hquarter, hwidth, hgood, hfield⟩ := hshared
  let r := logarithmicHiddenRank R n
  refine ⟨M, ?_⟩
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · simpa only [r] using hquarter
  · simpa only [r] using hwidth
  · exact hbudget M N delta hgood.le hfield.le

/-- The unconditional continuum energy tail with the original width-only
degree interface. -/
theorem exists_eventually_compactifiedChordConditionalCoefficientEnergy_continuum_tail_with_width
    {R D : ℝ} (hR : 2 ≤ R) (hD : 0 ≤ D) (target : RealTrigPolynomial) :
    ∀ᶠ n : ℕ in atTop,
      ∃ M : ℕ,
        let r := logarithmicHiddenRank R n
        2 * (M + 3) < r ∧
        let B := fullEntryGaussianTrainableThreshold n r
          (logarithmicTailTolerance n (D + 5))
        let L := B + target.coefficientSum +
          frozenResidualNormLogarithmicRadius n (D + 3)
        let u := logarithmicTailTolerance n (D + 2) / (8 * (1 + L))
        (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
          {z | ∃ p : CompactifiedChordEndpoint,
            compactifiedChordConditionalCoefficientEnergy n r M target p.1.1 p.1.2
              (nonAmplitudeEnvironmentTuple n r z)
              (initializationStandardizedOutputAmplitudeEuclideanVector n r z) ≤
                u ^ 2 / 6} <
          ENNReal.ofReal (logarithmicTailTolerance n D) := by
  have htail :=
    exists_eventually_compactifiedChordConditionalCoefficientEnergy_continuum_tail_quarterRank
      hR hD target
  filter_upwards [htail] with n hn
  obtain ⟨M, _hquarter, hwidth, henergy⟩ := hn
  exact ⟨M, hwidth, henergy⟩

/-- At logarithmic hidden rank, some common finite-grid index gives a pure
inverse-logarithmic bound for the exact compactified coefficient-energy
sublevel, with no conditional probability hypotheses. -/
theorem exists_eventually_compactifiedChordConditionalCoefficientEnergy_continuum_tail
    {R D : ℝ} (hR : 2 ≤ R) (hD : 0 ≤ D) (target : RealTrigPolynomial) :
    ∀ᶠ n : ℕ in atTop,
      ∃ M : ℕ,
        let r := logarithmicHiddenRank R n
        let B := fullEntryGaussianTrainableThreshold n r
          (logarithmicTailTolerance n (D + 5))
        let L := B + target.coefficientSum +
          frozenResidualNormLogarithmicRadius n (D + 3)
        let u := logarithmicTailTolerance n (D + 2) / (8 * (1 + L))
        (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
          {z | ∃ p : CompactifiedChordEndpoint,
            compactifiedChordConditionalCoefficientEnergy n r M target p.1.1 p.1.2
              (nonAmplitudeEnvironmentTuple n r z)
              (initializationStandardizedOutputAmplitudeEuclideanVector n r z) ≤
                u ^ 2 / 6} <
          ENNReal.ofReal (logarithmicTailTolerance n D) := by
  have hstrong :=
    exists_eventually_compactifiedChordConditionalCoefficientEnergy_continuum_tail_with_width
      hR hD target
  filter_upwards [hstrong] with n hstrong
  obtain ⟨M, _hwidth, htail⟩ := hstrong
  exact ⟨M, htail⟩

#print axioms exists_eventually_compactifiedChordConditionalCoefficientEnergy_continuum_tail_quarterRank

end

end MMNNTrain
