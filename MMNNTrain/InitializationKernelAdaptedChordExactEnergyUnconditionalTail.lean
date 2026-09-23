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
  obtain ⟨N, delta, _, _, hshared⟩ :=
    exists_eventually_shared_scheduledEnvironment_referenceField_tail_logarithmicRank
      hR hD target
  have hbudget := eventually_exactEnergy_continuumTail_of_common_goodAndField
    (R := R) target hD
  filter_upwards [hshared, hbudget] with n hshared hbudget
  obtain ⟨M, hgood, hfield⟩ := hshared
  refine ⟨M, ?_⟩
  exact hbudget M N delta hgood.le hfield.le

end

end MMNNTrain
