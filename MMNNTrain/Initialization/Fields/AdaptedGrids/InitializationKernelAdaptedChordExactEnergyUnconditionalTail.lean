import MMNNTrain.Initialization.Fields.AdaptedGrids.InitializationKernelAdaptedChordExactEnergyBudget
import MMNNTrain.Initialization.Fields.AdaptedGrids.InitializationKernelAdaptedChordSharedLogarithmicTail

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

/-- The exact-energy tail at the paper's kick scale for the admissible choice
`δ_exp = 3/4`, reusing the existing cubic field-tail theorem. -/
theorem exists_eventually_compactifiedChordConditionalCoefficientEnergy_continuum_tail_paperKickScale
    {R D : ℝ} (hR : 2 ≤ R) (hD : 0 ≤ D) (target : RealTrigPolynomial) :
    ∃ N : ℕ, ∃ deltaEnv : ℝ, 0 < N ∧ 0 < deltaEnv ∧
      ∀ᶠ n : ℕ in atTop,
        ∃ M : ℕ,
          let r := logarithmicHiddenRank R n
          M = r / 4 ∧
          2 * (M + 3) < r ∧
          let B := fullEntryGaussianTrainableThreshold n r
            (logarithmicTailTolerance n (D + 17 / 16 + 2))
          let L := B + target.coefficientSum +
            frozenResidualNormLogarithmicRadius n (D + 17 / 16)
          let u := logarithmicTailTolerance n (D / 3 + 3 / 8) / (8 * (1 + L))
          (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
            {z | ∃ p : CompactifiedChordEndpoint,
              compactifiedChordConditionalCoefficientEnergy n r M target p.1.1 p.1.2
                (nonAmplitudeEnvironmentTuple n r z)
                (initializationStandardizedOutputAmplitudeEuclideanVector n r z) ≤
                  u ^ 2 / 6} ≤
            ENNReal.ofReal (logarithmicTailTolerance n D) := by
  obtain ⟨N, deltaEnv, hN, hdeltaEnv, hfield⟩ :=
    exists_eventually_shared_scheduledEnvironment_referenceField_tail_cubicExponent
      (R := R) (D := D + 1 / 16) (S := D + 17 / 16)
      (E := D / 3 + 3 / 8) hR (by linarith) (by linarith) (by nlinarith) target
  have hbudget := eventually_exactEnergy_continuumTail_of_common_goodAndField_with_scales
    (R := R) (D := D) (D₁ := D + 17 / 16 + 2) (D₂ := D + 17 / 16)
    (E := D / 3 + 3 / 8) (C := D + 1 / 32) target
    (by linarith) (by linarith) (by linarith) (by linarith)
  have hlogAtTop : Tendsto (fun n : ℕ ↦ Real.log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hlog := hlogAtTop.eventually (eventually_gt_atTop 1)
  refine ⟨N, deltaEnv, hN, hdeltaEnv, ?_⟩
  filter_upwards [hfield, hbudget, hlog, eventually_gt_atTop 1]
    with n hfield hbudget hlog hn
  obtain ⟨M, hquarter, hwidth, hgood, hsmall⟩ := hfield
  have hlogOne : 1 ≤ Real.log (n : ℝ) := by linarith
  have hfieldScale :
      logarithmicTailTolerance n (D + 1 / 16) ≤
        logarithmicTailTolerance n (D + 1 / 32) := by
    unfold logarithmicTailTolerance
    exact Real.rpow_le_rpow_of_exponent_le hlogOne (by linarith)
  have hgood' :
      scheduledAdaptedChordGoodEnvironmentFailure n (logarithmicHiddenRank R n)
        M N deltaEnv
        (fullEntryGaussianTrainableThreshold n (logarithmicHiddenRank R n)
          (logarithmicTailTolerance n (D + 17 / 16 + 2))) ≤
        ENNReal.ofReal (logarithmicTailTolerance n (D + 17 / 16)) := by
    exact hgood.le
  have hsmall' :
      (initializationProbabilitySpace n (logarithmicHiddenRank R n) :
          Measure (InitializationCoordinate n (logarithmicHiddenRank R n) → ℝ))
        {z | ∃ p : CompactifiedChordEndpoint,
          ‖frozenReferenceCosineCompactifiedField n (logarithmicHiddenRank R n) M
            (nonAmplitudeEnvironmentTuple n (logarithmicHiddenRank R n) z) target
            (initializationStandardizedOutputAmplitudeEuclideanVector n
              (logarithmicHiddenRank R n) z) p‖ ≤
              logarithmicTailTolerance n (D / 3 + 3 / 8) /
                (8 * (1 + (fullEntryGaussianTrainableThreshold n
                    (logarithmicHiddenRank R n)
                    (logarithmicTailTolerance n (D + 17 / 16 + 2)) + target.coefficientSum +
                  frozenResidualNormLogarithmicRadius n (D + 17 / 16))))} ≤
        ENNReal.ofReal (logarithmicTailTolerance n (D + 1 / 32)) := by
    exact hsmall.le.trans (ENNReal.ofReal_le_ofReal hfieldScale)
  have htail := hbudget M N deltaEnv hgood' hsmall'
  refine ⟨M, ?_⟩
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · simpa only [logarithmicHiddenRank] using hquarter
  · simpa only [logarithmicHiddenRank] using hwidth
  · exact htail.le

#print axioms exists_eventually_compactifiedChordConditionalCoefficientEnergy_continuum_tail_quarterRank
#print axioms
  exists_eventually_compactifiedChordConditionalCoefficientEnergy_continuum_tail_paperKickScale

end

end MMNNTrain
