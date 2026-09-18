import MMNNTrain.InitializationOuterFeatureMatrixFiberGaussianChordDiagonalMeshTailCalibration
import MMNNTrain.InitializationOuterFeatureMatrixFiberTargetBasisTestRelativeReferenceTail

/-!
The diagonal calibration yields an actual high-probability target-test
population-reference event, not merely a bound on an auxiliary charge.
-/

namespace MMNNTrain

open MeasureTheory ProbabilityTheory Set

noncomputable section

namespace RealTrigPolynomial

/-- At one common diagonal width and rank, the literal bounded target-test
population-reference bad event has arbitrarily small probability while the
deterministic relative-band mesh budget holds. -/
theorem exists_diagonalGaussianChord_targetBasisTestPopulationReferenceBadEvent_lt
    (target : RealTrigPolynomial) {rho epsilon q : ℝ} (hrho : 0 < rho)
    (hepsilon : 0 < epsilon) (hq : 0 < q) :
    ∃ t N : ℕ, ∃ delta eta failureBudget : ℝ, 5 ≤ t ∧ 0 < N ∧
      0 < delta ∧ delta < 1 ∧ 2 / (9 * (t : ℝ) + 2) ≤ delta ∧ 0 ≤ eta ∧
      0 < failureBudget ∧ failureBudget ≤ 4 * (t : ℝ) * (t : ℝ) ∧
      target.centeredTargetL2BasisRepresentativeEnvelope ^ 2 *
        (initializationOuterFeatureMatrixFiberGaussianChordRelativeBandProfileMeshDeviation
          t delta eta +
        initializationOuterFeatureMatrixFiberGaussianChordReferenceAbsTailMeshExcess t t N
          (initializationAllHiddenWeightRowEnergyThreshold t t failureBudget)) ≤ rho ∧
      (initializationProbabilitySpace t t : Measure (InitializationCoordinate t t → ℝ)).real
        (initializationOuterFeatureMatrixFiberTargetBasisTestPopulationReferenceBadEvent
          target t t (epsilon + rho)) < q := by
  obtain ⟨t, N, delta, eta, failureBudget, ht, _hminWidth, hN, hdelta, hdelta_lt_one, hdelta_rank,
    heta, hfailureBudget, hfailureBudget_le, hthreshold, hbudget, hfailure⟩ :=
    exists_diagonalGaussianChord_mesh_actualRelativeBandCalibration target 5 hrho hepsilon hq
  have htpos : 0 < t := lt_of_lt_of_le (by norm_num) ht
  have htne : t ≠ 0 := Nat.ne_of_gt htpos
  let k : Fin t := ⟨0, htpos⟩
  have htau : 0 ≤ initializationAllHiddenWeightRowEnergyThreshold t t failureBudget := by
    rw [hthreshold]
    exact Nat.cast_nonneg t
  have htail := measureReal_targetBasisTestPopulationReferenceBadEvent_le_relativeBand
    k htne htpos hN target delta eta
      (initializationAllHiddenWeightRowEnergyThreshold t t failureBudget) epsilon rho
      hdelta.le hdelta_lt_one hdelta_rank heta htau hepsilon.le hbudget
  refine ⟨t, N, delta, eta, failureBudget, ht, hN, hdelta, hdelta_lt_one, hdelta_rank,
    heta, hfailureBudget, hfailureBudget_le, hbudget, ?_⟩
  calc
    (initializationProbabilitySpace t t : Measure (InitializationCoordinate t t → ℝ)).real
        (initializationOuterFeatureMatrixFiberTargetBasisTestPopulationReferenceBadEvent
          target t t (epsilon + rho)) ≤
        8 * Real.exp (-epsilon ^ 2 /
          (2 * ∑ _k : Fin t, boundedIntervalSubgaussianVariance
            (-target.outerFeatureMatrixFiberTargetBasisTestGramEntryEnvelope t)
            (target.outerFeatureMatrixFiberTargetBasisTestGramEntryEnvelope t))) +
          (((N + 1 : ℕ) : ℝ) ^ 2 *
            initializationOuterFeatureMatrixFiberGaussianChordRelativeBandReferenceTailRankCharge
              t t delta eta +
            2 * (t : ℝ) * (t : ℝ) * Real.exp
              (-(3 * initializationAllHiddenWeightRowEnergyThreshold t t failureBudget / 2))) :=
      htail
    _ = target.targetBasisTestPopulationReferenceRelativeBandHiddenEnergyFailure
        t t N delta eta epsilon failureBudget := by
      unfold targetBasisTestPopulationReferenceRelativeBandHiddenEnergyFailure
      rw [initializationAllHiddenWeight_rowEnergyTail_charge_eq_half_failureBudget
        t t htne htne hfailureBudget]
    _ < q := hfailure

end RealTrigPolynomial

end

end MMNNTrain
