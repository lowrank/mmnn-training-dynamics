import MMNNTrain.InitializationCauchyPositiveReferenceRelativeBandHiddenEnergyProbability
import MMNNTrain.InitializationOuterFeatureMatrixFiberGaussianChordDiagonalGridRelativeBandTailDecay
import MMNNTrain.InitializationOuterFeatureMatrixFiberGaussianChordRelativeBandHiddenEnergyMeshChoice

/-!
The common diagonal failure ledger is converted to the literal Cauchy-facing
relative-band failure expression with its calibrated hidden-energy threshold.
-/

namespace MMNNTrain

open Filter Topology

noncomputable section

namespace RealTrigPolynomial

/-- One common diagonal width, rank, compactified mesh, and calibrated energy
budget make the literal target-test relative-band hidden-energy failure smaller
than any prescribed positive budget. -/
theorem exists_diagonalGaussianChord_actualRelativeBandFailure_lt
    (target : RealTrigPolynomial) {a delta rho epsilon q : ℝ} (ha : 0 < a)
    (hdelta : 0 < delta) (hdelta_lt_one : delta < 1) (hrho : 0 < rho)
    (hepsilon : 0 < epsilon) (hq : 0 < q) :
    ∃ t N : ℕ, ∃ failureBudget : ℝ, 5 ≤ t ∧
      N = initializationOuterFeatureMatrixFiberGaussianChordReferenceMeshResolutionChoice
        t t (t : ℝ) a ∧
      0 < N ∧ 0 < failureBudget ∧ failureBudget ≤ 4 * (t : ℝ) * (t : ℝ) ∧
      initializationAllHiddenWeightRowEnergyThreshold t t failureBudget = (t : ℝ) ∧
      target.targetBasisTestPopulationReferenceRelativeBandHiddenEnergyFailure
        t t N delta (9 * rho * (t : ℝ)) epsilon failureBudget < q := by
  obtain ⟨t, ht, hledger⟩ :=
    exists_diagonalGaussianChord_jointFailureCharge_lt target ha hdelta hdelta_lt_one
      hrho hepsilon hq
  have htpos : 0 < t := lt_of_lt_of_le (by norm_num) ht
  have htne : t ≠ 0 := Nat.ne_of_gt htpos
  let N := initializationOuterFeatureMatrixFiberGaussianChordReferenceMeshResolutionChoice
    t t (t : ℝ) a
  let failureBudget : ℝ :=
    4 * (t : ℝ) * (t : ℝ) * Real.exp (-(3 * (t : ℝ) / 2))
  have hN : 0 < N := by
    dsimp only [N]
    exact initializationOuterFeatureMatrixFiberGaussianChordReferenceMeshResolutionChoice_pos
      t t (t : ℝ) a
  have hfailureBudget : 0 < failureBudget := by
    dsimp only [failureBudget]
    positivity
  have hfailureBudget_le : failureBudget ≤ 4 * (t : ℝ) * (t : ℝ) := by
    have hexp : Real.exp (-(3 * (t : ℝ) / 2)) ≤ 1 := by
      rw [← Real.exp_zero]
      apply Real.exp_le_exp.mpr
      have htNonneg : 0 ≤ (t : ℝ) := Nat.cast_nonneg t
      nlinarith
    calc
      failureBudget ≤ 4 * (t : ℝ) * (t : ℝ) * 1 := by
        dsimp only [failureBudget]
        gcongr
      _ = 4 * (t : ℝ) * (t : ℝ) := by ring
  have hthreshold : initializationAllHiddenWeightRowEnergyThreshold t t failureBudget =
      (t : ℝ) := by
    dsimp only [failureBudget]
    exact initializationAllHiddenWeightRowEnergyThreshold_eq_of_charge t t htne htne (t : ℝ)
  have hledger' :
      ((N + 1 : ℕ) : ℝ) ^ 2 *
          (initializationOuterFeatureMatrixFiberGaussianChordRelativeBandReferenceTailRankCharge
            t t delta (9 * rho * (t : ℝ)) +
          8 * Real.exp (-epsilon ^ 2 /
            (2 * (target.centeredTargetL2BasisRepresentativeEnvelope ^ 4 / (t : ℝ))))) +
        2 * (t : ℝ) * (t : ℝ) * Real.exp (-(3 * (t : ℝ) / 2)) < q := by
    simpa only [N] using hledger
  have hgrid_one : 1 ≤ ((N + 1 : ℕ) : ℝ) ^ 2 := by
    have hsuccessor : (1 : ℕ) ≤ N + 1 := Nat.succ_le_succ (Nat.zero_le N)
    have hsuccessorReal : (1 : ℝ) ≤ ((N + 1 : ℕ) : ℝ) := by
      exact_mod_cast hsuccessor
    nlinarith [sq_nonneg (((N + 1 : ℕ) : ℝ) - 1)]
  have hcenter_nonneg : 0 ≤
      8 * Real.exp (-epsilon ^ 2 /
        (2 * (target.centeredTargetL2BasisRepresentativeEnvelope ^ 4 / (t : ℝ)))) := by
    positivity
  have hcenter_le :
      8 * Real.exp (-epsilon ^ 2 /
        (2 * (target.centeredTargetL2BasisRepresentativeEnvelope ^ 4 / (t : ℝ)))) ≤
      ((N + 1 : ℕ) : ℝ) ^ 2 *
        (8 * Real.exp (-epsilon ^ 2 /
          (2 * (target.centeredTargetL2BasisRepresentativeEnvelope ^ 4 / (t : ℝ))))) := by
    calc
      8 * Real.exp (-epsilon ^ 2 /
          (2 * (target.centeredTargetL2BasisRepresentativeEnvelope ^ 4 / (t : ℝ)))) =
        1 * (8 * Real.exp (-epsilon ^ 2 /
          (2 * (target.centeredTargetL2BasisRepresentativeEnvelope ^ 4 / (t : ℝ))))) := by ring
      _ ≤ ((N + 1 : ℕ) : ℝ) ^ 2 *
          (8 * Real.exp (-epsilon ^ 2 /
            (2 * (target.centeredTargetL2BasisRepresentativeEnvelope ^ 4 / (t : ℝ))))) := by
          gcongr
  refine ⟨t, N, failureBudget, ht, rfl, hN, hfailureBudget, hfailureBudget_le,
    hthreshold, ?_⟩
  have hvariance :
      (↑(∑ _k : Fin t, boundedIntervalSubgaussianVariance
        (-target.outerFeatureMatrixFiberTargetBasisTestGramEntryEnvelope t)
        (target.outerFeatureMatrixFiberTargetBasisTestGramEntryEnvelope t)) : ℝ) =
        target.centeredTargetL2BasisRepresentativeEnvelope ^ 4 / (t : ℝ) := by
    simpa only [NNReal.coe_sum] using targetBasisTestGramEntry_varianceSum_eq target htne
  unfold targetBasisTestPopulationReferenceRelativeBandHiddenEnergyFailure
  rw [hvariance]
  have hhalf : failureBudget / 2 =
      2 * (t : ℝ) * (t : ℝ) * Real.exp (-(3 * (t : ℝ) / 2)) := by
    dsimp only [failureBudget]
    ring
  rw [hhalf]
  calc
    8 * Real.exp (-epsilon ^ 2 /
        (2 * (target.centeredTargetL2BasisRepresentativeEnvelope ^ 4 / (t : ℝ)))) +
        (((N + 1 : ℕ) : ℝ) ^ 2 *
          initializationOuterFeatureMatrixFiberGaussianChordRelativeBandReferenceTailRankCharge
            t t delta (9 * rho * (t : ℝ)) +
          2 * (t : ℝ) * (t : ℝ) * Real.exp (-(3 * (t : ℝ) / 2))) ≤
        ((N + 1 : ℕ) : ℝ) ^ 2 *
          (8 * Real.exp (-epsilon ^ 2 /
            (2 * (target.centeredTargetL2BasisRepresentativeEnvelope ^ 4 / (t : ℝ)))) +
          initializationOuterFeatureMatrixFiberGaussianChordRelativeBandReferenceTailRankCharge
            t t delta (9 * rho * (t : ℝ))) +
          2 * (t : ℝ) * (t : ℝ) * Real.exp (-(3 * (t : ℝ) / 2)) := by
          nlinarith
    _ = ((N + 1 : ℕ) : ℝ) ^ 2 *
          (initializationOuterFeatureMatrixFiberGaussianChordRelativeBandReferenceTailRankCharge
            t t delta (9 * rho * (t : ℝ)) +
          8 * Real.exp (-epsilon ^ 2 /
            (2 * (target.centeredTargetL2BasisRepresentativeEnvelope ^ 4 / (t : ℝ))))) +
          2 * (t : ℝ) * (t : ℝ) * Real.exp (-(3 * (t : ℝ) / 2)) := by ring
    _ < q := hledger'

/-- The grid-weighted diagonal ledger dominates the literal Cauchy-facing
failure expression pointwise; this exposes the reusable algebraic transfer
behind the preceding selector. -/
theorem diagonalGaussianChord_actualRelativeBandFailure_lt_of_ledger
    (target : RealTrigPolynomial) {t N : ℕ} {delta rho epsilon failureBudget q : ℝ}
    (ht : t ≠ 0)
    (hfailureBudget : failureBudget =
      4 * (t : ℝ) * (t : ℝ) * Real.exp (-(3 * (t : ℝ) / 2)))
    (hledger :
      ((N + 1 : ℕ) : ℝ) ^ 2 *
          (initializationOuterFeatureMatrixFiberGaussianChordRelativeBandReferenceTailRankCharge
            t t delta (9 * rho * (t : ℝ)) +
          8 * Real.exp (-epsilon ^ 2 /
            (2 * (target.centeredTargetL2BasisRepresentativeEnvelope ^ 4 / (t : ℝ))))) +
        2 * (t : ℝ) * (t : ℝ) * Real.exp (-(3 * (t : ℝ) / 2)) < q) :
    target.targetBasisTestPopulationReferenceRelativeBandHiddenEnergyFailure
      t t N delta (9 * rho * (t : ℝ)) epsilon failureBudget < q := by
  have hgrid_one : 1 ≤ ((N + 1 : ℕ) : ℝ) ^ 2 := by
    have hsuccessor : (1 : ℕ) ≤ N + 1 := Nat.succ_le_succ (Nat.zero_le N)
    have hsuccessorReal : (1 : ℝ) ≤ ((N + 1 : ℕ) : ℝ) := by
      exact_mod_cast hsuccessor
    nlinarith [sq_nonneg (((N + 1 : ℕ) : ℝ) - 1)]
  have hcenter_nonneg : 0 ≤
      8 * Real.exp (-epsilon ^ 2 /
        (2 * (target.centeredTargetL2BasisRepresentativeEnvelope ^ 4 / (t : ℝ)))) := by
    positivity
  have hcenter_le :
      8 * Real.exp (-epsilon ^ 2 /
        (2 * (target.centeredTargetL2BasisRepresentativeEnvelope ^ 4 / (t : ℝ)))) ≤
      ((N + 1 : ℕ) : ℝ) ^ 2 *
        (8 * Real.exp (-epsilon ^ 2 /
          (2 * (target.centeredTargetL2BasisRepresentativeEnvelope ^ 4 / (t : ℝ))))) := by
    calc
      8 * Real.exp (-epsilon ^ 2 /
          (2 * (target.centeredTargetL2BasisRepresentativeEnvelope ^ 4 / (t : ℝ)))) =
        1 * (8 * Real.exp (-epsilon ^ 2 /
          (2 * (target.centeredTargetL2BasisRepresentativeEnvelope ^ 4 / (t : ℝ))))) := by ring
      _ ≤ ((N + 1 : ℕ) : ℝ) ^ 2 *
          (8 * Real.exp (-epsilon ^ 2 /
            (2 * (target.centeredTargetL2BasisRepresentativeEnvelope ^ 4 / (t : ℝ))))) := by
          gcongr
  have hvariance :
      (↑(∑ _k : Fin t, boundedIntervalSubgaussianVariance
        (-target.outerFeatureMatrixFiberTargetBasisTestGramEntryEnvelope t)
        (target.outerFeatureMatrixFiberTargetBasisTestGramEntryEnvelope t)) : ℝ) =
        target.centeredTargetL2BasisRepresentativeEnvelope ^ 4 / (t : ℝ) := by
    simpa only [NNReal.coe_sum] using targetBasisTestGramEntry_varianceSum_eq target ht
  unfold targetBasisTestPopulationReferenceRelativeBandHiddenEnergyFailure
  rw [hvariance, hfailureBudget]
  have hhalf :
      (4 * (t : ℝ) * (t : ℝ) * Real.exp (-(3 * (t : ℝ) / 2))) / 2 =
        2 * (t : ℝ) * (t : ℝ) * Real.exp (-(3 * (t : ℝ) / 2)) := by ring
  rw [hhalf]
  calc
    8 * Real.exp (-epsilon ^ 2 /
        (2 * (target.centeredTargetL2BasisRepresentativeEnvelope ^ 4 / (t : ℝ)))) +
        (((N + 1 : ℕ) : ℝ) ^ 2 *
          initializationOuterFeatureMatrixFiberGaussianChordRelativeBandReferenceTailRankCharge
            t t delta (9 * rho * (t : ℝ)) +
          2 * (t : ℝ) * (t : ℝ) * Real.exp (-(3 * (t : ℝ) / 2))) ≤
        ((N + 1 : ℕ) : ℝ) ^ 2 *
          (8 * Real.exp (-epsilon ^ 2 /
            (2 * (target.centeredTargetL2BasisRepresentativeEnvelope ^ 4 / (t : ℝ)))) +
          initializationOuterFeatureMatrixFiberGaussianChordRelativeBandReferenceTailRankCharge
            t t delta (9 * rho * (t : ℝ))) +
          2 * (t : ℝ) * (t : ℝ) * Real.exp (-(3 * (t : ℝ) / 2)) := by
          nlinarith
    _ = ((N + 1 : ℕ) : ℝ) ^ 2 *
          (initializationOuterFeatureMatrixFiberGaussianChordRelativeBandReferenceTailRankCharge
            t t delta (9 * rho * (t : ℝ)) +
          8 * Real.exp (-epsilon ^ 2 /
            (2 * (target.centeredTargetL2BasisRepresentativeEnvelope ^ 4 / (t : ℝ))))) +
          2 * (t : ℝ) * (t : ℝ) * Real.exp (-(3 * (t : ℝ) / 2)) := by ring
    _ < q := hledger

end RealTrigPolynomial

end

end MMNNTrain
