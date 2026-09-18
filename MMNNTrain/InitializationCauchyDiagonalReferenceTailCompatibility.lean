import MMNNTrain.InitializationCauchyDiagonalReferenceLimit
import MMNNTrain.InitializationOuterFeatureMatrixFiberGaussianChordDiagonalMeshTailEventually

/-!
The eventual strict diagonal reference and the diagonal relative-band tail
selection are made compatible by forcing the latter width beyond the former
eventuality threshold.
-/

namespace MMNNTrain

open Filter Topology

noncomputable section

namespace RealTrigPolynomial

/-- Positive centered target energy selects one diagonal width at which the
relative-band failure is small and both raw Cauchy PL scalar margins are
strictly positive. -/
theorem exists_diagonal_relativeBandData_and_rawPLMargins_of_centeredTargetL2Energy_pos
    (target : RealTrigPolynomial) (henergy : 0 < target.centeredTargetL2Energy)
    {q : ℝ} (hq : 0 < q) :
    ∃ t N : ℕ, ∃ delta eta failureBudget tolerance epsilon rho : ℝ,
      5 ≤ t ∧ 0 < N ∧ 0 < delta ∧ delta < 1 ∧
      2 / (9 * (t : ℝ) + 2) ≤ delta ∧ 0 ≤ eta ∧
      0 < failureBudget ∧ failureBudget ≤ 4 * (t : ℝ) * (t : ℝ) ∧
      target.centeredTargetL2BasisRepresentativeEnvelope ^ 2 *
        (initializationOuterFeatureMatrixFiberGaussianChordRelativeBandProfileMeshDeviation
            t delta eta +
          initializationOuterFeatureMatrixFiberGaussianChordReferenceAbsTailMeshExcess
            t t N (initializationAllHiddenWeightRowEnergyThreshold t t failureBudget)) ≤ rho ∧
      target.targetBasisTestPopulationReferenceRelativeBandHiddenEnergyFailure
        t t N delta eta epsilon failureBudget < q ∧
      0 < tolerance ∧ 0 < epsilon ∧ 0 < rho ∧
      0 < target.directTaylorActualReferenceDeterminantThreshold t t
        ((initializationOuterFeatureMatrixFiberTargetBasisTestPopulationReference
          target t t).det / 2) tolerance (epsilon + rho) ∧
      0 < target.directTaylorActualReferenceRawPLCoefficient t t
        ((initializationOuterFeatureMatrixFiberTargetBasisTestPopulationReference
          target t t).det / 2) tolerance (epsilon + rho) := by
  obtain ⟨tolerance, epsilon, rho, htolerance, hepsilon, hrho, heventual⟩ :=
    target.exists_pos_eventually_diagonal_rawPL_tolerances_of_centeredTargetL2Energy_pos
      henergy
  obtain ⟨minWidth, hminWidth⟩ := eventually_atTop.1 heventual
  obtain ⟨t, N, delta, eta, failureBudget, ht, htmin, hN, hdelta, hdelta_lt_one,
    hdelta_rank, heta, hfailureBudget, hfailureBudget_le, _hthreshold, hbudget, hfailure⟩ :=
    exists_diagonalGaussianChord_mesh_actualRelativeBandCalibration
      target minWidth hrho hepsilon hq
  have hmargin := hminWidth t htmin
  exact ⟨t, N, delta, eta, failureBudget, tolerance, epsilon, rho, ht, hN, hdelta,
    hdelta_lt_one, hdelta_rank, heta, hfailureBudget, hfailureBudget_le, hbudget, hfailure,
    htolerance, hepsilon, hrho, hmargin.1, hmargin.2⟩

/-- The diagonal Cauchy/reference selector can be synchronized with any
external eventual width requirement. -/
theorem exists_diagonal_relativeBandData_and_rawPLMargins_ge_of_centeredTargetL2Energy_pos
    (target : RealTrigPolynomial) (henergy : 0 < target.centeredTargetL2Energy)
    (minWidth : ℕ) {q : ℝ} (hq : 0 < q) :
    ∃ t N : ℕ, ∃ delta eta failureBudget tolerance epsilon rho : ℝ,
      5 ≤ t ∧ minWidth ≤ t ∧ 0 < N ∧ 0 < delta ∧ delta < 1 ∧
      2 / (9 * (t : ℝ) + 2) ≤ delta ∧ 0 ≤ eta ∧
      0 < failureBudget ∧ failureBudget ≤ 4 * (t : ℝ) * (t : ℝ) ∧
      target.centeredTargetL2BasisRepresentativeEnvelope ^ 2 *
        (initializationOuterFeatureMatrixFiberGaussianChordRelativeBandProfileMeshDeviation
            t delta eta +
          initializationOuterFeatureMatrixFiberGaussianChordReferenceAbsTailMeshExcess
            t t N (initializationAllHiddenWeightRowEnergyThreshold t t failureBudget)) ≤ rho ∧
      target.targetBasisTestPopulationReferenceRelativeBandHiddenEnergyFailure
        t t N delta eta epsilon failureBudget < q ∧
      0 < tolerance ∧ 0 < epsilon ∧ 0 < rho ∧
      0 < target.directTaylorActualReferenceDeterminantThreshold t t
        ((initializationOuterFeatureMatrixFiberTargetBasisTestPopulationReference
          target t t).det / 2) tolerance (epsilon + rho) ∧
      0 < target.directTaylorActualReferenceRawPLCoefficient t t
        ((initializationOuterFeatureMatrixFiberTargetBasisTestPopulationReference
          target t t).det / 2) tolerance (epsilon + rho) := by
  obtain ⟨tolerance, epsilon, rho, htolerance, hepsilon, hrho, heventual⟩ :=
    target.exists_pos_eventually_diagonal_rawPL_tolerances_of_centeredTargetL2Energy_pos
      henergy
  obtain ⟨referenceWidth, hreferenceWidth⟩ := eventually_atTop.1 heventual
  obtain ⟨t, N, delta, eta, failureBudget, ht, htmin, hN, hdelta, hdelta_lt_one,
    hdelta_rank, heta, hfailureBudget, hfailureBudget_le, _hthreshold, hbudget, hfailure⟩ :=
    exists_diagonalGaussianChord_mesh_actualRelativeBandCalibration
      target (max minWidth referenceWidth) hrho hepsilon hq
  have hmargin := hreferenceWidth t ((Nat.le_max_right _ _).trans htmin)
  exact ⟨t, N, delta, eta, failureBudget, tolerance, epsilon, rho,
    ht, (Nat.le_max_left _ _).trans htmin, hN, hdelta,
    hdelta_lt_one, hdelta_rank, heta, hfailureBudget, hfailureBudget_le, hbudget, hfailure,
    htolerance, hepsilon, hrho, hmargin.1, hmargin.2⟩

/-- An eventual relative-band tail at fixed positive tolerances combines with
the strict diagonal reference margin at the correct all-large-width quantifier
strength.  The tail premise is deliberately explicit: the earlier diagonal
mesh selector alone supplies arbitrarily large widths, not this conclusion. -/
theorem exists_rawPLTolerances_eventually_diagonal_relativeBandData_of_eventualTail
    (target : RealTrigPolynomial) (henergy : 0 < target.centeredTargetL2Energy)
    (minWidth : ℕ) {q : ℝ} (hq : 0 < q)
    (htail : ∀ epsilon rho : ℝ, 0 < epsilon → 0 < rho →
      ∀ᶠ t : ℕ in atTop, ∃ N : ℕ, ∃ delta eta failureBudget : ℝ,
        0 < N ∧ 0 < delta ∧ delta < 1 ∧ 2 / (9 * (t : ℝ) + 2) ≤ delta ∧
        0 ≤ eta ∧ 0 < failureBudget ∧ failureBudget ≤ 4 * (t : ℝ) * (t : ℝ) ∧
        target.centeredTargetL2BasisRepresentativeEnvelope ^ 2 *
          (initializationOuterFeatureMatrixFiberGaussianChordRelativeBandProfileMeshDeviation
              t delta eta +
            initializationOuterFeatureMatrixFiberGaussianChordReferenceAbsTailMeshExcess
              t t N (initializationAllHiddenWeightRowEnergyThreshold t t failureBudget)) ≤ rho ∧
        target.targetBasisTestPopulationReferenceRelativeBandHiddenEnergyFailure
          t t N delta eta epsilon failureBudget < q) :
    ∃ tolerance epsilon rho : ℝ, 0 < tolerance ∧ 0 < epsilon ∧ 0 < rho ∧
      ∀ᶠ t : ℕ in atTop, ∃ N : ℕ, ∃ delta eta failureBudget : ℝ,
        5 ≤ t ∧ minWidth ≤ t ∧ 0 < N ∧ 0 < delta ∧ delta < 1 ∧
        2 / (9 * (t : ℝ) + 2) ≤ delta ∧ 0 ≤ eta ∧
        0 < failureBudget ∧ failureBudget ≤ 4 * (t : ℝ) * (t : ℝ) ∧
        target.centeredTargetL2BasisRepresentativeEnvelope ^ 2 *
          (initializationOuterFeatureMatrixFiberGaussianChordRelativeBandProfileMeshDeviation
              t delta eta +
            initializationOuterFeatureMatrixFiberGaussianChordReferenceAbsTailMeshExcess
              t t N (initializationAllHiddenWeightRowEnergyThreshold t t failureBudget)) ≤ rho ∧
        target.targetBasisTestPopulationReferenceRelativeBandHiddenEnergyFailure
          t t N delta eta epsilon failureBudget < q ∧
        0 < target.directTaylorActualReferenceDeterminantThreshold t t
          ((initializationOuterFeatureMatrixFiberTargetBasisTestPopulationReference
            target t t).det / 2) tolerance (epsilon + rho) ∧
        0 < target.directTaylorActualReferenceRawPLCoefficient t t
          ((initializationOuterFeatureMatrixFiberTargetBasisTestPopulationReference
            target t t).det / 2) tolerance (epsilon + rho) := by
  obtain ⟨tolerance, epsilon, rho, htolerance, hepsilon, hrho, hmargins⟩ :=
    target.exists_pos_eventually_diagonal_rawPL_tolerances_of_centeredTargetL2Energy_pos
      henergy
  have htail' := htail epsilon rho hepsilon hrho
  refine ⟨tolerance, epsilon, rho, htolerance, hepsilon, hrho, ?_⟩
  filter_upwards [eventually_ge_atTop (max 5 minWidth), htail', hmargins]
    with t ht ⟨N, delta, eta, failureBudget, hN, hdelta, hdelta_lt_one, hdelta_rank,
      heta, hfailureBudget, hfailureBudget_le, hbudget, hfailure⟩ hmargins
  exact ⟨N, delta, eta, failureBudget, (Nat.le_max_left _ _).trans ht,
    (Nat.le_max_right _ _).trans ht, hN, hdelta, hdelta_lt_one, hdelta_rank, heta,
    hfailureBudget, hfailureBudget_le, hbudget, hfailure, hmargins.1, hmargins.2⟩

/-- The explicit diagonal mesh-tail estimates discharge the eventual-tail
premise in the preceding all-width Cauchy/reference handoff. -/
theorem exists_rawPLTolerances_eventually_diagonal_relativeBandData_of_centeredTargetL2Energy_pos
    (target : RealTrigPolynomial) (henergy : 0 < target.centeredTargetL2Energy)
    (minWidth : ℕ) {q : ℝ} (hq : 0 < q) :
    ∃ tolerance epsilon rho : ℝ, 0 < tolerance ∧ 0 < epsilon ∧ 0 < rho ∧
      ∀ᶠ t : ℕ in atTop, ∃ N : ℕ, ∃ delta eta failureBudget : ℝ,
        5 ≤ t ∧ minWidth ≤ t ∧ 0 < N ∧ 0 < delta ∧ delta < 1 ∧
        2 / (9 * (t : ℝ) + 2) ≤ delta ∧ 0 ≤ eta ∧
        0 < failureBudget ∧ failureBudget ≤ 4 * (t : ℝ) * (t : ℝ) ∧
        target.centeredTargetL2BasisRepresentativeEnvelope ^ 2 *
          (initializationOuterFeatureMatrixFiberGaussianChordRelativeBandProfileMeshDeviation
              t delta eta +
            initializationOuterFeatureMatrixFiberGaussianChordReferenceAbsTailMeshExcess
              t t N (initializationAllHiddenWeightRowEnergyThreshold t t failureBudget)) ≤ rho ∧
        target.targetBasisTestPopulationReferenceRelativeBandHiddenEnergyFailure
          t t N delta eta epsilon failureBudget < q ∧
        0 < target.directTaylorActualReferenceDeterminantThreshold t t
          ((initializationOuterFeatureMatrixFiberTargetBasisTestPopulationReference
            target t t).det / 2) tolerance (epsilon + rho) ∧
        0 < target.directTaylorActualReferenceRawPLCoefficient t t
          ((initializationOuterFeatureMatrixFiberTargetBasisTestPopulationReference
            target t t).det / 2) tolerance (epsilon + rho) := by
  apply target.exists_rawPLTolerances_eventually_diagonal_relativeBandData_of_eventualTail
    henergy minWidth hq
  intro epsilon rho hepsilon hrho
  filter_upwards [eventually_diagonalGaussianChord_mesh_actualRelativeBandCalibration
    target hrho hepsilon hq] with t ⟨N, delta, eta, failureBudget, _ht, hN, hdelta,
      hdelta_lt_one, hdelta_rank, heta, hfailureBudget, hfailureBudget_le, _hthreshold,
      hbudget, hfailure⟩
  exact ⟨N, delta, eta, failureBudget, hN, hdelta, hdelta_lt_one, hdelta_rank, heta,
    hfailureBudget, hfailureBudget_le, hbudget, hfailure⟩

end RealTrigPolynomial

end

end MMNNTrain
