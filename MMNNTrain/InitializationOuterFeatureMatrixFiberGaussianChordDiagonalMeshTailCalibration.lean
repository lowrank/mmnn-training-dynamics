import MMNNTrain.InitializationOuterFeatureMatrixFiberGaussianChordDiagonalMeshTailEventually

/-!
One diagonal selection simultaneously supplies the deterministic mesh budget
and the literal Cauchy-facing relative-band failure bound.
-/

namespace MMNNTrain

open Filter Topology

noncomputable section

namespace RealTrigPolynomial

/-- The eventual diagonal mesh calibration may be selected beyond any
prescribed width. -/
theorem exists_diagonalGaussianChord_mesh_actualRelativeBandCalibration
    (target : RealTrigPolynomial) (minWidth : ℕ) {rho epsilon q : ℝ} (hrho : 0 < rho)
    (hepsilon : 0 < epsilon) (hq : 0 < q) :
    ∃ t N : ℕ, ∃ delta eta failureBudget : ℝ, 5 ≤ t ∧ minWidth ≤ t ∧ 0 < N ∧
      0 < delta ∧ delta < 1 ∧ 2 / (9 * (t : ℝ) + 2) ≤ delta ∧ 0 ≤ eta ∧
      0 < failureBudget ∧ failureBudget ≤ 4 * (t : ℝ) * (t : ℝ) ∧
      initializationAllHiddenWeightRowEnergyThreshold t t failureBudget = (t : ℝ) ∧
      target.centeredTargetL2BasisRepresentativeEnvelope ^ 2 *
        (initializationOuterFeatureMatrixFiberGaussianChordRelativeBandProfileMeshDeviation
          t delta eta +
        initializationOuterFeatureMatrixFiberGaussianChordReferenceAbsTailMeshExcess t t N
          (initializationAllHiddenWeightRowEnergyThreshold t t failureBudget)) ≤ rho ∧
      target.targetBasisTestPopulationReferenceRelativeBandHiddenEnergyFailure
        t t N delta eta epsilon failureBudget < q := by
  obtain ⟨t, htmin, N, delta, eta, failureBudget, ht, hN, hdelta, hdelta_lt_one,
    hdelta_rank, heta, hfailureBudget, hfailureBudget_le, hthreshold, hbudget, hfailure⟩ :=
    ((eventually_ge_atTop (max 5 minWidth)).and
      (eventually_diagonalGaussianChord_mesh_actualRelativeBandCalibration
        target hrho hepsilon hq)).exists
  exact ⟨t, N, delta, eta, failureBudget, (Nat.le_max_left _ _).trans htmin,
    (Nat.le_max_right _ _).trans htmin, hN, hdelta, hdelta_lt_one, hdelta_rank, heta,
    hfailureBudget, hfailureBudget_le, hthreshold, hbudget, hfailure⟩

end RealTrigPolynomial

end

end MMNNTrain
