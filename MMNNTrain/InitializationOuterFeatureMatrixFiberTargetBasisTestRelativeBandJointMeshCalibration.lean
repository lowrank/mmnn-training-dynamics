import MMNNTrain.InitializationOuterFeatureMatrixFiberGaussianChordRelativeBandJointTailCalibration
import MMNNTrain.InitializationOuterFeatureMatrixFiberTargetBasisTestRelativeBandHiddenEnergyMeshChoice

/-!
Joint pre-grid calibration for the two-target relative-band tail.
-/

namespace MMNNTrain

open MeasureTheory ProbabilityTheory Set

noncomputable section

namespace RealTrigPolynomial

/-- One common choice calibrates the two-target mesh budget, the unmeshed
rank charge, and the centered target-test charge.  The grid-square multiple
of the rank charge is intentionally left as a later compatibility problem. -/
theorem exists_targetBasisTestRelativeBand_joint_mesh_calibration
    (target : RealTrigPolynomial) {meshBudget rankBudget centeredBudget epsilon : ℝ}
    (hmeshBudget : 0 < meshBudget) (hrankBudget : 0 < rankBudget)
    (hcenteredBudget : 0 < centeredBudget) (hepsilon : 0 < epsilon) :
    ∃ n r N : ℕ, 5 ≤ n ∧ 0 < r ∧ 0 < N ∧ ∃ delta eta failureBudget : ℝ,
      0 < delta ∧ delta < 1 ∧ 2 / (9 * (r : ℝ) + 2) ≤ delta ∧ 0 ≤ eta ∧
      0 < failureBudget ∧ failureBudget ≤ 4 * (n : ℝ) * (r : ℝ) ∧
      target.centeredTargetL2BasisRepresentativeEnvelope ^ 2 *
        (initializationOuterFeatureMatrixFiberGaussianChordRelativeBandProfileMeshDeviation
            n delta eta +
          initializationOuterFeatureMatrixFiberGaussianChordReferenceAbsTailMeshExcess
            n r N (initializationAllHiddenWeightRowEnergyThreshold n r failureBudget)) ≤
          meshBudget ∧
      initializationOuterFeatureMatrixFiberGaussianChordRelativeBandReferenceTailRankCharge
        n r delta eta < rankBudget ∧
      8 * Real.exp (-epsilon ^ 2 /
        (2 * (target.centeredTargetL2BasisRepresentativeEnvelope ^ 4 / (n : ℝ)))) <
        centeredBudget := by
  let C := target.centeredTargetL2BasisRepresentativeEnvelope
  have hC : 0 < C := by
    dsimp only [C]
    exact target.centeredTargetL2BasisRepresentativeEnvelope_pos
  let profileBudget : ℝ := meshBudget / (2 * C ^ 2)
  have hprofileBudget : 0 < profileBudget := by
    dsimp only [profileBudget]
    positivity
  obtain ⟨n, r, hn, hr, delta, eta, hdelta, hdelta_lt_one, hdelta_rank, heta,
    hprofile, hrank, hcentered⟩ :=
    exists_relativeBandReferenceTail_joint_tail_calibration target hprofileBudget
      hrankBudget hcenteredBudget hepsilon
  have hnne : n ≠ 0 := Nat.ne_of_gt (lt_of_lt_of_le (by norm_num) hn)
  have hslack : C ^ 2 *
      initializationOuterFeatureMatrixFiberGaussianChordRelativeBandProfileMeshDeviation
        n delta eta < meshBudget := by
    calc
      C ^ 2 * initializationOuterFeatureMatrixFiberGaussianChordRelativeBandProfileMeshDeviation
          n delta eta < C ^ 2 * profileBudget := by gcongr
      _ = meshBudget / 2 := by
        dsimp only [profileBudget]
        field_simp [hC.ne']
      _ < meshBudget := by linarith
  obtain ⟨N, failureBudget, hN, hfailureBudget, hfailureBudget_le, hmesh⟩ :=
    exists_targetBasisTestRelativeBand_hiddenEnergy_meshBudget
      target hnne hr delta eta meshBudget (by simpa only [C] using hslack)
  refine ⟨n, r, N, hn, hr, hN, delta, eta, failureBudget, hdelta, hdelta_lt_one,
    hdelta_rank, heta, hfailureBudget, hfailureBudget_le, hmesh, hrank, ?_⟩
  simpa only [C] using hcentered

end RealTrigPolynomial

end

end MMNNTrain
