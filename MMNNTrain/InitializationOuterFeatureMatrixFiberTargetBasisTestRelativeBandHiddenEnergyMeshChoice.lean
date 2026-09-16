import MMNNTrain.InitializationOuterFeatureMatrixFiberTargetBasisTestRelativeReferenceTail
import MMNNTrain.InitializationOuterFeatureMatrixFiberGaussianChordRelativeBandHiddenEnergyMeshChoice

/-!
Selecting the hidden-row energy cutoff for the two-target relative-band mesh budget.
-/

namespace MMNNTrain

open MeasureTheory Set

noncomputable section

namespace RealTrigPolynomial

/-- Strict slack for the profile part of the two-target mesh budget lets the
calibrated hidden-row cutoff discharge the remaining absolute-tail mesh term. -/
theorem exists_targetBasisTestRelativeBand_hiddenEnergy_meshBudget
    {n r : ℕ} (target : RealTrigPolynomial) (hn : n ≠ 0) (hr : 0 < r)
    (delta eta rho : ℝ)
    (hslack : target.centeredTargetL2BasisRepresentativeEnvelope ^ 2 *
      initializationOuterFeatureMatrixFiberGaussianChordRelativeBandProfileMeshDeviation
        n delta eta < rho) :
    ∃ N : ℕ, ∃ failureBudget : ℝ, 0 < N ∧ 0 < failureBudget ∧
      failureBudget ≤ 4 * (n : ℝ) * (r : ℝ) ∧
      target.centeredTargetL2BasisRepresentativeEnvelope ^ 2 *
        (initializationOuterFeatureMatrixFiberGaussianChordRelativeBandProfileMeshDeviation
            n delta eta +
          initializationOuterFeatureMatrixFiberGaussianChordReferenceAbsTailMeshExcess
            n r N (initializationAllHiddenWeightRowEnergyThreshold n r failureBudget)) ≤ rho := by
  by_cases hzero : target.centeredTargetL2BasisRepresentativeEnvelope ^ 2 = 0
  · obtain ⟨N, failureBudget, hN, hfailureBudget, hfailureBudget_le, _⟩ :=
      exists_initializationAllHiddenWeight_calibrated_meshExcess_lt
        hn (Nat.ne_of_gt hr) (by norm_num : (0 : ℝ) < 1)
    refine ⟨N, failureBudget, hN, hfailureBudget, hfailureBudget_le, ?_⟩
    simpa only [hzero, zero_mul] using hslack.le
  · have hscale : 0 < target.centeredTargetL2BasisRepresentativeEnvelope ^ 2 :=
      lt_of_le_of_ne (sq_nonneg _) (Ne.symm hzero)
    let a : ℝ := (rho - target.centeredTargetL2BasisRepresentativeEnvelope ^ 2 *
      initializationOuterFeatureMatrixFiberGaussianChordRelativeBandProfileMeshDeviation
        n delta eta) / target.centeredTargetL2BasisRepresentativeEnvelope ^ 2
    have ha : 0 < a := by
      dsimp only [a]
      exact div_pos (sub_pos.mpr hslack) hscale
    obtain ⟨N, failureBudget, hN, hfailureBudget, hfailureBudget_le, hmesh⟩ :=
      exists_initializationAllHiddenWeight_calibrated_meshExcess_lt
        hn (Nat.ne_of_gt hr) ha
    refine ⟨N, failureBudget, hN, hfailureBudget, hfailureBudget_le, ?_⟩
    have hscaled : target.centeredTargetL2BasisRepresentativeEnvelope ^ 2 *
        initializationOuterFeatureMatrixFiberGaussianChordReferenceAbsTailMeshExcess
          n r N (initializationAllHiddenWeightRowEnergyThreshold n r failureBudget) <
        target.centeredTargetL2BasisRepresentativeEnvelope ^ 2 * a :=
      mul_lt_mul_of_pos_left hmesh hscale
    have henvelope : target.centeredTargetL2BasisRepresentativeEnvelope ≠ 0 := by
      intro h
      apply hzero
      rw [h]
      norm_num
    have haeq : target.centeredTargetL2BasisRepresentativeEnvelope ^ 2 * a =
        rho - target.centeredTargetL2BasisRepresentativeEnvelope ^ 2 *
          initializationOuterFeatureMatrixFiberGaussianChordRelativeBandProfileMeshDeviation
            n delta eta := by
      dsimp only [a]
      field_simp [henvelope]
    apply le_of_lt
    calc
      target.centeredTargetL2BasisRepresentativeEnvelope ^ 2 *
          (initializationOuterFeatureMatrixFiberGaussianChordRelativeBandProfileMeshDeviation
              n delta eta +
            initializationOuterFeatureMatrixFiberGaussianChordReferenceAbsTailMeshExcess
              n r N (initializationAllHiddenWeightRowEnergyThreshold n r failureBudget)) =
          target.centeredTargetL2BasisRepresentativeEnvelope ^ 2 *
            initializationOuterFeatureMatrixFiberGaussianChordRelativeBandProfileMeshDeviation
              n delta eta +
            target.centeredTargetL2BasisRepresentativeEnvelope ^ 2 *
              initializationOuterFeatureMatrixFiberGaussianChordReferenceAbsTailMeshExcess
                n r N (initializationAllHiddenWeightRowEnergyThreshold n r failureBudget) := by ring
      _ < target.centeredTargetL2BasisRepresentativeEnvelope ^ 2 *
            initializationOuterFeatureMatrixFiberGaussianChordRelativeBandProfileMeshDeviation
              n delta eta + target.centeredTargetL2BasisRepresentativeEnvelope ^ 2 * a := by
            gcongr
      _ = rho := by
        rw [haeq]
        ring

end RealTrigPolynomial

end

end MMNNTrain
