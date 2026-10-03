import MMNNTrain.Initialization.Covariance.InitializationNearIdentityFiveReferenceTailParameters
import
  MMNNTrain.Initialization.Covariance.InitializationOuterFeatureMatrixFiberGaussianChordRelativeBandHiddenEnergyCalibration

/-!
Selection of the compactified mesh after calibrating the all-hidden-row
energy tail.  Determinant stability remains an input through its positive
entrywise slack; this module only removes the auxiliary cutoff and mesh budget.
-/

namespace MMNNTrain

open MeasureTheory

noncomputable section

theorem initializationAllHiddenWeightRowEnergyThreshold_eq_of_charge
    (n r : ℕ) (hn : n ≠ 0) (hr : r ≠ 0) (tau : ℝ) :
    initializationAllHiddenWeightRowEnergyThreshold n r
        (4 * (n : ℝ) * (r : ℝ) * Real.exp (-(3 * tau / 2))) = tau := by
  unfold initializationAllHiddenWeightRowEnergyThreshold
    initializationAllOuterWeightRowEnergyThreshold
  have hnReal : (n : ℝ) ≠ 0 := by exact_mod_cast hn
  have hrReal : (r : ℝ) ≠ 0 := by exact_mod_cast hr
  have hratio : 4 * (n : ℝ) * (r : ℝ) /
      (4 * (n : ℝ) * (r : ℝ) * Real.exp (-(3 * tau / 2))) =
        Real.exp (3 * tau / 2) := by
    rw [Real.exp_neg]
    field_simp [hnReal, hrReal, Real.exp_ne_zero]
  rw [hratio, Real.log_exp]
  ring

theorem exists_initializationAllHiddenWeight_calibrated_meshExcess_lt
    {n r : ℕ} (hn : n ≠ 0) (hr : r ≠ 0) {a : ℝ} (ha : 0 < a) :
    ∃ N : ℕ, ∃ failureBudget : ℝ, 0 < N ∧ 0 < failureBudget ∧
      failureBudget ≤ 4 * (n : ℝ) * (r : ℝ) ∧
      initializationOuterFeatureMatrixFiberGaussianChordReferenceAbsTailMeshExcess
        n r N (initializationAllHiddenWeightRowEnergyThreshold n r failureBudget) < a := by
  have hnPos : 0 < n := Nat.pos_of_ne_zero hn
  have hrPos : 0 < r := Nat.pos_of_ne_zero hr
  obtain ⟨N, tau, hN, htau, hmesh⟩ :=
    exists_initializationOuterFeatureMatrixFiberGaussianChordReferenceAbsTail_meshExcess_lt
      hnPos hrPos ha
  let failureBudget : ℝ :=
    4 * (n : ℝ) * (r : ℝ) * Real.exp (-(3 * tau / 2))
  have hthreshold : initializationAllHiddenWeightRowEnergyThreshold n r failureBudget = tau := by
    dsimp only [failureBudget]
    exact initializationAllHiddenWeightRowEnergyThreshold_eq_of_charge n r hn hr tau
  refine ⟨N, failureBudget, hN, ?_, ?_, ?_⟩
  · dsimp only [failureBudget]
    positivity
  · have htail : Real.exp (-(3 * tau / 2)) ≤ 1 := by
      rw [← Real.exp_zero]
      exact Real.exp_le_exp.mpr (by linarith)
    calc
      failureBudget ≤ 4 * (n : ℝ) * (r : ℝ) * 1 := by
        dsimp only [failureBudget]
        exact mul_le_mul_of_nonneg_left htail (by positivity)
      _ = 4 * (n : ℝ) * (r : ℝ) := by ring
  · rw [hthreshold]
    exact hmesh

theorem exists_relativeBandReferenceTail_hiddenEnergyCalibrated_meshBudget
    {n r : ℕ} (hn : n ≠ 0) (hr : 0 < r) (deviation : ℝ)
    (rho : Matrix (Fin 5) (Fin 5) ℝ)
    (hslack : ∀ i j : Fin 5, (n : ℝ) * 4 * deviation < rho i j) :
    ∃ N : ℕ, ∃ failureBudget : ℝ, 0 < N ∧ 0 < failureBudget ∧
      failureBudget ≤ 4 * (n : ℝ) * (r : ℝ) ∧
      ∀ i j : Fin 5,
        (n : ℝ) * 4 *
            (deviation +
              initializationOuterFeatureMatrixFiberGaussianChordReferenceAbsTailMeshExcess
                n r N (initializationAllHiddenWeightRowEnergyThreshold n r failureBudget)) <
          rho i j := by
  have hnReal : 0 < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
  have hscale : 0 < (n : ℝ) * 4 := by positivity
  let margin : Fin 5 × Fin 5 → ℝ := fun p ↦ rho p.1 p.2 / ((n : ℝ) * 4) - deviation
  have hmargin : ∀ p, 0 < margin p := by
    rintro ⟨i, j⟩
    dsimp only [margin]
    apply sub_pos.mpr
    apply (lt_div_iff₀ hscale).mpr
    simpa only [mul_assoc, mul_comm, mul_left_comm] using hslack i j
  obtain ⟨a, ha, ha_margin⟩ := exists_pos_lt_all_finite margin hmargin
  obtain ⟨N, failureBudget, hN, hfailureBudget, hfailureBudget_le, hmesh⟩ :=
    exists_initializationAllHiddenWeight_calibrated_meshExcess_lt hn (Nat.ne_of_gt hr) ha
  refine ⟨N, failureBudget, hN, hfailureBudget, hfailureBudget_le, ?_⟩
  intro i j
  have hsum : deviation +
      initializationOuterFeatureMatrixFiberGaussianChordReferenceAbsTailMeshExcess
        n r N (initializationAllHiddenWeightRowEnergyThreshold n r failureBudget) <
      rho i j / ((n : ℝ) * 4) := by
    calc
      deviation +
          initializationOuterFeatureMatrixFiberGaussianChordReferenceAbsTailMeshExcess
            n r N (initializationAllHiddenWeightRowEnergyThreshold n r failureBudget) <
          deviation + a := by gcongr
      _ < deviation + (rho i j / ((n : ℝ) * 4) - deviation) := by
        gcongr
        exact ha_margin (i, j)
      _ = rho i j / ((n : ℝ) * 4) := by ring
  calc
    (n : ℝ) * 4 *
        (deviation +
          initializationOuterFeatureMatrixFiberGaussianChordReferenceAbsTailMeshExcess
            n r N (initializationAllHiddenWeightRowEnergyThreshold n r failureBudget)) <
        (n : ℝ) * 4 * (rho i j / ((n : ℝ) * 4)) :=
      mul_lt_mul_of_pos_left hsum hscale
    _ = rho i j := by field_simp

theorem exists_relativeBandReferenceTail_fiveGramMargin_hiddenEnergyCalibrated_meshBudget
    {n r : ℕ} (k : Fin n) (hn : n ≠ 0) (hr : 0 < r)
    (delta eta : ℝ) (hdelta : 0 ≤ delta) (hdelta_lt_one : delta < 1)
    (hdelta_rank : 2 / (9 * (r : ℝ) + 2) ≤ delta) (heta : 0 ≤ eta)
    (rho : Matrix (Fin 5) (Fin 5) ℝ)
    (hstable : ∀ B : Matrix (Fin 5) (Fin 5) ℝ,
      finiteFiveMatrixEntrywiseClose
        (initializationOuterFeatureMatrixFiberFivePopulationReference n r) B rho →
        (initializationOuterFeatureMatrixFiberFivePopulationReference n r).det / 2 ≤ B.det)
    (hslack : ∀ i j : Fin 5, (n : ℝ) * 4 *
      initializationOuterFeatureMatrixFiberGaussianChordRelativeBandProfileMeshDeviation
        n delta eta < rho i j)
    {epsilon : ℝ} (hepsilon : 0 ≤ epsilon) :
    ∃ N : ℕ, ∃ failureBudget : ℝ, 0 < N ∧ 0 < failureBudget ∧
      failureBudget ≤ 4 * (n : ℝ) * (r : ℝ) ∧
      (initializationProbabilitySpace n r :
        Measure (InitializationCoordinate n r → ℝ)).real
        (finiteFiveGramQuadraticMarginBadEvent
          (initializationOuterFeatureMatrixFiberFiveNormalizedRowGramMatrix (n := n) (r := r))
          (((initializationOuterFeatureMatrixFiberFivePopulationReference n r).det / 2) /
            (5 * (n : ℝ)) ^ 4) epsilon) ≤
        50 * Real.exp (-epsilon ^ 2 /
          (2 * ∑ _k : Fin n, boundedIntervalSubgaussianVariance (-1) 1)) +
          (((N + 1 : ℕ) : ℝ) ^ 2 *
            initializationOuterFeatureMatrixFiberGaussianChordRelativeBandReferenceTailRankCharge
              n r delta eta + failureBudget / 2) := by
  obtain ⟨N, failureBudget, hN, hfailureBudget, hfailureBudget_le, hbudget⟩ :=
    exists_relativeBandReferenceTail_hiddenEnergyCalibrated_meshBudget hn hr
      (initializationOuterFeatureMatrixFiberGaussianChordRelativeBandProfileMeshDeviation
        n delta eta) rho hslack
  refine ⟨N, failureBudget, hN, hfailureBudget, hfailureBudget_le, ?_⟩
  exact relativeBandReferenceTail_fiveGramMargin_hiddenEnergyCalibrated
    k hn hr hN delta eta failureBudget hdelta hdelta_lt_one hdelta_rank heta
    hfailureBudget hfailureBudget_le rho hstable hbudget hepsilon

end

end MMNNTrain
