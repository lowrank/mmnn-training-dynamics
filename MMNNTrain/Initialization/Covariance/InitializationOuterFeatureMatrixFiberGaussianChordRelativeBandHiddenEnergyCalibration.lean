import MMNNTrain.Initialization.Fields.Uniform.InitializationHiddenWeightRowEnergyTailCalibration
import MMNNTrain.Initialization.Covariance.InitializationOuterFeatureMatrixFiberGaussianChordRelativeBandRadiusEnvelopeMesh

/-!
Calibrating the all-hidden-row energy term in the compactified relative-band
Gaussian-chord tail.  This eliminates `tau` from the finite probability ledger;
the mesh resolution and determinant-stability budget remain explicit.
-/

namespace MMNNTrain

open MeasureTheory

noncomputable section

theorem relativeBandReferenceTail_compactified_hiddenEnergyCalibrated
    {n r N : ℕ} (k : Fin n) (hn : n ≠ 0) (hr : 0 < r) (hN : 0 < N)
    (delta eta failureBudget : ℝ) (hdelta : 0 ≤ delta) (hdelta_lt_one : delta < 1)
    (hdelta_rank : 2 / (9 * (r : ℝ) + 2) ≤ delta) (heta : 0 ≤ eta)
    (hfailureBudget : 0 < failureBudget)
    (hfailureBudget_le : failureBudget ≤ 4 * (n : ℝ) * (r : ℝ)) :
    (initializationProbabilitySpace n r :
      Measure (InitializationCoordinate n r → ℝ)).real
      (initializationOuterFeatureMatrixFiberGaussianChordReferenceAbsTailCompactifiedEvent
        n r N
          (initializationOuterFeatureMatrixFiberGaussianChordRelativeBandProfileMeshDeviation
            n delta eta)
          (initializationAllHiddenWeightRowEnergyThreshold n r failureBudget)) ≤
      ((N + 1 : ℕ) : ℝ) ^ 2 *
          initializationOuterFeatureMatrixFiberGaussianChordRelativeBandReferenceTailRankCharge
            n r delta eta +
        failureBudget / 2 := by
  have hrne : r ≠ 0 := Nat.ne_of_gt hr
  have htau : 0 ≤ initializationAllHiddenWeightRowEnergyThreshold n r failureBudget :=
    initializationAllHiddenWeight_rowEnergyThreshold_nonneg
      n r hn hrne hfailureBudget hfailureBudget_le
  calc
    _ ≤ ((N + 1 : ℕ) : ℝ) ^ 2 *
          initializationOuterFeatureMatrixFiberGaussianChordRelativeBandReferenceTailRankCharge
            n r delta eta +
        2 * (r : ℝ) * (n : ℝ) * Real.exp
          (-(3 * initializationAllHiddenWeightRowEnergyThreshold n r failureBudget / 2)) :=
      relativeBandReferenceTail_compactified_measureReal_le_of_profileRadiusEnvelope
        k hn hr hN delta eta _ hdelta hdelta_lt_one hdelta_rank heta htau
    _ = _ := by
      rw [initializationAllHiddenWeight_rowEnergyTail_charge_eq_half_failureBudget
        n r hn hrne hfailureBudget]

theorem relativeBandReferenceTail_fiveGramMargin_hiddenEnergyCalibrated
    {n r N : ℕ} (k : Fin n) (hn : n ≠ 0) (hr : 0 < r) (hN : 0 < N)
    (delta eta failureBudget : ℝ) (hdelta : 0 ≤ delta) (hdelta_lt_one : delta < 1)
    (hdelta_rank : 2 / (9 * (r : ℝ) + 2) ≤ delta) (heta : 0 ≤ eta)
    (hfailureBudget : 0 < failureBudget)
    (hfailureBudget_le : failureBudget ≤ 4 * (n : ℝ) * (r : ℝ))
    (rho : Matrix (Fin 5) (Fin 5) ℝ)
    (hstable : ∀ B : Matrix (Fin 5) (Fin 5) ℝ,
      finiteFiveMatrixEntrywiseClose
        (initializationOuterFeatureMatrixFiberFivePopulationReference n r) B rho →
        (initializationOuterFeatureMatrixFiberFivePopulationReference n r).det / 2 ≤ B.det)
    (hbudget : ∀ i j : Fin 5,
      (n : ℝ) * 4 *
          (initializationOuterFeatureMatrixFiberGaussianChordRelativeBandProfileMeshDeviation
              n delta eta +
            initializationOuterFeatureMatrixFiberGaussianChordReferenceAbsTailMeshExcess
              n r N (initializationAllHiddenWeightRowEnergyThreshold n r failureBudget)) <
        rho i j)
    {epsilon : ℝ} (hepsilon : 0 ≤ epsilon) :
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
  have hrne : r ≠ 0 := Nat.ne_of_gt hr
  have htau : 0 ≤ initializationAllHiddenWeightRowEnergyThreshold n r failureBudget :=
    initializationAllHiddenWeight_rowEnergyThreshold_nonneg
      n r hn hrne hfailureBudget hfailureBudget_le
  calc
    _ ≤ 50 * Real.exp (-epsilon ^ 2 /
          (2 * ∑ _k : Fin n, boundedIntervalSubgaussianVariance (-1) 1)) +
        (((N + 1 : ℕ) : ℝ) ^ 2 *
          initializationOuterFeatureMatrixFiberGaussianChordRelativeBandReferenceTailRankCharge
            n r delta eta +
          2 * (r : ℝ) * (n : ℝ) * Real.exp
            (-(3 * initializationAllHiddenWeightRowEnergyThreshold n r failureBudget / 2))) :=
      relativeBandReferenceTail_fiveGramMargin_measureReal_le_of_profileRadiusEnvelope
        k hn hr hN delta eta _ hdelta hdelta_lt_one hdelta_rank heta htau rho hstable hbudget
        hepsilon
    _ = _ := by
      rw [initializationAllHiddenWeight_rowEnergyTail_charge_eq_half_failureBudget
        n r hn hrne hfailureBudget]

end

end MMNNTrain
