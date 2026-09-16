import MMNNTrain.InitializationTrigonometricFiveRelativeBandPositiveCalibration

/-!
The relative-band residual shell with its positive determinant and covariance
scales selected from the normalized five-test determinant.
-/

namespace MMNNTrain

open MeasureTheory
open scoped ENNReal Real

noncomputable section

namespace RealTrigPolynomial

/-- At every admissible width and rank, the relative-band residual ledger has
its determinant margin and covariance scale selected constructively. -/
theorem exists_pos_initializationFullEntryResidualL2LowerShellEvent_measure_lower_relativeBand
    (target : RealTrigPolynomial) (m s : ℕ) (B A W H residualFloor : ℝ)
    (hB : 0 ≤ B) (hA : 0 ≤ A) (hW : 0 ≤ W) (hH : 0 ≤ H)
    (k : Fin (5 + m)) (delta eta : ℝ) (hdelta : 0 ≤ delta) (hdelta_lt_one : delta < 1)
    (hdelta_rank : 2 / (9 * ((1 + s : ℕ) : ℝ) + 2) ≤ delta) (heta : 0 ≤ eta)
    (rho : Matrix (Fin 5) (Fin 5) ℝ)
    (hstable : ∀ C : Matrix (Fin 5) (Fin 5) ℝ,
      finiteFiveMatrixEntrywiseClose
        (initializationOuterFeatureMatrixFiberFivePopulationReference (5 + m) (1 + s)) C rho →
        (initializationOuterFeatureMatrixFiberFivePopulationReference (5 + m) (1 + s)).det / 2 ≤
          C.det)
    (hslack : ∀ i j : Fin 5, ((5 + m : ℕ) : ℝ) * 4 *
      initializationOuterFeatureMatrixFiberGaussianChordRelativeBandProfileMeshDeviation
        (5 + m) delta eta < rho i j) :
    ∃ d epsilon sigma : ℝ, ∃ N : ℕ, ∃ failureBudget : ℝ,
      0 < d ∧ epsilon = ((5 + m : ℕ) : ℝ) * d / 12500 ∧ 0 < sigma ∧
      0 < N ∧ 0 < failureBudget ∧
      failureBudget ≤ 4 * ((5 + m : ℕ) : ℝ) * ((1 + s : ℕ) : ℝ) ∧
      1 - (fullEntryGaussianFailureBudget (5 + m) (1 + s) B A W H +
        (50 * Real.exp (-epsilon ^ 2 /
          (2 * ∑ _j : Fin (5 + m), boundedIntervalSubgaussianVariance (-1) 1)) +
          (((N + 1 : ℕ) : ℝ) ^ 2 *
            initializationOuterFeatureMatrixFiberGaussianChordRelativeBandReferenceTailRankCharge
              (5 + m) (1 + s) delta eta + failureBudget / 2)) +
        ((ENNReal.ofReal ((√(2 * Real.pi) * sigma)⁻¹) *
          ENNReal.ofReal (2 * residualFloor)) ^ 5).toReal) ≤
        (initializationProbabilitySpace (5 + m) (1 + s) :
          Measure (InitializationCoordinate (5 + m) (1 + s) → ℝ)).real
          (initializationFullEntryResidualL2LowerShellEvent target B A W H residualFloor) := by
  obtain ⟨d, sigma, hd, hmargin, hfloor, hsigma, hsigma_lower⟩ :=
    exists_pos_relativeBandTrigonometricFiveRowGramMargin_and_sigma m s
  let epsilon : ℝ := ((5 + m : ℕ) : ℝ) * d / 12500
  have hepsilon : 0 ≤ epsilon := by
    dsimp only [epsilon]
    exact div_nonneg (mul_nonneg (Nat.cast_nonneg _) hd.le) (by norm_num)
  obtain ⟨N, failureBudget, hN, hfailureBudget, hfailureBudget_le, hmeasure⟩ :=
    exists_initializationFullEntryResidualL2LowerShellEvent_measure_lower_relativeBand
      target B A W H hB hA hW hH k (by omega) (by omega) delta eta hdelta hdelta_lt_one
      hdelta_rank heta rho hstable hslack hepsilon (by simpa only [epsilon] using hmargin)
      hsigma (by simpa only [epsilon] using hsigma_lower)
  refine ⟨d, epsilon, sigma, N, failureBudget, hd, rfl, hsigma, hN, hfailureBudget,
    hfailureBudget_le, ?_⟩
  simpa only [epsilon] using hmeasure

end RealTrigPolynomial

end

end MMNNTrain
