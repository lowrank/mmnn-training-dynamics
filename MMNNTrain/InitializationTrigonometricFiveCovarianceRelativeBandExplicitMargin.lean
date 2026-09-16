import MMNNTrain.InitializationOuterFeatureMatrixFiberGaussianChordRelativeBandExplicitMargin
import MMNNTrain.InitializationTrigonometricFiveCovarianceRelativeBandProbability
import MMNNTrain.InitializationTrigonometricFiveRelativeBandPositiveCalibration

/-!
The explicit determinant-derived five-Gram margin feeds the full-entry
trigonometric covariance shell without a determinant-continuity hypothesis.
-/

namespace MMNNTrain

open MeasureTheory
open scoped ENNReal Real

noncomputable section

namespace RealTrigPolynomial

/-- The full-entry residual shell consumes the explicit determinant-derived
relative-band margin and needs no separate reference-stability premise. -/
theorem exists_initializationFullEntryResidualL2LowerShellEvent_measure_lower_explicitMargin
    (target : RealTrigPolynomial) {n r : ℕ} (B A W H : ℝ)
    (hB : 0 ≤ B) (hA : 0 ≤ A) (hW : 0 ≤ W) (hH : 0 ≤ H)
    (k : Fin n) (hn : n ≠ 0) (hr : 0 < r)
    (delta eta : ℝ) (hdelta : 0 ≤ delta) (hdelta_lt_one : delta < 1)
    (hdelta_rank : 2 / (9 * (r : ℝ) + 2) ≤ delta) (heta : 0 ≤ eta)
    {d epsilon sigma residualFloor : ℝ} (hd : 0 ≤ d)
    (hdet : d ≤ (initializationOuterFeatureMatrixFiberFivePopulationReference n r).det)
    (hslack : ∀ _ _ : Fin 5, (n : ℝ) * 4 *
      initializationOuterFeatureMatrixFiberGaussianChordRelativeBandProfileMeshDeviation
        n delta eta < relativeBandReferenceEntryRadius n d)
    (hepsilon : 0 ≤ epsilon)
    (hmargin : 0 ≤ relativeBandReferenceQuadraticMargin n d / 2 - 5 * epsilon)
    (hsigma : 0 < sigma)
    (hsigma_lower : sigma ^ 2 ≤
      ((relativeBandReferenceQuadraticMargin n d / 2 - 5 * epsilon) ^ 5 /
        (n : ℝ) ^ 5) / 1875) :
    ∃ N : ℕ, ∃ failureBudget : ℝ, 0 < N ∧ 0 < failureBudget ∧
      failureBudget ≤ 4 * (n : ℝ) * (r : ℝ) ∧
      1 - (fullEntryGaussianFailureBudget n r B A W H +
        (50 * Real.exp (-epsilon ^ 2 /
          (2 * ∑ _j : Fin n, boundedIntervalSubgaussianVariance (-1) 1)) +
          (((N + 1 : ℕ) : ℝ) ^ 2 *
            initializationOuterFeatureMatrixFiberGaussianChordRelativeBandReferenceTailRankCharge
              n r delta eta + failureBudget / 2)) +
        ((ENNReal.ofReal ((√(2 * Real.pi) * sigma)⁻¹) *
          ENNReal.ofReal (2 * residualFloor)) ^ 5).toReal) ≤
        (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).real
          (initializationFullEntryResidualL2LowerShellEvent target B A W H residualFloor) := by
  obtain ⟨N, failureBudget, hN, hfailureBudget, hfailureBudget_le, htail⟩ :=
    exists_relativeBandReferenceTail_fiveGramMargin_explicitMargin
      k hn hr delta eta hdelta hdelta_lt_one hdelta_rank heta hd hdet hslack hepsilon
  have hdetTail :
      ((initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).map
          (nonAmplitudeEnvironmentTuple n r)).real
        (sourceTrigonometricFiveOutputAnalysisRowGramDetEvent (n := n) (r := r)
          ((relativeBandReferenceQuadraticMargin n d / 2 - 5 * epsilon) ^ 5 /
            (n : ℝ) ^ 5))ᶜ ≤
        50 * Real.exp (-epsilon ^ 2 /
          (2 * ∑ _j : Fin n, boundedIntervalSubgaussianVariance (-1) 1)) +
          (((N + 1 : ℕ) : ℝ) ^ 2 *
            initializationOuterFeatureMatrixFiberGaussianChordRelativeBandReferenceTailRankCharge
              n r delta eta + failureBudget / 2) :=
    (sourceTrigonometricFiveRowGramDetEvent_compl_measureReal_le_finiteFiveGramMarginBad
      (gamma := relativeBandReferenceQuadraticMargin n d / 2) hn hmargin).trans htail
  refine ⟨N, failureBudget, hN, hfailureBudget, hfailureBudget_le, ?_⟩
  exact target.initialization_fullEntryResidualL2LowerShellEvent_measure_lower_of_trigonometricTail
    B A W H ((relativeBandReferenceQuadraticMargin n d / 2 - 5 * epsilon) ^ 5 /
      (n : ℝ) ^ 5) hB hA hW hH hn hsigma hsigma_lower hdetTail

/-- At every width at least five and every positive rank, the explicit-margin
residual shell selects its determinant, margin, and covariance scales. -/
theorem exists_pos_initializationFullEntryResidualL2LowerShellEvent_measure_lower_explicitMargin
    (target : RealTrigPolynomial) (m s : ℕ) (B A W H residualFloor : ℝ)
    (hB : 0 ≤ B) (hA : 0 ≤ A) (hW : 0 ≤ W) (hH : 0 ≤ H)
    (k : Fin (5 + m)) (delta eta : ℝ) (hdelta : 0 ≤ delta) (hdelta_lt_one : delta < 1)
    (hdelta_rank : 2 / (9 * ((1 + s : ℕ) : ℝ) + 2) ≤ delta) (heta : 0 ≤ eta)
    (hslack : ∀ _ _ : Fin 5, ((5 + m : ℕ) : ℝ) * 4 *
      initializationOuterFeatureMatrixFiberGaussianChordRelativeBandProfileMeshDeviation
        (5 + m) delta eta < relativeBandReferenceEntryRadius (5 + m)
          ((initializationOuterFeatureMatrixFiberFivePopulationReference
            (5 + m) (1 + s)).det / 2)) :
    ∃ d epsilon sigma : ℝ, ∃ N : ℕ, ∃ failureBudget : ℝ,
      0 < d ∧ epsilon = relativeBandReferenceQuadraticMargin (5 + m) d / 20 ∧ 0 < sigma ∧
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
  let D := (initializationOuterFeatureMatrixFiberFivePopulationReference (5 + m) (1 + s)).det
  have hD : 0 < D :=
    det_initializationOuterFeatureMatrixFiberFivePopulationReference_pos_nearIdentityFiveWidth m s
  let d : ℝ := D / 2
  have hd : 0 < d := by
    dsimp only [d]
    positivity
  have hdet : d ≤
      (initializationOuterFeatureMatrixFiberFivePopulationReference (5 + m) (1 + s)).det := by
    dsimp only [d, D]
    linarith
  let gamma : ℝ := relativeBandReferenceQuadraticMargin (5 + m) d / 2
  have hgamma : 0 < gamma := by
    dsimp only [gamma, relativeBandReferenceQuadraticMargin]
    positivity
  let epsilon : ℝ := gamma / 10
  have hepsilon : 0 ≤ epsilon := by
    dsimp only [epsilon]
    positivity
  have hmargin_eq : gamma - 5 * epsilon = gamma / 2 := by
    dsimp only [epsilon]
    ring
  have hmargin : 0 ≤ relativeBandReferenceQuadraticMargin (5 + m) d / 2 - 5 * epsilon := by
    change 0 ≤ gamma - 5 * epsilon
    rw [hmargin_eq]
    positivity
  let q : ℝ := (gamma - 5 * epsilon) ^ 5 / ((5 + m : ℕ) : ℝ) ^ 5 / 1875
  have hq : 0 < q := by
    dsimp only [q]
    rw [hmargin_eq]
    positivity
  let sigma : ℝ := Real.sqrt q / 2
  have hsigma : 0 < sigma := by
    dsimp only [sigma]
    positivity
  have hsigma_lower : sigma ^ 2 ≤
      ((relativeBandReferenceQuadraticMargin (5 + m) d / 2 - 5 * epsilon) ^ 5 /
        ((5 + m : ℕ) : ℝ) ^ 5) / 1875 := by
    change (Real.sqrt q / 2) ^ 2 ≤ q
    rw [div_pow, Real.sq_sqrt hq.le]
    nlinarith [hq.le]
  obtain ⟨N, failureBudget, hN, hfailureBudget, hfailureBudget_le, hmeasure⟩ :=
    exists_initializationFullEntryResidualL2LowerShellEvent_measure_lower_explicitMargin
      target B A W H hB hA hW hH k (by omega) (by omega) delta eta hdelta hdelta_lt_one
      hdelta_rank heta hd.le hdet (by simpa only [d, D] using hslack) hepsilon hmargin hsigma
      hsigma_lower
  refine ⟨d, epsilon, sigma, N, failureBudget, hd, ?_, hsigma, hN, hfailureBudget,
    hfailureBudget_le, ?_⟩
  · dsimp only [epsilon, gamma]
    ring
  · simpa only [d, D, epsilon, gamma, sigma] using hmeasure

end RealTrigPolynomial

end

end MMNNTrain
