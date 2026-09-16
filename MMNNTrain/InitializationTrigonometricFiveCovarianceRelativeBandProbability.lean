import MMNNTrain.InitializationTrigonometricFiveCovarianceFullEntryShell
import MMNNTrain.InitializationTrigonometricFiveGramMarginTailBridge

/-!
The relative-band five-Gram tail substituted into the concrete trigonometric
covariance/full-entry lower-residual probability ledger.
-/

namespace MMNNTrain

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Real

noncomputable section

namespace RealTrigPolynomial

def relativeBandTrigonometricFiveRowGramMargin
    (n r : ℕ) (epsilon : ℝ) : ℝ :=
  ((initializationOuterFeatureMatrixFiberFivePopulationReference n r).det / 2 /
    (5 * (n : ℝ)) ^ 4) - 5 * epsilon

def relativeBandTrigonometricFiveRowGramDetFloor
    (n r : ℕ) (epsilon : ℝ) : ℝ :=
  (relativeBandTrigonometricFiveRowGramMargin n r epsilon) ^ 5 / (n : ℝ) ^ 5

theorem initialization_fullEntryResidualL2LowerShellEvent_measure_lower_of_trigonometricTail
    (target : RealTrigPolynomial) {n r : ℕ} (B A W H delta : ℝ)
    (hB : 0 ≤ B) (hA : 0 ≤ A) (hW : 0 ≤ W) (hH : 0 ≤ H)
    {sigma residualFloor tailBound : ℝ} (hn : n ≠ 0) (hsigma : 0 < sigma)
    (hsigma_lower : sigma ^ 2 ≤ delta / 1875)
    (htailBound : ((initializationProbabilitySpace n r :
      Measure (InitializationCoordinate n r → ℝ)).map (nonAmplitudeEnvironmentTuple n r)).real
      (sourceTrigonometricFiveOutputAnalysisRowGramDetEvent
        (n := n) (r := r) delta)ᶜ ≤ tailBound) :
    1 - (fullEntryGaussianFailureBudget n r B A W H + tailBound +
      ((ENNReal.ofReal ((√(2 * Real.pi) * sigma)⁻¹) *
        ENNReal.ofReal (2 * residualFloor)) ^ 5).toReal) ≤
      (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).real
        (initializationFullEntryResidualL2LowerShellEvent target B A W H residualFloor) := by
  let μ : Measure (InitializationCoordinate n r → ℝ) := initializationProbabilitySpace n r
  let D := sourceTrigonometricFiveOutputAnalysisRowGramDetEvent (n := n) (r := r) delta
  let smallBall : ℝ≥0∞ :=
    (ENNReal.ofReal ((√(2 * Real.pi) * sigma)⁻¹) *
      ENNReal.ofReal (2 * residualFloor)) ^ 5
  have hsmallBall : smallBall ≠ ∞ := by
    dsimp only [smallBall]
    exact ENNReal.pow_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)
  have htail : (μ.map (nonAmplitudeEnvironmentTuple n r) Dᶜ).toReal ≤ tailBound := by
    simpa only [μ, D, Measure.real] using htailBound
  have hadd :
      (μ.map (nonAmplitudeEnvironmentTuple n r) Dᶜ + smallBall).toReal ≤
        tailBound + smallBall.toReal := by
    rw [ENNReal.toReal_add (measure_ne_top _ _) hsmallBall]
    simpa only [add_comm] using add_le_add_right htail smallBall.toReal
  have hbase := by
    exact (
 initialization_fullEntryResidualL2LowerShellEvent_measure_lower_of_trigonometricFiveRowGramDetEvent
        target (n := n) (r := r) (sigma := sigma) (residualFloor := residualFloor)
        B A W H delta hB hA hW hH hn hsigma hsigma_lower)
  calc
    1 - (fullEntryGaussianFailureBudget n r B A W H + tailBound + smallBall.toReal) ≤
        1 - (fullEntryGaussianFailureBudget n r B A W H +
          (μ.map (nonAmplitudeEnvironmentTuple n r) Dᶜ + smallBall).toReal) := by
      linarith
    _ ≤ (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).real
        (initializationFullEntryResidualL2LowerShellEvent target B A W H residualFloor) := by
      simpa only [μ, D, smallBall] using hbase

theorem exists_initializationFullEntryResidualL2LowerShellEvent_measure_lower_relativeBand
    (target : RealTrigPolynomial) {n r : ℕ} (B A W H : ℝ)
    (hB : 0 ≤ B) (hA : 0 ≤ A) (hW : 0 ≤ W) (hH : 0 ≤ H)
    (k : Fin n) (hn : n ≠ 0) (hr : 0 < r)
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
    {epsilon sigma residualFloor : ℝ} (hepsilon : 0 ≤ epsilon)
    (hmargin : 0 ≤ relativeBandTrigonometricFiveRowGramMargin n r epsilon)
    (hsigma : 0 < sigma)
    (hsigma_lower : sigma ^ 2 ≤ relativeBandTrigonometricFiveRowGramDetFloor n r epsilon / 1875) :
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
    exists_sourceTrigonometricFiveRowGramDetEvent_tail_relativeBand
      k hn hr delta eta hdelta hdelta_lt_one hdelta_rank heta rho hstable hslack hepsilon
      (by simpa only [relativeBandTrigonometricFiveRowGramMargin] using hmargin)
  refine ⟨N, failureBudget, hN, hfailureBudget, hfailureBudget_le, ?_⟩
  apply target.initialization_fullEntryResidualL2LowerShellEvent_measure_lower_of_trigonometricTail
    B A W H (relativeBandTrigonometricFiveRowGramDetFloor n r epsilon) hB hA hW hH hn hsigma
  · simpa only [relativeBandTrigonometricFiveRowGramDetFloor] using hsigma_lower
  · simpa only [relativeBandTrigonometricFiveRowGramMargin,
      relativeBandTrigonometricFiveRowGramDetFloor] using htail

end RealTrigPolynomial

end

end MMNNTrain
