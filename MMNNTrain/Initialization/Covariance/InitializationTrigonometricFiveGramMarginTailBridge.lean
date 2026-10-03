import MMNNTrain.Scaffold.LinearAlgebra.FiniteFiveGramQuadraticMarginDeterminant
import
  MMNNTrain.Initialization.Covariance.InitializationOuterFeatureMatrixFiberGaussianChordRelativeBandHiddenEnergyMeshChoice

/-!
The initialized five-Gram margin tail yields a tail for the trigonometric
source row-Gram determinant event used by the residual covariance argument.
-/

namespace MMNNTrain

open MeasureTheory Set

noncomputable section

namespace RealTrigPolynomial

theorem mem_sourceTrigonometricFiveRowGramDetEvent_of_not_mem_finiteFiveGramMarginBad
    {n r : ℕ} (hn : n ≠ 0) (z : InitializationCoordinate n r → ℝ)
    {gamma epsilon : ℝ} (hmargin : 0 ≤ gamma - 5 * epsilon)
    (hgood : z ∉ finiteFiveGramQuadraticMarginBadEvent
      (initializationOuterFeatureMatrixFiberFiveNormalizedRowGramMatrix (n := n) (r := r))
      gamma epsilon) :
    nonAmplitudeEnvironmentTuple n r z ∈
      sourceTrigonometricFiveOutputAnalysisRowGramDetEvent
        ((gamma - 5 * epsilon) ^ 5 / (n : ℝ) ^ 5) := by
  have hlower : ∀ x : Fin 5 → ℝ,
      (gamma - 5 * epsilon) * dotProduct x x ≤
        dotProduct x (Matrix.mulVec
          (initializationOuterFeatureMatrixFiberFiveNormalizedRowGramMatrix z) x) := by
    intro x
    apply le_of_not_gt
    intro hx
    apply hgood
    exact ⟨x, hx⟩
  have hdet := finiteFiveGram_det_lower_of_quadratic_margin
    (initializationOuterFeatureMatrixFiberFiveNormalizedRowGramMatrix z)
    (posSemidef_initializationOuterFeatureMatrixFiberFiveNormalizedRowGramMatrix z) hmargin hlower
  have hnReal : 0 < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
  have hpow : 0 < (n : ℝ) ^ 5 := pow_pos hnReal _
  unfold sourceTrigonometricFiveOutputAnalysisRowGramDetEvent
  apply (div_le_iff₀ hpow).mpr
  rw [initializationOuterFeatureMatrixFiberFiveNormalizedRowGramMatrix_eq_width_smul_rowGram,
    outerFeatureMatrixReassembly_environment_rows_eq, Matrix.det_smul, Fintype.card_fin] at hdet
  simpa only [mul_comm] using hdet

theorem sourceTrigonometricFiveRowGramDetEvent_compl_measureReal_le_finiteFiveGramMarginBad
    {n r : ℕ} (hn : n ≠ 0) {gamma epsilon : ℝ} (hmargin : 0 ≤ gamma - 5 * epsilon) :
    ((initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).map
        (nonAmplitudeEnvironmentTuple n r)).real
      (sourceTrigonometricFiveOutputAnalysisRowGramDetEvent
        (n := n) (r := r) ((gamma - 5 * epsilon) ^ 5 / (n : ℝ) ^ 5))ᶜ ≤
      (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).real
        (finiteFiveGramQuadraticMarginBadEvent
          (initializationOuterFeatureMatrixFiberFiveNormalizedRowGramMatrix (n := n) (r := r))
          gamma epsilon) := by
  let μ : Measure (InitializationCoordinate n r → ℝ) := initializationProbabilitySpace n r
  let D := sourceTrigonometricFiveOutputAnalysisRowGramDetEvent
    (n := n) (r := r) ((gamma - 5 * epsilon) ^ 5 / (n : ℝ) ^ 5)
  let bad := finiteFiveGramQuadraticMarginBadEvent
    (initializationOuterFeatureMatrixFiberFiveNormalizedRowGramMatrix (n := n) (r := r))
    gamma epsilon
  have hEnvironment : Measurable (nonAmplitudeEnvironmentTuple n r) := by
    unfold nonAmplitudeEnvironmentTuple
    exact measurable_pi_lambda _ fun j ↦ measurable_pi_apply (j : InitializationCoordinate n r)
  have hD : MeasurableSet D := by
    dsimp only [D]
    exact measurableSet_sourceTrigonometricFiveOutputAnalysisRowGramDetEvent _
  have hsubset : (nonAmplitudeEnvironmentTuple n r) ⁻¹' Dᶜ ⊆ bad := by
    intro z hz
    by_contra hgood
    apply hz
    dsimp only [D]
    exact mem_sourceTrigonometricFiveRowGramDetEvent_of_not_mem_finiteFiveGramMarginBad
      hn z hmargin hgood
  change (μ.map (nonAmplitudeEnvironmentTuple n r)).real Dᶜ ≤ μ.real bad
  change (μ.map (nonAmplitudeEnvironmentTuple n r) Dᶜ).toReal ≤ (μ bad).toReal
  rw [Measure.map_apply hEnvironment hD.compl]
  exact ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono hsubset)

theorem exists_sourceTrigonometricFiveRowGramDetEvent_tail_relativeBand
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
    {epsilon : ℝ} (hepsilon : 0 ≤ epsilon)
    (hmargin : 0 ≤
      ((initializationOuterFeatureMatrixFiberFivePopulationReference n r).det / 2 /
        (5 * (n : ℝ)) ^ 4) - 5 * epsilon) :
    ∃ N : ℕ, ∃ failureBudget : ℝ, 0 < N ∧ 0 < failureBudget ∧
      failureBudget ≤ 4 * (n : ℝ) * (r : ℝ) ∧
      ((initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).map
          (nonAmplitudeEnvironmentTuple n r)).real
        (sourceTrigonometricFiveOutputAnalysisRowGramDetEvent (n := n) (r := r)
          ((((initializationOuterFeatureMatrixFiberFivePopulationReference n r).det / 2 /
            (5 * (n : ℝ)) ^ 4) - 5 * epsilon) ^ 5 / (n : ℝ) ^ 5))ᶜ ≤
        50 * Real.exp (-epsilon ^ 2 /
          (2 * ∑ _k : Fin n, boundedIntervalSubgaussianVariance (-1) 1)) +
          (((N + 1 : ℕ) : ℝ) ^ 2 *
            initializationOuterFeatureMatrixFiberGaussianChordRelativeBandReferenceTailRankCharge
              n r delta eta + failureBudget / 2) := by
  obtain ⟨N, failureBudget, hN, hfailureBudget, hfailureBudget_le, htail⟩ :=
    exists_relativeBandReferenceTail_fiveGramMargin_hiddenEnergyCalibrated_meshBudget
      k hn hr delta eta hdelta hdelta_lt_one hdelta_rank heta rho hstable hslack
      hepsilon
  refine ⟨N, failureBudget, hN, hfailureBudget, hfailureBudget_le, ?_⟩
  exact (sourceTrigonometricFiveRowGramDetEvent_compl_measureReal_le_finiteFiveGramMarginBad
    hn hmargin).trans htail

end RealTrigPolynomial

end

end MMNNTrain
