import MMNNTrain.Initialization.Reference.InitializationActualStrictHighSourceFiniteRankTail
import MMNNTrain.Initialization.Compression.ComplexAnalytic.InitializationComplexDiskLatticeFullHiddenOuterFeatureTailCalibration
import MMNNTrain.Initialization.EntryEvent.InitializationFullEntryGaussianBudgetCalibration
import MMNNTrain.Initialization.EntryEvent.InitializationFullEntryGaussianBudgetNonneg
import MMNNTrain.Initialization.EntryEvent.InitializationFullEntryGaussianBudgetLogarithmicRank

/-!
# Gaussian charges in the adaptive cutoff-band null-field ledger

The strict-high source, output bias, and outer matrix-entry tails are charged
at the two quantiles already used by the canonical cutoff-band schedule.
-/

namespace MMNNTrain

open MeasureTheory
open Filter
open scoped ENNReal

noncomputable section

/-- The three literal Gaussian tails left by the calibrated cutoff-band event
cost at most two full-entry budgets and three half disk-budget shares. -/
theorem measureReal_adaptiveCutoffBandGaussianTails_le
    (n r M : ℕ) (hn : n ≠ 0) (hr : r ≠ 0) (tau : ℝ)
    {q delta : ℝ} (hq : 0 < q) (hqBudget : q ≤
      2 * (fullEntryGaussianCoordinateCount n r : ℝ))
    (hdelta : 0 < delta) (hdeltaOne : delta ≤ 1)
    (hdeltaBudget : delta ≤ 4 * (n : ℝ) * (r : ℝ)) :
    let B := fullEntryGaussianTrainableThreshold n r q
    let W := fullEntryGaussianOuterThreshold n r q
    let highRadius := initializationStrictHighFiniteRankGaussianSourceRadius r M W delta
    let entryRadius :=
      initializationComplexDiskLatticeFullHiddenOuterFeatureOuterWeightTailThreshold
        n r delta
    (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).real
      (initializationActualStrictHighSourceTailEvent n r M tau highRadius) +
      (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).real
        (outputBiasAbsTailEvent n r B) +
      (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).real
        (outerWeightMatrixAbsTailEvent n r entryRadius) ≤
      2 * q + 3 * delta / 2 := by
  dsimp only
  let B := fullEntryGaussianTrainableThreshold n r q
  let W := fullEntryGaussianOuterThreshold n r q
  let highRadius := initializationStrictHighFiniteRankGaussianSourceRadius r M W delta
  let entryRadius :=
    initializationComplexDiskLatticeFullHiddenOuterFeatureOuterWeightTailThreshold n r delta
  let μ : Measure (InitializationCoordinate n r → ℝ) := initializationProbabilitySpace n r
  have hB : 0 ≤ B := Real.sqrt_nonneg _
  have hW : 0 ≤ W := Real.sqrt_nonneg _
  have hfull : fullEntryGaussianFailureBudget n r B B W B ≤ q := by
    simpa only [B, W] using
      fullEntryGaussianFailureBudget_le_sharedQuantile n r hn hr hq hqBudget
  have hfull0 : 0 ≤ fullEntryGaussianFailureBudget n r B B W B :=
    fullEntryGaussianFailureBudget_nonneg n r B B W B
  have hhighENN :=
    measure_initializationActualStrictHighSourceTailEvent_le_explicitFiniteRankBudget
      (r := r) (M := M) hn tau B B W B hB hB hW hB hdelta hdeltaOne
  have hhigh : μ.real (initializationActualStrictHighSourceTailEvent n r M tau
      highRadius) ≤ q + delta := by
    have h := ENNReal.toReal_mono
      (ENNReal.add_ne_top.mpr ⟨ENNReal.ofReal_ne_top, ENNReal.ofReal_ne_top⟩)
      hhighENN
    change (μ (initializationActualStrictHighSourceTailEvent n r M tau
      highRadius)).toReal ≤
      (ENNReal.ofReal (fullEntryGaussianFailureBudget n r B B W B) +
        ENNReal.ofReal delta).toReal at h
    rw [ENNReal.toReal_add ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal hfull0, ENNReal.toReal_ofReal hdelta.le] at h
    exact h.trans (add_le_add_left hfull delta)
  have hbias : μ.real (outputBiasAbsTailEvent n r B) ≤ q := by
    have htail := initialization_outputBias_absTail_measure_le n r hB
    have hshare := fullEntryGaussian_trainableTail_eq_sharedBudget
      n r hn hq hqBudget
    have hcount : 1 ≤ (fullEntryGaussianCoordinateCount n r : ℝ) := by
      exact_mod_cast (by
        unfold fullEntryGaussianCoordinateCount
        omega : 1 ≤ fullEntryGaussianCoordinateCount n r)
    have hqshare : q / (fullEntryGaussianCoordinateCount n r : ℝ) ≤ q := by
      have hcountPos : 0 < (fullEntryGaussianCoordinateCount n r : ℝ) := by linarith
      exact (div_le_iff₀ hcountPos).2 (by nlinarith)
    exact htail.trans (by simpa only [B, hshare] using hqshare)
  have hrow : μ.real (outerWeightMatrixAbsTailEvent n r entryRadius) ≤ delta / 2 := by
    have htail := initialization_outerWeight_matrix_absTail_measure_le n r
      (show 0 ≤ entryRadius by dsimp only [entryRadius]; exact Real.sqrt_nonneg _)
    have hshare :=
      initializationComplexDiskLatticeFullHiddenOuterFeature_outerWeightTail_charge_eq_half_failureBudget
        n r hn hr hdelta hdeltaBudget
    calc
      μ.real (outerWeightMatrixAbsTailEvent n r entryRadius) ≤
          ∑ _k : Fin n, ∑ _i : Fin r,
            2 * Real.exp (-entryRadius ^ 2 / (2 * (outerWeightVariance r : ℝ))) := htail
      _ = delta / 2 := by simpa only [entryRadius] using hshare
  dsimp only [B, W, highRadius, entryRadius, μ] at hhigh hbias hrow ⊢
  linarith

/-- At logarithmic rank the canonical allocations charge the three actual
Gaussian tails by at most `19/8` copies of the shifted inverse-log budget. -/
theorem eventually_measureReal_adaptiveCutoffBandGaussianTails_le
    {R D : ℝ} (hR : 2 ≤ R) (hD : 0 ≤ D) (M : ℕ → ℕ) (tau : ℕ → ℝ) :
    ∀ᶠ n : ℕ in atTop,
      let r := logarithmicHiddenRank R n
      let q := logarithmicTailTolerance n (D + 5)
      let delta := q / 4
      let B := fullEntryGaussianTrainableThreshold n r q
      let W := fullEntryGaussianOuterThreshold n r q
      let highRadius := initializationStrictHighFiniteRankGaussianSourceRadius
        r (M n) W delta
      let entryRadius :=
        initializationComplexDiskLatticeFullHiddenOuterFeatureOuterWeightTailThreshold
          n r delta
      (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).real
        (initializationActualStrictHighSourceTailEvent n r (M n) (tau n) highRadius) +
        (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).real
          (outputBiasAbsTailEvent n r B) +
        (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).real
          (outerWeightMatrixAbsTailEvent n r entryRadius) ≤
        (19 / 8 : ℝ) * q := by
  have hrank := (tendsto_logarithmicHiddenRank_atTop
    (show 0 < R by linarith)).eventually (eventually_ge_atTop 1)
  have hqSmall := eventually_logarithmicTailTolerance_lt
    (show 0 < D + 5 by linarith) zero_lt_one
  filter_upwards [eventually_gt_atTop 1, hrank, hqSmall] with n hn hrank hqSmall
  dsimp only
  let r := logarithmicHiddenRank R n
  let q := logarithmicTailTolerance n (D + 5)
  let delta := q / 4
  have hn0 : n ≠ 0 := by omega
  have hr0 : r ≠ 0 := by dsimp only [r] at *; omega
  have hq : 0 < q := logarithmicTailTolerance_pos hn (D + 5)
  have hcount : 1 ≤ (fullEntryGaussianCoordinateCount n r : ℝ) := by
    exact_mod_cast (by
      unfold fullEntryGaussianCoordinateCount
      omega : 1 ≤ fullEntryGaussianCoordinateCount n r)
  have hqBudget : q ≤ 2 * (fullEntryGaussianCoordinateCount n r : ℝ) := by
    linarith
  have hdelta : 0 < delta := by dsimp only [delta]; positivity
  have hdeltaOne : delta ≤ 1 := by dsimp only [delta, q] at *; linarith
  have hnreal : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
  have hrreal : (1 : ℝ) ≤ r := by exact_mod_cast hrank
  have hdeltaBudget : delta ≤ 4 * (n : ℝ) * (r : ℝ) := by
    have hprod : (1 : ℝ) ≤ (n : ℝ) * (r : ℝ) := by nlinarith
    dsimp only [delta, q] at *
    nlinarith
  have htail := measureReal_adaptiveCutoffBandGaussianTails_le
    n r (M n) hn0 hr0 (tau n) hq hqBudget hdelta hdeltaOne hdeltaBudget
  dsimp only [r, q, delta] at htail ⊢
  nlinarith

#print axioms measureReal_adaptiveCutoffBandGaussianTails_le
#print axioms eventually_measureReal_adaptiveCutoffBandGaussianTails_le

end

end MMNNTrain
