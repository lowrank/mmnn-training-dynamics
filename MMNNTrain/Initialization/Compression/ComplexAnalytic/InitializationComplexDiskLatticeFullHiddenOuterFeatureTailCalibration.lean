import MMNNTrain.Initialization.Compression.ComplexAnalytic.InitializationComplexDiskLatticeFullHiddenOuterFeatureGoodEventCalibration

/-!
Explicit calibration of the two finite tail charges left in the radius-seven
outer-feature probability ledger.

The hidden disk/bias event has already spent one copy of `δ`.  The output-row
lattice tail and outer matrix-entry tail below each spend one further half.
No mesh-size or width schedule is selected here.
-/

namespace MMNNTrain

open MeasureTheory ProbabilityTheory Set
open scoped BigOperators

noncomputable section

/-- The output-row threshold which gives every one of the `n` by disk-lattice
tails an equal share of `δ / 2`, for a supplied positive hidden envelope. -/
def initializationComplexDiskLatticeFullHiddenOuterFeatureOutputTailThreshold
    (n N : ℕ) (H δ : ℝ) : ℝ :=
  Real.sqrt ((8 / 3 : ℝ) * H ^ 2 *
    Real.log (8 * (n : ℝ) * (complexDiskLatticeMesh 7 N).card / δ))

/-- The maximum-entry threshold which gives every outer weight matrix entry
an equal share of `δ / 2`. -/
def initializationComplexDiskLatticeFullHiddenOuterFeatureOuterWeightTailThreshold
    (n r : ℕ) (δ : ℝ) : ℝ :=
  Real.sqrt (2 * (outerWeightVariance r : ℝ) *
    Real.log (4 * (n : ℝ) * (r : ℝ) / δ))

private theorem complexDiskLatticeMesh_radiusSeven_card_pos (N : ℕ) (hN : 0 < N) :
    0 < ((complexDiskLatticeMesh 7 N).card : ℝ) := by
  obtain ⟨ξ, hξ, _⟩ := complexDiskLatticeMesh_covers (R := (7 : ℝ))
    (by norm_num) hN 0 (by norm_num)
  exact_mod_cast Finset.card_pos.mpr ⟨ξ, hξ⟩

/-- At the explicit output threshold, the complete finite output-row/lattice
charge in the radius-seven ledger is exactly `δ / 2`. -/
theorem initializationComplexDiskLatticeFullHiddenOuterFeature_outputTail_charge_eq_half_failureBudget
    (n N : ℕ) (hn : n ≠ 0) (hN : 0 < N)
    {H δ : ℝ} (hH : 0 < H) (hδ : 0 < δ)
    (hδle : δ ≤ 8 * (n : ℝ) * (complexDiskLatticeMesh 7 N).card) :
    (n : ℝ) * (complexDiskLatticeMesh 7 N).card *
        (4 * Real.exp (-(initializationComplexDiskLatticeFullHiddenOuterFeatureOutputTailThreshold
          n N H δ / 2) ^ 2 / (2 * (H ^ 2 / 3)))) = δ / 2 := by
  have hnReal : 0 < (n : ℝ) := by
    exact_mod_cast Nat.pos_of_ne_zero hn
  have hcard : 0 < ((complexDiskLatticeMesh 7 N).card : ℝ) :=
    complexDiskLatticeMesh_radiusSeven_card_pos N hN
  have hratioPos : 0 <
      8 * (n : ℝ) * (complexDiskLatticeMesh 7 N).card / δ := by
    positivity
  have hratioOne : 1 ≤
      8 * (n : ℝ) * (complexDiskLatticeMesh 7 N).card / δ := by
    apply (le_div_iff₀ hδ).mpr
    simpa only [one_mul] using hδle
  have hlog : 0 ≤ Real.log
      (8 * (n : ℝ) * (complexDiskLatticeMesh 7 N).card / δ) :=
    Real.log_nonneg hratioOne
  have hrad : 0 ≤ (8 / 3 : ℝ) * H ^ 2 *
      Real.log (8 * (n : ℝ) * (complexDiskLatticeMesh 7 N).card / δ) := by
    positivity
  have hHsq : H ^ 2 ≠ 0 := pow_ne_zero _ hH.ne'
  have hexponent :
      -(initializationComplexDiskLatticeFullHiddenOuterFeatureOutputTailThreshold
          n N H δ / 2) ^ 2 / (2 * (H ^ 2 / 3)) =
        -Real.log (8 * (n : ℝ) * (complexDiskLatticeMesh 7 N).card / δ) := by
    rw [initializationComplexDiskLatticeFullHiddenOuterFeatureOutputTailThreshold]
    rw [show (Real.sqrt ((8 / 3 : ℝ) * H ^ 2 *
      Real.log (8 * (n : ℝ) * (complexDiskLatticeMesh 7 N).card / δ)) / 2) ^ 2 =
        Real.sqrt ((8 / 3 : ℝ) * H ^ 2 *
          Real.log (8 * (n : ℝ) * (complexDiskLatticeMesh 7 N).card / δ)) ^ 2 / 4 by
      ring]
    rw [Real.sq_sqrt hrad]
    field_simp [hHsq]
    ring
  rw [hexponent, Real.exp_neg, Real.exp_log hratioPos]
  field_simp [hnReal.ne', hcard.ne', hδ.ne']
  ring

/-- At the explicit outer-weight threshold, the complete `n × r` entry-tail
charge in the radius-seven ledger is exactly `δ / 2`. -/
theorem initializationComplexDiskLatticeFullHiddenOuterFeature_outerWeightTail_charge_eq_half_failureBudget
    (n r : ℕ) (hn : n ≠ 0) (hr : r ≠ 0)
    {δ : ℝ} (hδ : 0 < δ)
    (hδle : δ ≤ 4 * (n : ℝ) * (r : ℝ)) :
    (∑ _k : Fin n, ∑ _i : Fin r,
      2 * Real.exp
        (-initializationComplexDiskLatticeFullHiddenOuterFeatureOuterWeightTailThreshold
          n r δ ^ 2 / (2 * (outerWeightVariance r : ℝ)))) = δ / 2 := by
  have hnReal : 0 < (n : ℝ) := by
    exact_mod_cast Nat.pos_of_ne_zero hn
  have hrReal : 0 < (r : ℝ) := by
    exact_mod_cast Nat.pos_of_ne_zero hr
  have hvariance : 0 < (outerWeightVariance r : ℝ) := by
    rw [outerWeightVariance_coe]
    positivity
  have hratioPos : 0 < 4 * (n : ℝ) * (r : ℝ) / δ := by
    positivity
  have hratioOne : 1 ≤ 4 * (n : ℝ) * (r : ℝ) / δ := by
    apply (le_div_iff₀ hδ).mpr
    simpa only [one_mul] using hδle
  have hlog : 0 ≤ Real.log (4 * (n : ℝ) * (r : ℝ) / δ) :=
    Real.log_nonneg hratioOne
  have hrad : 0 ≤ 2 * (outerWeightVariance r : ℝ) *
      Real.log (4 * (n : ℝ) * (r : ℝ) / δ) := by
    positivity
  have hexponent :
      -initializationComplexDiskLatticeFullHiddenOuterFeatureOuterWeightTailThreshold
          n r δ ^ 2 / (2 * (outerWeightVariance r : ℝ)) =
        -Real.log (4 * (n : ℝ) * (r : ℝ) / δ) := by
    rw [initializationComplexDiskLatticeFullHiddenOuterFeatureOuterWeightTailThreshold,
      Real.sq_sqrt hrad]
    field_simp [hvariance.ne']
  have hterm : 2 * Real.exp
      (-initializationComplexDiskLatticeFullHiddenOuterFeatureOuterWeightTailThreshold
          n r δ ^ 2 / (2 * (outerWeightVariance r : ℝ))) =
      δ / (2 * (n : ℝ) * (r : ℝ)) := by
    rw [hexponent, Real.exp_neg, Real.exp_log hratioPos]
    field_simp [hnReal.ne', hrReal.ne', hδ.ne']
    ring
  calc
    (∑ _k : Fin n, ∑ _i : Fin r,
        2 * Real.exp
          (-initializationComplexDiskLatticeFullHiddenOuterFeatureOuterWeightTailThreshold
            n r δ ^ 2 / (2 * (outerWeightVariance r : ℝ)))) =
        (n : ℝ) * (r : ℝ) * (2 * Real.exp
          (-initializationComplexDiskLatticeFullHiddenOuterFeatureOuterWeightTailThreshold
            n r δ ^ 2 / (2 * (outerWeightVariance r : ℝ)))) := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul]
      ring
    _ = δ / 2 := by
      rw [hterm]
      field_simp [hnReal.ne', hrReal.ne']

/-- Combining the calibrated radius-seven hidden event with the two explicit
finite tail calibrations gives a `1 - 2δ` outer-feature event. -/
theorem initializationComplexDiskLatticeFullHiddenOuterFeatureGoodEvent_radiusSeven_measureReal_lower_tail_calibrated
    (n r N : ℕ) (hn : n ≠ 0) (hr : r ≠ 0) (hN : 0 < N)
    {δ : ℝ} (hδ : 0 < δ)
    (hnodeBudget : δ / 2 < 8 * (complexDiskLatticeNodeTailCount r N : ℝ))
    (henergyBudget : δ / 2 ≤ 4 * (r : ℝ) * (n : ℝ))
    (hbiasBudget : δ ≤ 4 * (r : ℝ))
    (houtputBudget : δ ≤ 8 * (n : ℝ) * (complexDiskLatticeMesh 7 N).card)
    (houterBudget : δ ≤ 4 * (n : ℝ) * (r : ℝ)) :
    1 - 2 * δ ≤
      (initializationProbabilitySpace n r :
        Measure (InitializationCoordinate n r → ℝ)).real
        (initializationComplexDiskLatticeFullHiddenOuterFeatureGoodEvent n r 7 N
          (complexDiskLatticeNodeThreshold r 7 N (δ / 2))
          (complexDiskLatticeEnergyThreshold n r (δ / 2))
          (initializationComplexDiskLatticeFullHiddenBiasThreshold n r δ)
          (initializationComplexDiskLatticeFullHiddenOuterFeatureOutputTailThreshold n N
            (initializationComplexDiskLatticeFullHiddenEnvelope n 7 N
              (complexDiskLatticeNodeThreshold r 7 N (δ / 2))
              (complexDiskLatticeEnergyThreshold n r (δ / 2))
              (initializationComplexDiskLatticeFullHiddenBiasThreshold n r δ)) δ)
          (initializationComplexDiskLatticeFullHiddenOuterFeatureOuterWeightTailThreshold
            n r δ)) := by
  let nodeBound := complexDiskLatticeNodeThreshold r 7 N (δ / 2)
  let energyBound := complexDiskLatticeEnergyThreshold n r (δ / 2)
  let biasBound := initializationComplexDiskLatticeFullHiddenBiasThreshold n r δ
  let H := initializationComplexDiskLatticeFullHiddenEnvelope n 7 N
    nodeBound energyBound biasBound
  let ε := initializationComplexDiskLatticeFullHiddenOuterFeatureOutputTailThreshold n N H δ
  let W := initializationComplexDiskLatticeFullHiddenOuterFeatureOuterWeightTailThreshold n r δ
  have hhalf : 0 < δ / 2 := by positivity
  have hnodeBound : 0 < nodeBound := by
    dsimp only [nodeBound]
    exact complexDiskLatticeNodeThreshold_pos r 7 N hr hhalf hnodeBudget
  have hbiasBound : 0 ≤ biasBound := by
    dsimp only [biasBound, initializationComplexDiskLatticeFullHiddenBiasThreshold]
    exact Real.sqrt_nonneg _
  have hH : 0 < H := by
    dsimp only [H]
    unfold initializationComplexDiskLatticeFullHiddenEnvelope
    have : 0 ≤ (√energyBound * √(n : ℝ) * Real.exp 7) * (2 * 7 / N) := by
      positivity
    linarith
  have hε : 0 ≤ ε := by
    dsimp only [ε]
    exact Real.sqrt_nonneg _
  have hW : 0 ≤ W := by
    dsimp only [W]
    exact Real.sqrt_nonneg _
  have houtput :=
    initializationComplexDiskLatticeFullHiddenOuterFeature_outputTail_charge_eq_half_failureBudget
      n N hn hN hH hδ houtputBudget
  have houter :=
    initializationComplexDiskLatticeFullHiddenOuterFeature_outerWeightTail_charge_eq_half_failureBudget
      n r hn hr hδ houterBudget
  have hcore :=
    initializationComplexDiskLatticeFullHiddenOuterFeatureGoodEvent_radiusSeven_measureReal_lower_calibrated
      n r N hn hr hN hδ hnodeBudget henergyBudget hbiasBudget hε hW
  change 1 - 2 * δ ≤
      (initializationProbabilitySpace n r :
        Measure (InitializationCoordinate n r → ℝ)).real
        (initializationComplexDiskLatticeFullHiddenOuterFeatureGoodEvent n r 7 N
          nodeBound energyBound biasBound ε W)
  calc
    1 - 2 * δ = 1 - δ - δ / 2 - δ / 2 := by ring
    _ = 1 - δ -
        (n : ℝ) * (complexDiskLatticeMesh 7 N).card *
          (4 * Real.exp (-(ε / 2) ^ 2 / (2 * (H ^ 2 / 3)))) -
        (∑ _k : Fin n, ∑ _i : Fin r,
          2 * Real.exp (-W ^ 2 / (2 * (outerWeightVariance r : ℝ)))) := by
      rw [houtput, houter]
    _ ≤ _ := by
      simpa only [nodeBound, energyBound, biasBound, H, ε, W] using hcore

end

end MMNNTrain
