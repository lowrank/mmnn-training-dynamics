import MMNNTrain.Initialization.Compression.Spectral.InitializationZeroCutoffActualMapGoodEventBound
import MMNNTrain.Initialization.Compression.Spectral.InitializationAdaptiveCutoffBandRowScheduleCap
import MMNNTrain.Initialization.EntryKick.Output.InitializationPostKickNormalizedTargetSharpEntry

/-!
# Canonical scalar caps for the zero-cutoff actual-map error

Existing subpower row, rank, and logarithmic-kick estimates imply the coarse
fourth-power row/kick cap. The scheduled output-bias bound and a fixed target
coefficient sum imply the source/residual stack cap.
-/

namespace MMNNTrain

open Filter Topology

noncomputable section

private theorem zeroCutoffActualMap_rowKick_le_fourthPower
    {n r : ℕ} (expansion W : ℝ) (hn : 4 ≤ n)
    (hrow : (r : ℝ) * W ≤ (n : ℝ))
    (hrank : (r : ℝ) ≤ (n : ℝ))
    (hexpansion : |expansion| ≤ (n : ℝ)) :
    ((r : ℝ) * W) * (Real.sqrt (r : ℝ) * |expansion|) ≤ (n : ℝ) ^ 4 := by
  have hnreal : (4 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) ≤ n := by positivity
  have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  have hroot : Real.sqrt (r : ℝ) ≤ (n : ℝ) := by
    apply (Real.sqrt_le_iff).2
    constructor
    · exact hn0
    · nlinarith
  calc
    ((r : ℝ) * W) * (Real.sqrt (r : ℝ) * |expansion|) ≤
        (n : ℝ) * ((n : ℝ) * (n : ℝ)) := by gcongr
    _ ≤ (n : ℝ) ^ 4 := by
      nlinarith [mul_nonneg (show (0 : ℝ) ≤ n - 1 by linarith)
        (show (0 : ℝ) ≤ (n : ℝ) ^ 3 by positivity)]

private theorem zeroCutoffActualMap_stack_le_fourthPower
    (n : ℕ) (B C : ℝ) (hn : 4 ≤ n) (hB : B ≤ 1 / 8) (hC : C ≤ (n : ℝ)) :
    (B + C) + 2 * ((n : ℝ) ^ 3 + (n : ℝ) * (1 / (n : ℝ) ^ 20)) +
      (n : ℝ) * (1 / (n : ℝ) ^ 20) ≤ (n : ℝ) ^ 4 := by
  have hnreal : (4 : ℝ) ≤ n := by exact_mod_cast hn
  have hn1 : (1 : ℝ) ≤ n := by linarith
  have hpow : (1 : ℝ) ≤ (n : ℝ) ^ 20 := one_le_pow₀ hn1
  have hfrac : 1 / (n : ℝ) ^ 20 ≤ 1 := by
    apply (div_le_iff₀ (by positivity : 0 < (n : ℝ) ^ 20)).2
    linarith
  have hsmall : (n : ℝ) * (1 / (n : ℝ) ^ 20) ≤ n := by
    nlinarith [mul_nonneg (show (0 : ℝ) ≤ n by positivity)
      (show (0 : ℝ) ≤ 1 - 1 / (n : ℝ) ^ 20 by linarith)]
  have hfour : 2 * (n : ℝ) ^ 3 ≤ (n : ℝ) ^ 4 := by
    nlinarith [mul_nonneg (show (0 : ℝ) ≤ n - 2 by linarith)
      (show (0 : ℝ) ≤ (n : ℝ) ^ 3 by positivity)]
  have hsquare : (16 : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith
  have hcubic : (16 : ℝ) * n ≤ (n : ℝ) ^ 3 := by
    nlinarith [mul_nonneg (show (0 : ℝ) ≤ n by positivity)
      (show (0 : ℝ) ≤ (n : ℝ) ^ 2 - 16 by linarith)]
  nlinarith

/-- Both deterministic fourth-power caps in the zero-cutoff map ledger hold
eventually on the canonical logarithmic-rank and disk-allocation schedule. -/
theorem eventually_zeroCutoffActualMap_canonical_scalarCaps
    (target : RealTrigPolynomial) {R D : ℝ} (hR : 2 ≤ R) (hD : 0 ≤ D)
    (lambda : ℝ) :
    ∀ᶠ n : ℕ in atTop,
      let r := logarithmicHiddenRank R n
      let q := logarithmicTailTolerance n (D + 5)
      let delta := q / 4
      let W := initializationComplexDiskLatticeFullHiddenOuterFeatureOuterWeightTailThreshold
        n r delta
      let B := fullEntryGaussianTrainableThreshold n r q
      let expansion := (Real.log (n : ℝ)) ^ lambda
      ((r : ℝ) * W) * (Real.sqrt (r : ℝ) * |expansion|) ≤ (n : ℝ) ^ 4 ∧
      (B + target.coefficientSum) +
        2 * ((n : ℝ) ^ 3 + (n : ℝ) * (1 / (n : ℝ) ^ 20)) +
          (n : ℝ) * (1 / (n : ℝ) ^ 20) ≤ (n : ℝ) ^ 4 := by
  have hrow := eventually_positiveFineComplexDiskOuterRowRadius_le_fortiethPower hR hD
  have hrank := eventually_logarithmicHiddenRank_cast_le_fortiethPower R
  have hexp := eventually_abs_log_rpow_le_fortiethPower lambda
  have hB := eventually_fullEntryGaussianTrainableThreshold_logarithmicRank_le_one_eighth
    (R := R) (show 0 ≤ D + 5 by linarith)
  have hC := tendsto_natCast_atTop_atTop.eventually
    (eventually_ge_atTop target.coefficientSum)
  filter_upwards [hrow, hrank, hexp, hB, hC, eventually_ge_atTop 4] with
    n hrow hrank hexp hB hC hn
  dsimp only at hrow ⊢
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have hpow : (n : ℝ) ^ ((1 : ℝ) / 40) ≤ n :=
    Real.rpow_le_self_of_one_le hn1 (by norm_num)
  constructor
  · exact zeroCutoffActualMap_rowKick_le_fourthPower _ _ hn
      (hrow.trans hpow) (hrank.trans hpow) (hexp.trans hpow)
  · exact zeroCutoffActualMap_stack_le_fourthPower n _ _ hn hB hC

#print axioms eventually_zeroCutoffActualMap_canonical_scalarCaps

end

end MMNNTrain
