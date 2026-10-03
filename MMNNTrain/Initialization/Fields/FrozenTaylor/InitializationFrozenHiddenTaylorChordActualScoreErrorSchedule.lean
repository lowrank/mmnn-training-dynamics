import MMNNTrain.Initialization.Fields.AdaptedGrids.InitializationKernelAdaptedChordActualScoreTail
import MMNNTrain.Initialization.Fields.ChordJets.InitializationFrozenHiddenTaylorChordJetScheduledMeshSlack

/-! The scaled-factorial Taylor error is negligible at the scheduled chord node margin. -/

namespace MMNNTrain

open Filter

noncomputable section

theorem eventually_scaledFactorialChordActualScoreError_le_scheduledNodeMargin
    {R D : ℝ} (hR : 2 ≤ R) (hD : 0 ≤ D) (target : RealTrigPolynomial) :
    ∀ᶠ n : ℕ in atTop,
      let r := logarithmicHiddenRank R n
      let q := logarithmicTailTolerance n (D + 5)
      let B := fullEntryGaussianTrainableThreshold n r q
      let W := fullEntryGaussianOuterThreshold n r q
      let L := factorialCauchyAllOrderCalibrationAmplitude r (q / 8)
      let cap := B + target.coefficientSum +
        frozenResidualNormLogarithmicRadius n (D + 3)
      let u := logarithmicTailTolerance n (D + 2) / (8 * (1 + cap))
      Real.sqrt (r : ℝ) *
        initializationFullEntryScaledFactorialCauchyHiddenTaylorScoreComparisonEnvelope
          n r (r / 4) B L W B (B + target.coefficientSum) 1 ≤
        Real.sqrt ((u ^ 2 / 6) / 100) / 8 := by
  let C : ℝ := 7 + target.coefficientSum + D
  have hC : 0 < C := by
    dsimp [C]
    have ht := target.coefficientSum_nonneg
    linarith
  have hrate :=
    eventually_natCast_pow_mul_exp_neg_logarithmicHiddenRank_lt_logarithmicTailTolerance
      hR (256000 * C) (1 / 16) (D + 3) 11
      (by positivity) (by norm_num) (by linarith)
  have hrank : ∀ᶠ n : ℕ in atTop, 1 ≤ logarithmicHiddenRank R n :=
    (tendsto_logarithmicHiddenRank_atTop (by linarith : 0 < R)).eventually
      (eventually_ge_atTop 1)
  filter_upwards
    [eventually_fullEntryScaledFactorialScoreEnvelope_quarterRank_le_polyRankExp
       hR hD target,
     eventually_compactifiedChordActualScore_energyFloorParameter_lower
       (R := R) hD target,
     eventually_logarithmicHiddenRank_cast_le_two_mul (R := R),
     hrank, hrate, eventually_gt_atTop 1] with n hpoly hfloor hrUpper hrank hrate hn
  let r := logarithmicHiddenRank R n
  let q := logarithmicTailTolerance n (D + 5)
  let B := fullEntryGaussianTrainableThreshold n r q
  let W := fullEntryGaussianOuterThreshold n r q
  let L := factorialCauchyAllOrderCalibrationAmplitude r (q / 8)
  let cap := B + target.coefficientSum +
    frozenResidualNormLogarithmicRadius n (D + 3)
  let u := logarithmicTailTolerance n (D + 2) / (8 * (1 + cap))
  let E := Real.exp (-((r : ℝ) / 16))
  let err := initializationFullEntryScaledFactorialCauchyHiddenTaylorScoreComparisonEnvelope
    n r (r / 4) B L W B (B + target.coefficientSum) 1
  have hrReal : 1 ≤ (r : ℝ) := by exact_mod_cast hrank
  have hsqrt : Real.sqrt (r : ℝ) ≤ 2 * (n : ℝ) :=
    (Real.sqrt_le_self_iff.mpr (Or.inr hrReal)).trans hrUpper
  have herror : Real.sqrt (r : ℝ) * err ≤ 32 * (n : ℝ) ^ 11 * E := by
    calc
      _ ≤ Real.sqrt (r : ℝ) * (16 * (n : ℝ) ^ 10 * E) :=
        mul_le_mul_of_nonneg_left hpoly (Real.sqrt_nonneg _)
      _ ≤ (2 * (n : ℝ)) * (16 * (n : ℝ) ^ 10 * E) :=
        mul_le_mul_of_nonneg_right hsqrt (by positivity)
      _ = 32 * (n : ℝ) ^ 11 * E := by ring
  have hrate' : (256000 * C) * ((n : ℝ) ^ 11 * E) <
      logarithmicTailTolerance n (D + 3) := by
    convert hrate using 1 <;> dsimp [r, E] <;> ring
  have hsmall : 32 * (n : ℝ) ^ 11 * E <
      logarithmicTailTolerance n (D + 3) / (8000 * C) := by
    apply (lt_div_iff₀ (by positivity : 0 < 8000 * C)).2
    calc
      _ = (256000 * C) * ((n : ℝ) ^ 11 * E) := by ring
      _ < logarithmicTailTolerance n (D + 3) := hrate'
  have hfloor' : logarithmicTailTolerance n (D + 3) / (8000 * C) ≤
      u / 1000 := by
    have hh : (logarithmicTailTolerance n (D + 3) / (8 * C)) / 1000 ≤
        u / 1000 := by gcongr
    convert hh using 1 <;> ring
  have hu : 0 ≤ u := by
    have hcap : 0 ≤ cap := by
      dsimp [cap, B]
      have ht := target.coefficientSum_nonneg
      have hres := frozenResidualNormLogarithmicRadius_nonneg n (D + 3)
      have hB : 0 ≤ fullEntryGaussianTrainableThreshold n r q := Real.sqrt_nonneg _
      linarith
    dsimp [u]
    have hq : 0 < logarithmicTailTolerance n (D + 2) :=
      logarithmicTailTolerance_pos hn (D + 2)
    have hden : 0 < 8 * (1 + cap) := by linarith
    positivity
  have hquarter := u_div_hundred_le_quarter_sqrt_nodeEnergyFloor hu
  calc
    Real.sqrt (r : ℝ) * err ≤ 32 * (n : ℝ) ^ 11 * E := herror
    _ ≤ u / 1000 := (hsmall.le).trans hfloor'
    _ ≤ (u / 100) / 10 := by
      have heq : u / 1000 = (u / 100) / 10 := by ring
      exact heq.le
    _ ≤ (Real.sqrt ((u ^ 2 / 6) / 100) / 4) / 10 := by
      exact div_le_div_of_nonneg_right hquarter (by norm_num)
    _ ≤ Real.sqrt ((u ^ 2 / 6) / 100) / 8 := by
      have hs := Real.sqrt_nonneg ((u ^ 2 / 6) / 100)
      nlinarith

#print axioms eventually_scaledFactorialChordActualScoreError_le_scheduledNodeMargin

end

end MMNNTrain
