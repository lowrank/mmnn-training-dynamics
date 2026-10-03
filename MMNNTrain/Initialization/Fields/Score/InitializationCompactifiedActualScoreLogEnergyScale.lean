import MMNNTrain.Initialization.Fields.Score.InitializationCompactifiedActualScoreSharedEnergyLogAmplitudeTail
import MMNNTrain.Initialization.EntryEvent.InitializationFullEntryResidualLogarithmicRadiusBound
import MMNNTrain.Initialization.Fields.AdaptedGrids.InitializationKernelAdaptedChordActualScoreTail

/-!
# Logarithmic common-energy ceiling for the literal score atlas

The scheduled shared event uses a logarithmic standardized-amplitude cap.
Together with the existing residual-radius estimate, this gives an explicit
fourth-power logarithmic energy ceiling, rather than the old width-power cap.
-/

namespace MMNNTrain

open Filter

noncomputable section

/-- The exact logarithmic rank, including its ceiling, costs at most a factor
two over the intended logarithmic power. -/
theorem eventually_logarithmicHiddenRank_le_two_log_pow
    {R : ℝ} (hR : 0 ≤ R) :
    ∀ᶠ n : ℕ in atTop,
      (logarithmicHiddenRank R n : ℝ) ≤ 2 * (Real.log (n : ℝ)) ^ R := by
  have hlog : Tendsto (fun n : ℕ ↦ Real.log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [hlog.eventually (eventually_ge_atTop 1)] with n hn
  have hpow : 1 ≤ (Real.log (n : ℝ)) ^ R := Real.one_le_rpow hn hR
  have hceil : (logarithmicHiddenRank R n : ℝ) <
      (Real.log (n : ℝ)) ^ R + 1 := by
    unfold logarithmicHiddenRank
    exact Nat.ceil_lt_add_one (Real.rpow_nonneg (by linarith) _)
  linarith

#print axioms eventually_logarithmicHiddenRank_le_two_log_pow

/-- The shared event's upper coefficient-energy parameter is at most a fixed
fourth power of `log n`; the same estimate controls the residual scale. -/
theorem eventually_sharedActualScore_logAmplitude_energyCeiling_le_log_pow
    {R D : ℝ} (hD : 0 ≤ D) (target : RealTrigPolynomial) :
    ∀ᶠ n : ℕ in atTop,
      let r := logarithmicHiddenRank R n
      let B := fullEntryGaussianTrainableThreshold n r
        (logarithmicTailTolerance n (D + 5))
      let residualCap := B + target.coefficientSum +
        frozenResidualNormLogarithmicRadius n (D + 3)
      let C := D + 6 + target.coefficientSum
      let ell := Real.log (n : ℝ)
      1 ≤ ell ∧ 0 ≤ residualCap ∧ residualCap ≤ C * ell ∧
        1 + residualCap ≤ (C + 1) * ell ∧
        ell ^ 2 * residualCap ^ 2 ≤ C ^ 2 * ell ^ 4 := by
  have hresidual := eventually_fullEntryResidualRadius_le_log
    (R := R) target (show 0 ≤ D + 5 by linarith)
      (show 0 ≤ D + 3 by linarith)
  have hlog : Tendsto (fun n : ℕ ↦ Real.log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [hresidual, hlog.eventually (eventually_ge_atTop 1)]
    with n hresidual hlog
  dsimp only
  let ell := Real.log (n : ℝ)
  let C := D + 6 + target.coefficientSum
  let residualCap := fullEntryGaussianTrainableThreshold n
      (logarithmicHiddenRank R n) (logarithmicTailTolerance n (D + 5)) +
    target.coefficientSum + frozenResidualNormLogarithmicRadius n (D + 3)
  have hB : 0 ≤ fullEntryGaussianTrainableThreshold n
      (logarithmicHiddenRank R n) (logarithmicTailTolerance n (D + 5)) :=
    Real.sqrt_nonneg _
  have hresNonneg : 0 ≤ residualCap :=
    add_nonneg (add_nonneg hB target.coefficientSum_nonneg)
      (frozenResidualNormLogarithmicRadius_nonneg n (D + 3))
  have hcap : residualCap ≤ C * ell := by
    simpa only [residualCap, C, ell, show 3 + target.coefficientSum + (D + 3) =
      D + 6 + target.coefficientSum by ring] using hresidual
  have hC : 0 ≤ C := by
    dsimp only [C]
    linarith [target.coefficientSum_nonneg]
  have hcapOne : 1 + residualCap ≤ (C + 1) * ell := by
    nlinarith
  have henergy : ell ^ 2 * residualCap ^ 2 ≤ C ^ 2 * ell ^ 4 := by
    have hsq : residualCap ^ 2 ≤ (C * ell) ^ 2 :=
      (sq_le_sq₀ hresNonneg (mul_nonneg hC (by linarith))).mpr hcap
    nlinarith [mul_nonneg (sq_nonneg ell) (sub_nonneg.mpr hsq)]
  exact ⟨hlog, hresNonneg, hcap, hcapOne, henergy⟩

#print axioms eventually_sharedActualScore_logAmplitude_energyCeiling_le_log_pow

/-- The shared lower-energy parameter loses only one additional logarithmic
power to the residual-radius denominator. -/
theorem eventually_sharedActualScore_energyFloorRadius_log_lower
    {R D : ℝ} (hD : 0 ≤ D) (target : RealTrigPolynomial) :
    ∀ᶠ n : ℕ in atTop,
      let r := logarithmicHiddenRank R n
      let B := fullEntryGaussianTrainableThreshold n r
        (logarithmicTailTolerance n (D + 5))
      let residualCap := B + target.coefficientSum +
        frozenResidualNormLogarithmicRadius n (D + 3)
      let C := D + 6 + target.coefficientSum
      let ell := Real.log (n : ℝ)
      let q := logarithmicTailTolerance n (D + 2)
      let u := q / (8 * (1 + residualCap))
      q / (8 * (C + 1) * ell) ≤ u := by
  have hscale := eventually_sharedActualScore_logAmplitude_energyCeiling_le_log_pow
    (R := R) hD target
  filter_upwards [hscale, eventually_gt_atTop 1] with n hscale hn
  dsimp only at hscale ⊢
  let ell := Real.log (n : ℝ)
  let C := D + 6 + target.coefficientSum
  let residualCap := fullEntryGaussianTrainableThreshold n
      (logarithmicHiddenRank R n) (logarithmicTailTolerance n (D + 5)) +
    target.coefficientSum + frozenResidualNormLogarithmicRadius n (D + 3)
  let q := logarithmicTailTolerance n (D + 2)
  have hq : 0 < q := logarithmicTailTolerance_pos hn (D + 2)
  have hdenom : 0 < 8 * (1 + residualCap) := by
    have := hscale.2.1
    positivity
  have hdenomUpper : 8 * (1 + residualCap) ≤ 8 * (C + 1) * ell := by
    have := hscale.2.2.2.1
    nlinarith
  have hdenomBig : 0 < 8 * (C + 1) * ell := lt_of_lt_of_le hdenom hdenomUpper
  apply (div_le_div_iff₀ hdenomBig hdenom).2
  nlinarith [mul_nonneg hq.le (sub_nonneg.mpr hdenomUpper)]

#print axioms eventually_sharedActualScore_energyFloorRadius_log_lower

/-- A lower bound for the explicit atlas sigma from logarithmic radius, rank,
and upper-energy estimates. This scalar lemma keeps the eventual schedule
separate from the rational inequality. -/
theorem compactifiedChordActualScorePolynomialSigma_ge_of_log_bounds
    {r : ℕ} {u energyCeiling q ell C R : ℝ}
    (hr : 1 ≤ r) (hell : 1 ≤ ell) (hC : 0 ≤ C)
    (hq : 0 ≤ q) (hu : q / (8 * (C + 1) * ell) ≤ u)
    (henergy : 0 < energyCeiling)
    (henergyUpper : energyCeiling ≤ C ^ 2 * ell ^ 4)
    (hrank : (r : ℝ) ≤ 2 * ell ^ R) :
    (q / (8 * (C + 1) * ell)) ^ 5 /
        (1000000 * (2 * ell ^ R) * (C ^ 2 * ell ^ 4) ^ 2) ≤
      compactifiedChordActualScorePolynomialSigma r u energyCeiling := by
  have hellPos : 0 < ell := by linarith
  have hlowerNonneg : 0 ≤ q / (8 * (C + 1) * ell) := by positivity
  have huNonneg : 0 ≤ u := hlowerNonneg.trans hu
  have hEupperNonneg : 0 ≤ C ^ 2 * ell ^ 4 := by positivity
  have hEsq : energyCeiling ^ 2 ≤ (C ^ 2 * ell ^ 4) ^ 2 :=
    (sq_le_sq₀ henergy.le hEupperNonneg).mpr henergyUpper
  have hnum : (q / (8 * (C + 1) * ell)) ^ 5 ≤ u ^ 5 :=
    pow_le_pow_left₀ hlowerNonneg hu _
  have hrReal : (0 : ℝ) < r := by exact_mod_cast hr
  have hdenom : 0 < 1000000 * (r : ℝ) * energyCeiling ^ 2 := by positivity
  have hdenomUpper :
      1000000 * (r : ℝ) * energyCeiling ^ 2 ≤
        1000000 * (2 * ell ^ R) * (C ^ 2 * ell ^ 4) ^ 2 := by
    gcongr
  have hdenomBig : 0 < 1000000 * (2 * ell ^ R) * (C ^ 2 * ell ^ 4) ^ 2 :=
    hdenom.trans_le hdenomUpper
  unfold compactifiedChordActualScorePolynomialSigma
  apply (div_le_div_iff₀ hdenomBig hdenom).2
  calc
    (q / (8 * (C + 1) * ell)) ^ 5 *
        (1000000 * (r : ℝ) * energyCeiling ^ 2) ≤
      u ^ 5 * (1000000 * (r : ℝ) * energyCeiling ^ 2) :=
        mul_le_mul_of_nonneg_right hnum hdenom.le
    _ ≤ u ^ 5 * (1000000 * (2 * ell ^ R) * (C ^ 2 * ell ^ 4) ^ 2) :=
      mul_le_mul_of_nonneg_left hdenomUpper (pow_nonneg huNonneg _)

#print axioms compactifiedChordActualScorePolynomialSigma_ge_of_log_bounds

/-- The actual scheduled atlas sigma has an explicit inverse-logarithmic
lower witness, with no width-power loss. -/
theorem eventually_sharedActualScore_polynomialSigma_log_lower
    {R D : ℝ} (hR : 2 ≤ R) (hD : 0 ≤ D) (target : RealTrigPolynomial) :
    ∀ᶠ n : ℕ in atTop,
      let r := logarithmicHiddenRank R n
      let B := fullEntryGaussianTrainableThreshold n r
        (logarithmicTailTolerance n (D + 5))
      let residualCap := B + target.coefficientSum +
        frozenResidualNormLogarithmicRadius n (D + 3)
      let C := D + 6 + target.coefficientSum
      let ell := Real.log (n : ℝ)
      let q := logarithmicTailTolerance n (D + 2)
      let u := q / (8 * (1 + residualCap))
      let energyCeiling := ell ^ 2 * residualCap ^ 2
      (q / (8 * (C + 1) * ell)) ^ 5 /
          (1000000 * (2 * ell ^ R) * (C ^ 2 * ell ^ 4) ^ 2) ≤
        compactifiedChordActualScorePolynomialSigma r u energyCeiling := by
  have hscale := eventually_sharedActualScore_logAmplitude_energyCeiling_le_log_pow
    (R := R) hD target
  have hu := eventually_sharedActualScore_energyFloorRadius_log_lower
    (R := R) hD target
  have hrank := eventually_logarithmicHiddenRank_le_two_log_pow
    (R := R) (by linarith : 0 ≤ R)
  have hrankPos := (tendsto_logarithmicHiddenRank_atTop (by linarith : 0 < R)).eventually
    (eventually_ge_atTop 1)
  filter_upwards [hscale, hu, hrank, hrankPos, eventually_gt_atTop 1]
    with n hscale hu hrank hrankPos hn
  dsimp only at hscale hu ⊢
  let ell := Real.log (n : ℝ)
  let C := D + 6 + target.coefficientSum
  let residualCap := fullEntryGaussianTrainableThreshold n
      (logarithmicHiddenRank R n) (logarithmicTailTolerance n (D + 5)) +
    target.coefficientSum + frozenResidualNormLogarithmicRadius n (D + 3)
  let q := logarithmicTailTolerance n (D + 2)
  let u := q / (8 * (1 + residualCap))
  let energyCeiling := ell ^ 2 * residualCap ^ 2
  have hloglog : 0 ≤ Real.log ell := Real.log_nonneg hscale.1
  have hradiusPos : 0 < frozenResidualNormLogarithmicRadius n (D + 3) := by
    unfold frozenResidualNormLogarithmicRadius
    apply Real.sqrt_pos.2
    have hmul : 0 ≤ (D + 3) * Real.log ell :=
      mul_nonneg (by linarith) hloglog
    nlinarith
  have hB : 0 ≤ fullEntryGaussianTrainableThreshold n
      (logarithmicHiddenRank R n) (logarithmicTailTolerance n (D + 5)) :=
    Real.sqrt_nonneg _
  have hresPos : 0 < residualCap := by
    dsimp only [residualCap]
    linarith [target.coefficientSum_nonneg]
  have henergyPos : 0 < energyCeiling := by
    dsimp only [energyCeiling]
    exact mul_pos (sq_pos_of_pos (by linarith : 0 < ell)) (sq_pos_of_pos hresPos)
  exact compactifiedChordActualScorePolynomialSigma_ge_of_log_bounds
    hrankPos hscale.1 (by linarith [target.coefficientSum_nonneg])
    (logarithmicTailTolerance_pos hn (D + 2)).le hu henergyPos
    hscale.2.2.2.2 hrank

#print axioms eventually_sharedActualScore_polynomialSigma_log_lower

end

end MMNNTrain
