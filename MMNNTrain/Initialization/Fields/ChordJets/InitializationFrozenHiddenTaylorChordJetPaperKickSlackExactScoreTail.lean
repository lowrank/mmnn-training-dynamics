import MMNNTrain.Initialization.Fields.ChordJets.InitializationFrozenHiddenTaylorChordJetScheduledExactScoreSmallTail
import MMNNTrain.Initialization.Fields.ChordJets.InitializationFrozenHiddenTaylorChordJetScheduledGaussianCharge
import MMNNTrain.Initialization.Fields.ChordJets.InitializationFrozenHiddenTaylorChordJetScheduledSharedTotalAmplitudeUniformLogEvent
import MMNNTrain.Initialization.Fields.ChordJets.InitializationFrozenHiddenTaylorChordJetScheduledMeshSlack
import MMNNTrain.Initialization.Fields.FrozenTaylor.InitializationFrozenHiddenTaylorChordActualScoreErrorSchedule
import MMNNTrain.Initialization.Fields.Score.InitializationCompactifiedActualScoreSharedEnergyBand
import MMNNTrain.Initialization.Fields.ChordJets.InitializationFrozenHiddenTaylorChordJetSharedTotalAmplitudeEnergyEvent
import MMNNTrain.Initialization.Fields.AdaptedGrids.InitializationKernelAdaptedChordExactEnergyBudget
import MMNNTrain.Initialization.Fields.AdaptedGrids.InitializationKernelAdaptedChordSharedLogarithmicTail
import MMNNTrain.Initialization.EntryEvent.InitializationFullEntryGaussianBudgetLogarithmicRank
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Chord exact-score tail at the paper kick scale

The generic quarter-rank coefficient-energy budget has a free exponent.  We
spend a small part of the paper's admissible exponent slack there, then reuse
the selected-normal chart and its existing mesh/Taylor estimates.  The choice
`δ_exp = 3/4` is allowed by the TeX hypothesis `0 < δ_exp < 1`.
-/

namespace MMNNTrain

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal

noncomputable section

private noncomputable def paperKickSlackEnergyExponent (D : ℝ) : ℝ :=
  D / 3 + 11 / 32

/-- The exponent surplus dominates the fixed residual-cap denominator. -/
private theorem eventually_paperKickSlackScore_radius_margin
    {R D : ℝ} (hD : 0 ≤ D) (target : RealTrigPolynomial) :
    ∀ᶠ n : ℕ in atTop,
      let r := logarithmicHiddenRank R n
      let B := fullEntryGaussianTrainableThreshold n r
        (logarithmicTailTolerance n (D + 5))
      let cap := B + target.coefficientSum +
        frozenResidualNormLogarithmicRadius n (D + 3)
      let u := logarithmicTailTolerance n (paperKickSlackEnergyExponent D) /
        (8 * (1 + cap))
      logarithmicTailTolerance n (D / 3 + 3 / 8) / 40 < u / 200 := by
  let p : ℝ := 1 / 64
  let K : ℝ := D / 3 + 3 / 8
  let E : ℝ := paperKickSlackEnergyExponent D
  let C : ℝ := 2 * (D + 3 + 1 / 3) + 5 + target.coefficientSum
  have hC : 0 < C := by
    dsimp [C]
    linarith [target.coefficientSum_nonneg]
  have hlog : Tendsto (fun n : ℕ ↦ Real.log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hloglog := (isLittleO_log_rpow_atTop
    (by norm_num : (0 : ℝ) < 1 / 64)).comp_tendsto hlog
  have hpower := (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 64)).comp hlog
  have hB := eventually_fullEntryGaussianTrainableThreshold_logarithmicRank_le_two
    (R := R) (D := D + 5) (by linarith)
  filter_upwards [hloglog.eventuallyLE, hpower.eventually (eventually_ge_atTop (41 * C)),
    hB, hlog.eventually (eventually_gt_atTop 1), eventually_gt_atTop (1 : ℕ)]
    with n hloglog hpower hB hlogOne hn
  dsimp only
  let ell := Real.log (n : ℝ)
  let r := logarithmicHiddenRank R n
  let B := fullEntryGaussianTrainableThreshold n r
    (logarithmicTailTolerance n (D + 5))
  let cap := B + target.coefficientSum +
    frozenResidualNormLogarithmicRadius n (D + 3)
  let u := logarithmicTailTolerance n E / (8 * (1 + cap))
  have hell : 0 < ell := by dsimp [ell]; linarith
  have hllnonneg : 0 ≤ Real.log ell := Real.log_nonneg (by linarith)
  have hllsmall : Real.log ell ≤ ell ^ p := by
    have h : ‖Real.log ell‖ ≤ ‖ell ^ p‖ := by
      simpa only [Function.comp_apply, Real.norm_eq_abs] using hloglog
    calc
      Real.log ell = |Real.log ell| := (abs_of_nonneg hllnonneg).symm
      _ ≤ |ell ^ p| := h
      _ = ell ^ p := abs_of_nonneg (Real.rpow_nonneg (by linarith) p)
  have hellge : 1 ≤ ell := by
    dsimp only [ell]
    exact hlogOne.le
  have hpone : 1 ≤ ell ^ p := by
    rw [show (1 : ℝ) = ell ^ (0 : ℝ) by simp]
    exact Real.rpow_le_rpow_of_exponent_le hellge (by norm_num)
  have hresSq := frozenResidualNormLogarithmicRadius_sq
    (n := n) (D := D + 3) (by linarith) hlogOne
  have hresSqBound :
      frozenResidualNormLogarithmicRadius n (D + 3) ^ 2 ≤
        (2 * (D + 3 + 1 / 3)) * (ell ^ p) := by
    rw [hresSq]
    dsimp only [ell, p]
    nlinarith [hllsmall, hpone, mul_nonneg (by positivity : 0 ≤ D + 3)
      (sub_nonneg.mpr hllsmall)]
  have hresCap : frozenResidualNormLogarithmicRadius n (D + 3) ≤
      (2 * (D + 3 + 1 / 3) + 1) * (ell ^ p) := by
    have hnonneg : 0 ≤ frozenResidualNormLogarithmicRadius n (D + 3) :=
      frozenResidualNormLogarithmicRadius_nonneg n (D + 3)
    have hbaseSq : 2 * (D + 3 + 1 / 3) ≤
        (2 * (D + 3 + 1 / 3) + 1) ^ 2 := by
      nlinarith [sq_nonneg (2 * (D + 3 + 1 / 3))]
    have hx : ell ^ p ≤ (ell ^ p) ^ 2 := by
      nlinarith [sq_nonneg (ell ^ p - 1)]
    have hsqBound : 2 * (D + 3 + 1 / 3) * (ell ^ p) ≤
        ((2 * (D + 3 + 1 / 3) + 1) * (ell ^ p)) ^ 2 := by
      calc
        2 * (D + 3 + 1 / 3) * (ell ^ p) ≤
            (2 * (D + 3 + 1 / 3) + 1) ^ 2 * (ell ^ p) :=
          mul_le_mul_of_nonneg_right hbaseSq (Real.rpow_nonneg (by linarith) p)
        _ ≤ (2 * (D + 3 + 1 / 3) + 1) ^ 2 * (ell ^ p) ^ 2 :=
          mul_le_mul_of_nonneg_left hx (sq_nonneg _)
        _ = _ := by ring
    apply (Real.sqrt_le_iff).mpr
    constructor
    · positivity
    · rw [hresSq] at hresSqBound
      exact hresSqBound.trans hsqBound
  have hcap : 1 + cap ≤ C * (ell ^ p) := by
    have hB' : B ≤ 2 := by simpa only [B] using hB
    dsimp only [cap, C]
    nlinarith [target.coefficientSum_nonneg, hresCap, hpone]
  have hlogPos : 0 < ell := hell
  have hratio :
      logarithmicTailTolerance n E / logarithmicTailTolerance n K = ell ^ (1 / 32 : ℝ) := by
    dsimp only [K, E, paperKickSlackEnergyExponent]
    unfold logarithmicTailTolerance
    change (Real.log (n : ℝ) ^ (-(D / 3 + 11 / 32))) /
        (Real.log (n : ℝ) ^ (-(D / 3 + 3 / 8))) = ell ^ (1 / 32)
    rw [show Real.log (n : ℝ) = ell by rfl]
    rw [← Real.rpow_sub hell]
    rw [show -(D / 3 + 11 / 32) - (-(D / 3 + 3 / 8)) = (1 / 32 : ℝ) by ring]
  have hratioLarge : 40 * (1 + cap) < ell ^ (1 / 32 : ℝ) := by
    have hlarge : 41 * C ≤ ell ^ p := by simpa [ell, p] using hpower
    have hlargePow : ell ^ (1 / 32 : ℝ) = (ell ^ p) * (ell ^ p) := by
      have h := Real.rpow_mul_natCast hell.le p 2
      rw [show p * (2 : ℕ) = (1 / 32 : ℝ) by norm_num [p]] at h
      simpa only [p, pow_two] using h
    have hCbig : 40 < C ^ 2 := by
      dsimp only [C]
      nlinarith [target.coefficientSum_nonneg]
    have hxnonneg : 0 ≤ ell ^ p := Real.rpow_nonneg (by linarith) p
    have hCx : 40 < C * ell ^ p := by
      have hmul := mul_le_mul_of_nonneg_left hlarge hC.le
      nlinarith [hCbig]
    have hprod : 41 * C * ell ^ p ≤ (ell ^ p) ^ 2 := by
      rw [pow_two]
      exact mul_le_mul_of_nonneg_right hlarge hxnonneg
    have hcap' : 40 * (1 + cap) ≤ 40 * C * ell ^ p := by
      calc
        40 * (1 + cap) ≤ 40 * (C * ell ^ p) :=
          mul_le_mul_of_nonneg_left hcap (by norm_num)
        _ = 40 * C * ell ^ p := by ring
    calc
      40 * (1 + cap) ≤ 40 * C * ell ^ p := hcap'
      _ < 41 * C * ell ^ p := by nlinarith [hCx]
      _ ≤ (ell ^ p) ^ 2 := hprod
      _ = ell ^ (1 / 32 : ℝ) := by simpa only [pow_two] using hlargePow.symm
  have hcapNonneg : 0 ≤ cap := by
    dsimp only [cap, B]
    exact add_nonneg (add_nonneg (Real.sqrt_nonneg _) target.coefficientSum_nonneg)
      (frozenResidualNormLogarithmicRadius_nonneg n (D + 3))
  have hqPos : 0 < logarithmicTailTolerance n K :=
    logarithmicTailTolerance_pos hn K
  have hratio' :
      40 * (1 + cap) * logarithmicTailTolerance n K <
        logarithmicTailTolerance n E := by
    have hratioQ : 40 * (1 + cap) <
        logarithmicTailTolerance n E / logarithmicTailTolerance n K := by
      simpa only [hratio] using hratioLarge
    exact (lt_div_iff₀ hqPos).mp hratioQ
  have htarget : logarithmicTailTolerance n K / 40 < u / 200 := by
    dsimp only [u]
    rw [div_div]
    apply (div_lt_div_iff₀ (by norm_num : (0 : ℝ) < 40)
      (by positivity : 0 < 8 * (1 + cap) * 200)).mpr
    nlinarith [hratio']
  simpa only [K, E, u, paperKickSlackEnergyExponent] using htarget

/-- The custom energy floor has the same scheduled residual/entry caps as the
existing chart package, but uses the exponent slack needed to absorb the
residual-cap denominator at the paper score radius. -/
theorem exists_eventually_frozenChordJet_paperKickSlack_sharedTotalAmplitude_logTail
    {R D : ℝ} (hR : 2 ≤ R) (hD : 0 ≤ D) (target : RealTrigPolynomial) :
    ∃ N : ℕ, ∃ deltaEnv : ℝ, 0 < N ∧ 0 < deltaEnv ∧
      ∀ᶠ n : ℕ in atTop,
        let r := logarithmicHiddenRank R n
        let qEntry := logarithmicTailTolerance n (D + 5)
        let B := fullEntryGaussianTrainableThreshold n r qEntry
        let W := fullEntryGaussianOuterThreshold n r qEntry
        let residualCap := B + target.coefficientSum +
          frozenResidualNormLogarithmicRadius n (D + 3)
        let u := logarithmicTailTolerance n (paperKickSlackEnergyExponent D) /
          (8 * (1 + residualCap))
        ∃ M : ℕ, M = r / 4 ∧ 2 * (M + 3) < r ∧
          (initializationProbabilitySpace n r :
              Measure (InitializationCoordinate n r → ℝ))
            (initializationFrozenChordJetSharedTotalAmplitudeEnergyEvent n r M target
              (u ^ 2 / 6) (Real.log (n : ℝ)) residualCap B B W B
              (factorialCauchyAllOrderCalibrationAmplitude r (qEntry / 8)))ᶜ ≤
            ENNReal.ofReal (7 * logarithmicTailTolerance n D) := by
  obtain ⟨N, deltaEnv, hN, hdeltaEnv, hfield⟩ :=
    exists_eventually_shared_scheduledEnvironment_referenceField_tail_cubicExponent
      (R := R) (D := D + 1 / 32) (S := D + 3)
      (E := paperKickSlackEnergyExponent D) hR
      (by linarith) (by linarith)
      (by
        apply le_of_eq
        unfold paperKickSlackEnergyExponent
        ring) target
  have henergy := eventually_exactEnergy_continuumTail_of_common_goodAndField_with_scales
    (R := R) (D := D) (D₁ := D + 5) (D₂ := D + 3)
    (E := paperKickSlackEnergyExponent D) (C := D + 1 / 32) target
    (by linarith) (by linarith) (by linarith) (by linarith)
  have hfull := eventually_fullEntryGaussianFailureBudget_sharedQuantile_logarithmicRank_le
    (show 0 < R by linarith) (show 0 < D + 5 by linarith)
  have hcoord := eventually_logAmplitude_coordinateFailure_lt_logarithmicTailTolerance hD
  have hphysical := eventually_natCast_pow_mul_exp_neg_mul_lt_logarithmicTailTolerance
    1 (1 / 4) D 0 (by norm_num) (by norm_num) hD
  have htol := eventually_logarithmicTailTolerance_lt
    (show 0 < D + 5 by linarith) (by norm_num : (0 : ℝ) < 1)
  have hlog : Tendsto (fun n : ℕ ↦ Real.log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hlogLarge := hlog.eventually (eventually_gt_atTop 1)
  refine ⟨N, deltaEnv, hN, hdeltaEnv, ?_⟩
  filter_upwards [hfield, henergy, hfull, hcoord, hphysical, htol, hlogLarge,
    eventually_gt_atTop (1 : ℕ)]
    with n hfield henergy hfull hcoord hphysical htol hlogLarge hn
  obtain ⟨M, hquarter, hwidth, hgood, hfieldSmall⟩ := hfield
  let r := logarithmicHiddenRank R n
  let q0 := logarithmicTailTolerance n D
  let q3 := logarithmicTailTolerance n (D + 3)
  let q5 := logarithmicTailTolerance n (D + 5)
  let B := fullEntryGaussianTrainableThreshold n r q5
  let W := fullEntryGaussianOuterThreshold n r q5
  let residualCap := B + target.coefficientSum +
    frozenResidualNormLogarithmicRadius n (D + 3)
  let u := logarithmicTailTolerance n (paperKickSlackEnergyExponent D) /
    (8 * (1 + residualCap))
  have hlogOne : 1 ≤ Real.log (n : ℝ) := by linarith
  have htolAnti {a b : ℝ} (hab : a ≤ b) :
      logarithmicTailTolerance n b ≤ logarithmicTailTolerance n a := by
    unfold logarithmicTailTolerance
    exact Real.rpow_le_rpow_of_exponent_le hlogOne (by linarith)
  have hq0 : 0 ≤ q0 := (logarithmicTailTolerance_pos hn D).le
  have hq3 : q3 ≤ q0 := htolAnti (by linarith)
  have hq5 : q5 ≤ q0 := htolAnti (by linarith)
  have hq5pos : 0 < q5 := logarithmicTailTolerance_pos hn (D + 5)
  have hdelta : 0 < q5 / 8 := by positivity
  have hdeltaSmall : q5 / 8 ≤ 20 * (r : ℝ) := by
    have hr : 1 ≤ (r : ℝ) := by
      exact_mod_cast (show 1 ≤ r by omega)
    have hq5le : q5 ≤ 1 := by simpa only [q5] using htol.le
    dsimp only [q5]
    nlinarith
  have hB : 0 ≤ B := Real.sqrt_nonneg _
  have hW : 0 ≤ W := Real.sqrt_nonneg _
  have hfieldGood : scheduledAdaptedChordGoodEnvironmentFailure n r M N deltaEnv B ≤
      ENNReal.ofReal q3 := by
    simpa only [r, B, q3, q5, show D + 3 + 2 = D + 5 by ring] using hgood.le
  have henergySmall :
      (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
        {z | ∃ p : CompactifiedChordEndpoint,
          compactifiedChordConditionalCoefficientEnergy n r M target p.1.1 p.1.2
            (nonAmplitudeEnvironmentTuple n r z)
            (initializationStandardizedOutputAmplitudeEuclideanVector n r z) ≤ u ^ 2 / 6} ≤
        ENNReal.ofReal q0 := by
    have hfieldSmall' :
        (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
          {z | ∃ p : CompactifiedChordEndpoint,
            ‖frozenReferenceCosineCompactifiedField n r M
              (nonAmplitudeEnvironmentTuple n r z) target
              (initializationStandardizedOutputAmplitudeEuclideanVector n r z) p‖ ≤ u} ≤
          ENNReal.ofReal (logarithmicTailTolerance n (D + 1 / 32)) := by
      simpa only [r, B, q5, residualCap, u, paperKickSlackEnergyExponent,
        show D + 3 + 2 = D + 5 by ring] using
        hfieldSmall.le
    have h := henergy M N deltaEnv hfieldGood hfieldSmall'
    dsimp only [r, B, residualCap, u, q0, q5,
      paperKickSlackEnergyExponent] at h ⊢
    exact h.le
  have hlogpos : 1 < Real.log (n : ℝ) := by linarith
  have hband := measure_sharedActualScoreEnergyBand_compl_le_of_goodEnvironment
    (n := n) (r := r) (M := M) (N := N) (by omega) (by omega) target
    (u ^ 2 / 6) (Real.log (n : ℝ)) B B W B deltaEnv B (D + 3)
    hdelta hdeltaSmall (by linarith) hB hB hW hB hB (by linarith) hlogpos
    henergySmall
  have haug := measure_initializationFrozenChordJetSharedTotalAmplitudeEnergyEvent_compl_le
    n r M (by omega) target (u ^ 2 / 6) (Real.log (n : ℝ)) residualCap B B W B
      (factorialCauchyAllOrderCalibrationAmplitude r (q5 / 8))
  let c := ∑ _k : Fin n, 2 * Real.exp (-(Real.log (n : ℝ)) ^ 2 / (2 * (1 / 3 : ℝ)))
  let f := fullEntryGaussianFailureBudget n r B B W B + q5 / 8
  let e := Real.exp (-(n : ℝ) / 4)
  have hc : c ≤ q0 := by simpa only [c, q0, q3] using hcoord.le
  have he : e ≤ q0 := by
    have hh : e < q0 := by
      simpa only [e, q0, one_mul, pow_zero, mul_one,
        show -(n : ℝ) / 4 = -(1 / 4 : ℝ) * (n : ℝ) by ring] using hphysical
    exact hh.le
  have hf : f ≤ 2 * q0 := by
    have hh : fullEntryGaussianFailureBudget n r B B W B ≤ q5 := by
      simpa only [r, B, W, q5] using hfull
    dsimp only [f]
    have hq5nonneg : 0 ≤ q5 := hq5pos.le
    have hq5over8 : q5 / 8 ≤ q0 := by nlinarith [hq5]
    linarith
  have hband' :
      (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
        (initializationCompactifiedActualScoreSharedEnergyBandEvent n r M target
          (u ^ 2 / 6) (Real.log (n : ℝ)) residualCap B B W B
          (factorialCauchyAllOrderCalibrationAmplitude r (q5 / 8)))ᶜ ≤
        ENNReal.ofReal q0 + ENNReal.ofReal c +
          (ENNReal.ofReal q3 + ENNReal.ofReal q3) + ENNReal.ofReal f := by
    calc
      _ ≤ ENNReal.ofReal q0 + ENNReal.ofReal c +
          (scheduledAdaptedChordGoodEnvironmentFailure n r M N deltaEnv B +
            ENNReal.ofReal q3) + ENNReal.ofReal f := by
        simpa only [r, B, W, q0, q3, q5, c, f, residualCap] using hband
      _ ≤ ENNReal.ofReal q0 + ENNReal.ofReal c +
          (ENNReal.ofReal q3 + ENNReal.ofReal q3) + ENNReal.ofReal f := by
        gcongr
  have hcharge : ENNReal.ofReal q0 + ENNReal.ofReal c +
      (ENNReal.ofReal q3 + ENNReal.ofReal q3) + ENNReal.ofReal f + ENNReal.ofReal e ≤
      ENNReal.ofReal (7 * q0) := by
    have hsum : q0 + c + (q3 + q3) + f + e ≤ 7 * q0 := by
      have hq3nonneg : 0 ≤ q3 := (logarithmicTailTolerance_pos hn (D + 3)).le
      nlinarith [hc, he, hf, hq3]
    have hc0 : 0 ≤ c := by dsimp only [c]; positivity
    have hq30 : 0 ≤ q3 := (logarithmicTailTolerance_pos hn (D + 3)).le
    have hf0 : 0 ≤ f := by
      dsimp only [f]
      exact add_nonneg (fullEntryGaussianFailureBudget_nonneg n r B B W B)
        (div_nonneg hq5pos.le (by norm_num))
    have he0 : 0 ≤ e := Real.exp_pos _ |>.le
    rw [← ENNReal.ofReal_add hq0 hc0, ← ENNReal.ofReal_add hq30 hq30,
      ← ENNReal.ofReal_add (add_nonneg hq0 hc0) (add_nonneg hq30 hq30),
      ← ENNReal.ofReal_add
        (add_nonneg (add_nonneg hq0 hc0) (add_nonneg hq30 hq30)) hf0,
      ← ENNReal.ofReal_add
        (add_nonneg (add_nonneg (add_nonneg hq0 hc0) (add_nonneg hq30 hq30)) hf0) he0]
    exact ENNReal.ofReal_le_ofReal hsum
  have hcomplement :
      (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
        (initializationFrozenChordJetSharedTotalAmplitudeEnergyEvent n r M target
          (u ^ 2 / 6) (Real.log (n : ℝ)) residualCap B B W B
          (factorialCauchyAllOrderCalibrationAmplitude r (q5 / 8)))ᶜ ≤
        ENNReal.ofReal (7 * q0) := by
    calc
      (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
        (initializationFrozenChordJetSharedTotalAmplitudeEnergyEvent n r M target
          (u ^ 2 / 6) (Real.log (n : ℝ)) residualCap B B W B
          (factorialCauchyAllOrderCalibrationAmplitude r (q5 / 8)))ᶜ ≤
        (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
          (initializationCompactifiedActualScoreSharedEnergyBandEvent n r M target
            (u ^ 2 / 6) (Real.log (n : ℝ)) residualCap B B W B
            (factorialCauchyAllOrderCalibrationAmplitude r (q5 / 8)))ᶜ + ENNReal.ofReal e := by
        simpa only [e] using haug
      _ ≤ ENNReal.ofReal q0 + ENNReal.ofReal c +
        (ENNReal.ofReal q3 + ENNReal.ofReal q3) + ENNReal.ofReal f + ENNReal.ofReal e :=
        add_le_add hband' le_rfl
      _ ≤ ENNReal.ofReal (7 * q0) := hcharge
  refine ⟨M, ?_, ?_, hcomplement⟩
  · simpa only [r] using hquarter
  · simpa only [r] using hwidth

/-- The exact compactified chord score is small at the TeX kick radius only
with the usual `9 (log n)^(-D)` charge.  This is the q_{x,y} branch of
`lem: exact kick lower`; the separate point-kernel branch is not included. -/
theorem exists_eventually_compactifiedExactScoreEndpointSmallEvent_le_paperKickSlackRadius
    {R D : ℝ} (hR : 2 ≤ R) (hD : 0 ≤ D) (target : RealTrigPolynomial) :
    ∃ N₀ : ℕ, ∃ deltaEnv : ℝ, 0 < N₀ ∧ 0 < deltaEnv ∧
      ∀ᶠ n : ℕ in atTop,
        let r := logarithmicHiddenRank R n
        (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
          (compactifiedExactScoreEndpointSmallEvent target
            (logarithmicTailTolerance n (D / 3 + 3 / 8) / 40)) ≤
          ENNReal.ofReal (9 * logarithmicTailTolerance n D) := by
  obtain ⟨N₀, deltaEnv, hN₀, hdeltaEnv, hshared⟩ :=
    exists_eventually_frozenChordJet_paperKickSlack_sharedTotalAmplitude_logTail
      hR hD target
  have hgaussian := eventually_frozenChordJet_chart_add_gridGaussianCharge_lt hR hD
  have huniform := eventually_frozenChordJet_scheduledSharedTotalAmplitude_uniformLogEvent
    (by linarith : 0 < R) hD target
  have hmesh := eventually_scheduledChordJet_widthCutoffMesh_marginSlack hR hD target
  have herror := eventually_scaledFactorialChordActualScoreError_le_scheduledNodeMargin
    hR hD target
  have hcalibration := eventually_frozenChordJet_scheduledEnergyCalibration
    (R := R) hD target
  have hqSmall := eventually_logarithmicTailTolerance_lt
    (show 0 < D + 5 by linarith) (by norm_num : (0 : ℝ) < 1)
  have hlog : Tendsto (fun n : ℕ ↦ Real.log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hscoreMargin := eventually_paperKickSlackScore_radius_margin (R := R) hD target
  refine ⟨N₀, deltaEnv, hN₀, hdeltaEnv, ?_⟩
  filter_upwards [hshared, hgaussian, huniform, hmesh, herror, hcalibration,
    hqSmall, hlog.eventually (eventually_ge_atTop 1), hscoreMargin,
    eventually_gt_atTop 1]
      with n hshared hgaussian huniform hmesh herror hcalibration hqSmall hlog
        hscoreMargin hn
  dsimp only at hshared hgaussian huniform hmesh herror hcalibration hscoreMargin ⊢
  let r := logarithmicHiddenRank R n
  let N := initializationOuterFeatureMatrixFiberGaussianChordReferenceMeshResolutionChoice
    n r (n : ℝ) 1
  let q := logarithmicTailTolerance n (D + 5)
  let B := fullEntryGaussianTrainableThreshold n r q
  let W := fullEntryGaussianOuterThreshold n r q
  let L := factorialCauchyAllOrderCalibrationAmplitude r (q / 8)
  let residualCap := B + target.coefficientSum +
    frozenResidualNormLogarithmicRadius n (D + 3)
  let uOld := logarithmicTailTolerance n (D + 2) / (8 * (1 + residualCap))
  let u := logarithmicTailTolerance n (paperKickSlackEnergyExponent D) /
    (8 * (1 + residualCap))
  let energyFloorOld := uOld ^ 2 / 6
  let energyFloor := u ^ 2 / 6
  let rootOld := Real.sqrt (energyFloorOld / 100)
  let root := Real.sqrt (energyFloor / 100)
  let K := frozenChordJetScheduledEnergyConstant target D *
    Real.log (Real.log (n : ℝ)) + 1
  obtain ⟨M, hM, hwidth, hsharedCharge⟩ := hshared
  have hnPos : 0 < n := huniform.1.1
  have hrPos : 0 < r := huniform.1.2
  have hNPos : 0 < N :=
    initializationOuterFeatureMatrixFiberGaussianChordReferenceMeshResolutionChoice_pos
      n r (n : ℝ) 1
  have hqPos : 0 < q := logarithmicTailTolerance_pos hn (D + 5)
  have hqOne : q ≤ 1 := hqSmall.le
  have hB : 0 ≤ B := Real.sqrt_nonneg _
  have hW : 0 ≤ W := Real.sqrt_nonneg _
  have hcenter : 1 ≤ ((n : ℝ) + 1) * B :=
    fullEntryGaussianTrainableThreshold_center (by omega : 1 ≤ n) hqPos hqOne
  have hL : 1 ≤ L := by
    apply one_le_factorialCauchyAllOrderCalibrationAmplitude (by omega : r ≠ 0)
      (by positivity : 0 < q / 8)
    have hrReal : (1 : ℝ) ≤ r := by exact_mod_cast hrPos
    linarith
  have hC : 0 ≤ frozenChordJetScheduledEnergyConstant target D :=
    frozenChordJetScheduledEnergyConstant_nonneg target hD
  have hloglog : 0 ≤ Real.log (Real.log (n : ℝ)) := Real.log_nonneg hlog
  have hK : 0 < K := by dsimp [K]; positivity
  have hresidual : 0 ≤ residualCap := by
    dsimp [residualCap]
    exact add_nonneg (add_nonneg hB target.coefficientSum_nonneg)
      (frozenResidualNormLogarithmicRadius_nonneg n (D + 3))
  have huOldPos : 0 < uOld := by
    dsimp [uOld]
    exact div_pos (logarithmicTailTolerance_pos hn (D + 2)) (by positivity)
  have huPos : 0 < u := by
    dsimp [u]
    exact div_pos (logarithmicTailTolerance_pos hn
      (paperKickSlackEnergyExponent D)) (by positivity)
  have hfloor : 0 < energyFloor := by dsimp [energyFloor]; positivity
  have hrootOldNonneg : 0 ≤ rootOld := Real.sqrt_nonneg _
  have hrootNonneg : 0 ≤ root := Real.sqrt_nonneg _
  have hlogOne : 1 ≤ Real.log (n : ℝ) := by linarith
  have htolScale : logarithmicTailTolerance n (D + 2) ≤
      logarithmicTailTolerance n (paperKickSlackEnergyExponent D) := by
    unfold logarithmicTailTolerance
    apply Real.rpow_le_rpow_of_exponent_le hlogOne
    dsimp [paperKickSlackEnergyExponent]
    linarith
  have huScale : uOld ≤ u := by
    dsimp only [uOld, u]
    exact div_le_div_of_nonneg_right htolScale (by positivity)
  have hrootScale : rootOld ≤ root := by
    dsimp only [rootOld, root, energyFloorOld, energyFloor]
    apply Real.sqrt_le_sqrt
    nlinarith [huScale, huOldPos.le, huPos.le]
  have hscoreFloor : logarithmicTailTolerance n (D / 3 + 3 / 8) / 40 < u / 200 := by
    simpa only [u, paperKickSlackEnergyExponent] using hscoreMargin
  have hrootSmall : u / 200 ≤ root / 8 := by
    have h := u_div_hundred_le_quarter_sqrt_nodeEnergyFloor huPos.le
    dsimp only [root, energyFloor] at h ⊢
    linarith
  have hscoreRadius : logarithmicTailTolerance n (D / 3 + 3 / 8) / 40 <
      root / 4 - Real.sqrt (r : ℝ) *
        initializationFullEntryScaledFactorialCauchyHiddenTaylorScoreComparisonEnvelope
          n r M B L W B (B + target.coefficientSum) 1 := by
    have herrOld : Real.sqrt (r : ℝ) *
        initializationFullEntryScaledFactorialCauchyHiddenTaylorScoreComparisonEnvelope
          n r M B L W B (B + target.coefficientSum) 1 ≤ rootOld / 8 := by
      subst M
      simpa only [r, B, W, L, residualCap, uOld, energyFloorOld, q,
        rootOld] using herror
    have herr : Real.sqrt (r : ℝ) *
        initializationFullEntryScaledFactorialCauchyHiddenTaylorScoreComparisonEnvelope
          n r M B L W B (B + target.coefficientSum) 1 ≤ root / 8 :=
      herrOld.trans (div_le_div_of_nonneg_right hrootScale (by norm_num))
    linarith
  have hmesh' : Real.log (n : ℝ) * (4 / (N : ℝ)) ≤ root - root / 4 := by
    have h := hmesh
    change Real.log (n : ℝ) * (4 / (N : ℝ)) ≤ rootOld / 2 - rootOld / 4 at h
    linarith
  have htail := measure_compactifiedExactScoreEndpointSmallEvent_le_chordJetRankTail
    (amplitudeCap := Real.log (n : ℝ)) (margin := root / 4)
    (scoreRadius := logarithmicTailTolerance n (D / 3 + 3 / 8) / 40)
    target hnPos hrPos hNPos hwidth hK hL hcenter hB hB hW hB hfloor
      hresidual hcalibration huniform.2.1 hmesh' hscoreRadius
  have htail' :
      (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
        (compactifiedExactScoreEndpointSmallEvent target
          (logarithmicTailTolerance n (D / 3 + 3 / 8) / 40)) ≤
      ENNReal.ofReal (7 * logarithmicTailTolerance n D) +
        (ENNReal.ofReal (Real.exp (-(r : ℝ))) +
          ((N + 1) ^ 2 : ℕ) * ENNReal.ofReal (Real.exp (-(r : ℝ) / 32))) := by
    exact htail.trans (add_le_add hsharedCharge le_rfl)
  have hqNonneg : 0 ≤ logarithmicTailTolerance n D :=
    (logarithmicTailTolerance_pos hn D).le
  have hgaussian' : Real.exp (-(r : ℝ)) +
      (((N + 1 : ℕ) : ℝ) ^ 2) * Real.exp (-(r : ℝ) / 32) <
      2 * logarithmicTailTolerance n D := by
    simpa only [r, N] using hgaussian
  have hgaussianCharge : ENNReal.ofReal (Real.exp (-(r : ℝ))) +
      ((N + 1) ^ 2 : ℕ) * ENNReal.ofReal (Real.exp (-(r : ℝ) / 32)) ≤
      ENNReal.ofReal (2 * logarithmicTailTolerance n D) := by
    rw [← ENNReal.ofReal_natCast ((N + 1) ^ 2),
      ← ENNReal.ofReal_mul (by positivity : 0 ≤ (((N + 1) ^ 2 : ℕ) : ℝ)),
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    simpa only [Nat.cast_pow, Nat.cast_add, Nat.cast_one] using hgaussian'.le
  calc
    (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
        (compactifiedExactScoreEndpointSmallEvent target
          (logarithmicTailTolerance n (D / 3 + 3 / 8) / 40)) ≤
        ENNReal.ofReal (7 * logarithmicTailTolerance n D) +
          (ENNReal.ofReal (Real.exp (-(r : ℝ))) +
            ((N + 1) ^ 2 : ℕ) * ENNReal.ofReal (Real.exp (-(r : ℝ) / 32))) := htail'
    _ ≤ ENNReal.ofReal (7 * logarithmicTailTolerance n D) +
        ENNReal.ofReal (2 * logarithmicTailTolerance n D) :=
      add_le_add le_rfl hgaussianCharge
    _ = ENNReal.ofReal (9 * logarithmicTailTolerance n D) := by
      rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
      congr 1
      ring

#print axioms
  exists_eventually_compactifiedExactScoreEndpointSmallEvent_le_paperKickSlackRadius

end

end MMNNTrain
