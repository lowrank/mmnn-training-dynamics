import MMNNTrain.Paper.ExactKickPointH10GoodEnvironmentTail
import MMNNTrain.Paper.ExactKickUpperEnvironment
import MMNNTrain.Initialization.Fields.Score.InitializationCompactifiedActualScoreLogEnergyScale

/-!
## Mathematical correspondence

Role: Paper-specific moment, environment, or chord proof step.
Mathematical content: Combines the good-environment finite-union charge with its scheduled
environment failure probability.
Lean entry: `eventually_measureReal_exactKickPointH10ScheduledTail_le`.
Manuscript references (secondary): `lem: exact kick upper`.
A supporting module is not by itself a proof of the full referenced paper statement.
-/

/-!
# Scheduled exact-kick point-score `H^10` tail

This file combines the fixed-`n` good-environment finite union with the
already scheduled environment failure probability.  The logarithmic-rank
factor in the finite union is absorbed by reserving `R + 5` additional
inverse-log powers for the point-score tail.  The environment-complement
charge remains explicit.  This is still only the point-score `H^10` tail
package; it does not assert the complete paper lemma or its later dynamical
consequences.
-/

namespace MMNNTrain

open Filter MeasureTheory Set

noncomputable section

/-- A larger inverse-log exponent absorbs the `9r` coordinate/derivative
union along logarithmic rank.  The extra five powers are a simple fixed
reserve: once `log n ≥ 2`, `18 (log n)⁻⁵ ≤ 1`. -/
private theorem eventually_nine_logarithmicRank_mul_tailTolerance_le
    {R D : ℝ} (hR : 2 ≤ R) (_hD : 0 < D) :
    ∀ᶠ n : ℕ in atTop,
      9 * (logarithmicHiddenRank R n : ℝ) *
          logarithmicTailTolerance n (D + R + 5) ≤
        logarithmicTailTolerance n D := by
  have hrank := eventually_logarithmicHiddenRank_le_two_log_pow
    (R := R) (by linarith)
  have hlog : ∀ᶠ n : ℕ in atTop, 2 ≤ Real.log (n : ℝ) :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually
      (eventually_ge_atTop 2)
  filter_upwards [hrank, hlog] with n hrank hlog
  let L : ℝ := Real.log (n : ℝ)
  have hLpos : 0 < L := by dsimp [L]; linarith
  have hL5 : 18 ≤ L ^ 5 := by
    have hpow : (2 : ℝ) ^ 5 ≤ L ^ 5 := by gcongr
    norm_num at hpow ⊢
    linarith
  have hinv5 : 18 * L ^ (-5 : ℝ) ≤ 1 := by
    have hL5' : 18 ≤ L ^ (5 : ℝ) := by
      simpa only [show (5 : ℝ) = ((5 : ℕ) : ℝ) by norm_num,
        Real.rpow_natCast] using hL5
    rw [Real.rpow_neg hLpos.le, ← div_eq_mul_inv]
    exact (div_le_one₀ (Real.rpow_pos_of_pos hLpos _)).2 hL5'
  have htailNonneg : 0 ≤ L ^ (-D : ℝ) := Real.rpow_nonneg hLpos.le _
  have htailEq : logarithmicTailTolerance n D = L ^ (-D : ℝ) := by
    simp [logarithmicTailTolerance, L]
  have htailShiftEq : logarithmicTailTolerance n (D + R + 5) =
      L ^ (-(D + R + 5) : ℝ) := by
    simp [logarithmicTailTolerance, L]
  have hrank' : (logarithmicHiddenRank R n : ℝ) ≤ 2 * L ^ R := by
    simpa [L] using hrank
  rw [htailEq, htailShiftEq]
  calc
    9 * (logarithmicHiddenRank R n : ℝ) * L ^ (-(D + R + 5) : ℝ) ≤
        18 * (L ^ R * L ^ (-(D + R + 5) : ℝ)) := by
          calc
            _ ≤ (9 * (2 * L ^ R)) * L ^ (-(D + R + 5) : ℝ) :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left hrank' (by norm_num))
                (Real.rpow_nonneg hLpos.le _)
            _ = _ := by ring
    _ = 18 * L ^ (-(D + 5) : ℝ) := by
          rw [← Real.rpow_add hLpos R (-(D + R + 5))]
          congr 1
          ring
    _ = 18 * (L ^ (-D : ℝ) * L ^ (-5 : ℝ)) := by
          rw [show (-(D + 5) : ℝ) = (-D : ℝ) + (-5 : ℝ) by ring,
            Real.rpow_add hLpos]
    _ ≤ L ^ (-D : ℝ) := by
          calc
            18 * (L ^ (-D : ℝ) * L ^ (-5 : ℝ)) =
                L ^ (-D : ℝ) * (18 * L ^ (-5 : ℝ)) := by ring
            _ ≤ L ^ (-D : ℝ) * 1 :=
                mul_le_mul_of_nonneg_left hinv5 htailNonneg
            _ = L ^ (-D : ℝ) := by ring

/-- Along the manuscript logarithmic-rank schedule, the bad moment
environment or any coordinate/derivative-start `H^10` energy excursion is
charged by the explicit environment-complement probability plus one target
inverse-log tolerance.  The point-score union uses exponent `D + R + 5`,
which absorbs its `9r` multiplicity.  The hypothesis `hcharge` is generated
eventually by `eventually_exactKickUpperMoment_factorial_le_log_power`; it is
kept as a local scalar input in the fixed-`n` proof below. -/
theorem eventually_measureReal_exactKickPointH10ScheduledTail_le
    {R D K : ℝ} (hR : 2 ≤ R) (hD : 0 < D) (hK : 0 < K)
    (target : RealTrigPolynomial)
    (htarget : populationNormSq target.eval = 1) :
    ∀ᶠ n : ℕ in atTop,
      let r := logarithmicHiddenRank R n
      let threshold := initializationOuterWeightProjectedEnergyNetThreshold n r
        ((n : ℝ) ^ (-D))
      let μ : Measure (InitializationCoordinate n r → ℝ) :=
        initializationProbabilitySpace n r
      let G := exactKickUpperAmplitudeMomentGoodSampleEvent n r threshold
      μ.real (Gᶜ ∪ ⋃ ij : Fin r × Fin 9, {z |
        (Real.log (n : ℝ)) ^ K / Real.sqrt (r : ℝ) <
          |exactKickPointScoreH10CoordinateIntegratedEnergyFormula
            (nonAmplitudeEnvironmentTuple n r z) target.eval
            (initializationOutputAmplitudeVector n r z) ij.1 ij.2.1|}) ≤
        100 * (D + 20) * logarithmicTailTolerance n D +
          2 * ((n : ℝ) ^ D)⁻¹ + logarithmicTailTolerance n D := by
  let Dtail : ℝ := D + R + 5
  let momentScale : ℝ := 2 * Real.sqrt 11 * (1 + target.coefficientSum)
  have hDtail : 0 < Dtail := by
    dsimp [Dtail]
    linarith [hR]
  have hcoeff : 0 ≤ target.coefficientSum := target.coefficientSum_nonneg
  have hmomentScale : 0 < momentScale := by
    dsimp [momentScale]
    positivity
  have hchargeSchedule := eventually_exactKickUpperMoment_factorial_le_log_power
    (D := Dtail) (K := K) (R := momentScale) hDtail hK hmomentScale
  have hcalibration :=
    eventually_initializationExactKickResidualRadius_rankCalibration hR target
  have hthreshold := eventually_projectedRowNet_threshold_le_half_div_power_failure
    R D (by linarith [hR]) hD
  have hfailure := eventually_measureReal_exactKickUpperAmplitudeMomentGoodSampleEvent_compl_le
    hR hD target htarget
  have hlog : ∀ᶠ n : ℕ in atTop, 1 < Real.log (n : ℝ) := by
    exact (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually
      (eventually_gt_atTop 1)
  have hwidth : ∀ᶠ n : ℕ in atTop, 1 ≤ n := eventually_ge_atTop 1
  have habsorb := eventually_nine_logarithmicRank_mul_tailTolerance_le hR hD
  filter_upwards [hchargeSchedule, hcalibration, hthreshold, hfailure, hlog,
    hwidth, habsorb] with n hchargeSchedule hcalibration hthreshold hfailure
      hlog hwidth habsorb
  dsimp only
  let r := logarithmicHiddenRank R n
  let threshold := initializationOuterWeightProjectedEnergyNetThreshold n r
    ((n : ℝ) ^ (-D))
  let μ : Measure (InitializationCoordinate n r → ℝ) := initializationProbabilitySpace n r
  let G := exactKickUpperAmplitudeMomentGoodSampleEvent n r threshold
  let X := nonAmplitudeEnvironmentTuple n r
  let E := exactKickUpperAmplitudeMomentGoodEnvironment n r threshold
  let T := ⋃ ij : Fin r × Fin 9, {z |
    (Real.log (n : ℝ)) ^ K / Real.sqrt (r : ℝ) <
      |exactKickPointScoreH10CoordinateIntegratedEnergyFormula
        (X z) target.eval (initializationOutputAmplitudeVector n r z) ij.1 ij.2.1|}
  let S := ⋃ ij : Fin r × Fin 9, {z | X z ∈ E ∧
    (Real.log (n : ℝ)) ^ K / Real.sqrt (r : ℝ) <
      |exactKickPointScoreH10CoordinateIntegratedEnergyFormula
        (X z) target.eval (initializationOutputAmplitudeVector n r z) ij.1 ij.2.1|}
  have hrank : 25 ≤ r := by
    dsimp [r]
    omega
  have hrankScale : (1 + target.coefficientSum) ^ 2 ≤ (r : ℝ) / 4 := by
    simpa only [r] using hcalibration.2
  have hthreshold' : threshold ≤ (n : ℝ) / (2 * (r : ℝ)) := by
    simpa only [threshold, r] using hthreshold
  have hn : 0 < n := by omega
  have hm : 1 ≤ Nat.ceil (Real.log (Real.log (n : ℝ))) := by
    have hloglog : 0 < Real.log (Real.log (n : ℝ)) :=
      Real.log_pos hlog
    have hceil : (0 : ℝ) <
        (Nat.ceil (Real.log (Real.log (n : ℝ))) : ℝ) :=
      lt_of_lt_of_le hloglog (Nat.le_ceil _)
    exact_mod_cast hceil
  have hcharge :
      6 * (6 * (2 * Real.sqrt 11 * (1 + target.coefficientSum))) ^
            (Nat.ceil (Real.log (Real.log (n : ℝ))) + 1) *
          ((Nat.ceil (Real.log (Real.log (n : ℝ))) + 1).factorial : ℝ) ≤
        (Real.log (n : ℝ)) ^
          (K * ((Nat.ceil (Real.log (Real.log (n : ℝ))) + 1 : ℕ) : ℝ) - Dtail) := by
    simpa [exactKickUpperMomentLogOrder, momentScale, Dtail] using hchargeSchedule
  have htailENN :=
    measure_iUnion_exactKickPointH10CoordinateDerivative_goodEnvironment_abs_gt_scaled_logpow_le
      hn hrank threshold hthreshold' target htarget hrankScale Dtail K hlog hDtail hK
      (Nat.ceil (Real.log (Real.log (n : ℝ)))) hm hcharge
  have hGpreimage : G = X ⁻¹' E := by
    dsimp [G, X, E]
    exact (exactKickUpperAmplitudeMomentGoodEnvironment_preimage_eq
      n r threshold).symm
  have hsubset : Gᶜ ∪ T ⊆ Gᶜ ∪ S := by
    intro z hz
    simp only [Set.mem_union] at hz
    rcases hz with hbad | hexcursion
    · exact Set.mem_union_left _ hbad
    · by_cases hgood : z ∈ G
      · apply Set.mem_union_right
        exact Set.mem_iUnion.mpr (by
          rcases Set.mem_iUnion.mp hexcursion with ⟨ij, hij⟩
          refine ⟨ij, ?_⟩
          have hgoodEnv : X z ∈ E := by
            simpa only [hGpreimage, Set.mem_preimage] using hgood
          exact ⟨hgoodEnv, hij⟩)
      · exact Set.mem_union_left _ hgood
  have hbadEnv : μ.real Gᶜ ≤
      100 * (D + 20) * logarithmicTailTolerance n D +
        2 * ((n : ℝ) ^ D)⁻¹ := by
    simpa only [μ, G, r, threshold] using hfailure
  have htailReal : μ.real S ≤ logarithmicTailTolerance n D := by
    have htailReal' : μ.real (⋃ ij : Fin r × Fin 9, {z | X z ∈ E ∧
        (Real.log (n : ℝ)) ^ K / Real.sqrt (r : ℝ) <
          |exactKickPointScoreH10CoordinateIntegratedEnergyFormula
            (X z) target.eval (initializationOutputAmplitudeVector n r z)
            ij.1 ij.2.1|}) ≤
        9 * (r : ℝ) * logarithmicTailTolerance n Dtail := by
      let bound : ENNReal := (r : ENNReal) * 9 *
        ENNReal.ofReal (logarithmicTailTolerance n Dtail)
      have htailNonneg : 0 ≤ logarithmicTailTolerance n Dtail := by
        unfold logarithmicTailTolerance
        exact Real.rpow_nonneg (by linarith [hlog]) _
      calc
        μ.real (⋃ ij : Fin r × Fin 9, {z | X z ∈ E ∧
            (Real.log (n : ℝ)) ^ K / Real.sqrt (r : ℝ) <
              |exactKickPointScoreH10CoordinateIntegratedEnergyFormula
                (X z) target.eval (initializationOutputAmplitudeVector n r z)
                ij.1 ij.2.1|}) =
            (μ (⋃ ij : Fin r × Fin 9, {z | X z ∈ E ∧
              (Real.log (n : ℝ)) ^ K / Real.sqrt (r : ℝ) <
                |exactKickPointScoreH10CoordinateIntegratedEnergyFormula
                  (X z) target.eval (initializationOutputAmplitudeVector n r z)
                  ij.1 ij.2.1|})).toReal := rfl
        _ ≤ bound.toReal := by
          dsimp [bound]
          exact ENNReal.toReal_mono (by finiteness) htailENN
        _ = 9 * (r : ℝ) * logarithmicTailTolerance n Dtail := by
          dsimp [bound]
          simp only [ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_ofNat,
            ENNReal.toReal_ofReal htailNonneg]
          ring_nf
    calc
      μ.real S = μ.real (⋃ ij : Fin r × Fin 9, {z | X z ∈ E ∧
          (Real.log (n : ℝ)) ^ K / Real.sqrt (r : ℝ) <
            |exactKickPointScoreH10CoordinateIntegratedEnergyFormula
              (X z) target.eval (initializationOutputAmplitudeVector n r z)
              ij.1 ij.2.1|}) := rfl
      _ ≤
          9 * (r : ℝ) * logarithmicTailTolerance n Dtail := htailReal'
      _ ≤ logarithmicTailTolerance n D := by
        simpa [r, Dtail] using habsorb
  have hfinal : μ.real (Gᶜ ∪ T) ≤
      100 * (D + 20) * logarithmicTailTolerance n D +
        2 * ((n : ℝ) ^ D)⁻¹ + logarithmicTailTolerance n D := by
    calc
      μ.real (Gᶜ ∪ T) ≤ μ.real (Gᶜ ∪ S) := measureReal_mono hsubset
      _ ≤ μ.real Gᶜ + μ.real S := measureReal_union_le _ _
      _ ≤ 100 * (D + 20) * logarithmicTailTolerance n D +
          2 * ((n : ℝ) ^ D)⁻¹ + logarithmicTailTolerance n D := by
        linarith [hbadEnv, htailReal]
  simpa only [μ, G, T, r, threshold] using hfinal

end

end MMNNTrain
