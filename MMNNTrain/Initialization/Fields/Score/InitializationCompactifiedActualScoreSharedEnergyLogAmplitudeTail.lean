import MMNNTrain.Initialization.Fields.Score.InitializationCompactifiedActualScoreSharedEnergyScheduledTail

/-!
# Shared score-energy event with a logarithmic amplitude cap

The uniform score atlas needs a polylogarithmic upper-energy ceiling.  The
previous scheduled ledger used the much coarser cap `n`; this version keeps
the same lower-energy witness while capping every standardized amplitude at
`log n`.  Its Gaussian failure is still super-polynomial in `log n`.
-/

namespace MMNNTrain

open Filter MeasureTheory
open scoped ENNReal Real

noncomputable section

/-- A logarithmic cap on all `n` standardized amplitudes still costs less than
any prescribed inverse-logarithmic failure tolerance. -/
theorem eventually_logAmplitude_coordinateFailure_lt_logarithmicTailTolerance
    {D : ℝ} (hD : 0 ≤ D) :
    ∀ᶠ n : ℕ in atTop,
      (∑ _k : Fin n,
        2 * Real.exp (-(Real.log (n : ℝ)) ^ 2 / (2 * (1 / 3 : ℝ)))) <
        logarithmicTailTolerance n D := by
  have hrate := eventually_natCast_pow_mul_exp_neg_log_sq_lt_logarithmicTailTolerance
    2 (3 / 2) D 1 (by norm_num) (by norm_num) hD
  filter_upwards [hrate] with n hrate
  simpa only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, pow_one,
    show -(Real.log (n : ℝ)) ^ 2 / (2 * (1 / 3 : ℝ)) =
      -((3 / 2) * (Real.log (n : ℝ)) ^ 2) by ring,
    mul_comm, mul_left_comm, mul_assoc] using hrate

/-- The quarter-rank shared energy event can use a logarithmic, rather than
linear, amplitude cap without changing its lower-energy or Taylor witnesses. -/
theorem exists_eventually_sharedActualScoreEnergyBand_logAmplitude_tail_quarterRank
    {R D : ℝ} (hR : 2 ≤ R) (hD : 0 ≤ D) (target : RealTrigPolynomial) :
    ∃ N : ℕ, ∃ deltaEnv : ℝ, 0 < N ∧ 0 < deltaEnv ∧
      ∀ᶠ n : ℕ in atTop,
        let r := logarithmicHiddenRank R n
        let qEntry := logarithmicTailTolerance n (D + 5)
        let B := fullEntryGaussianTrainableThreshold n r qEntry
        let W := fullEntryGaussianOuterThreshold n r qEntry
        let residualCap := B + target.coefficientSum +
          frozenResidualNormLogarithmicRadius n (D + 3)
        let u := logarithmicTailTolerance n (D + 2) / (8 * (1 + residualCap))
        ∃ M : ℕ, M = r / 4 ∧ 2 * (M + 3) < r ∧
          (initializationProbabilitySpace n r :
              Measure (InitializationCoordinate n r → ℝ))
            (initializationCompactifiedActualScoreSharedEnergyBandEvent n r M target
              (u ^ 2 / 6) (Real.log (n : ℝ)) residualCap B B W B
              (factorialCauchyAllOrderCalibrationAmplitude r (qEntry / 8)))ᶜ ≤
            ENNReal.ofReal (logarithmicTailTolerance n D) +
              ENNReal.ofReal (∑ _k : Fin n,
                2 * Real.exp (-(Real.log (n : ℝ)) ^ 2 / (2 * (1 / 3 : ℝ)))) +
              (ENNReal.ofReal (logarithmicTailTolerance n (D + 3)) +
                ENNReal.ofReal (logarithmicTailTolerance n (D + 3))) +
              ENNReal.ofReal (fullEntryGaussianFailureBudget n r B B W B + qEntry / 8) := by
  obtain ⟨N, deltaEnv, hN, hdeltaEnv, hshared⟩ :=
    exists_eventually_shared_scheduledEnvironment_referenceField_tail_logarithmicRank_quarterRank
      hR hD target
  have hbudget := eventually_exactEnergy_continuumTail_of_common_goodAndField
    (R := R) target hD
  have hRpos : 0 < R := by linarith
  have hrank := (tendsto_logarithmicHiddenRank_atTop hRpos).eventually
    (eventually_ge_atTop 1)
  have hqOne := eventually_logarithmicTailTolerance_lt
    (show 0 < D + 5 by linarith) (by norm_num : (0 : ℝ) < 1)
  have hlogAtTop : Tendsto (fun n : ℕ ↦ Real.log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hlog := hlogAtTop.eventually (eventually_gt_atTop 1)
  refine ⟨N, deltaEnv, hN, hdeltaEnv, ?_⟩
  filter_upwards [hshared, hbudget, hrank, hqOne, hlog, eventually_gt_atTop (1 : ℕ)]
    with n hshared hbudget hrank hqOne hlog hn
  let r := logarithmicHiddenRank R n
  let qEntry := logarithmicTailTolerance n (D + 5)
  let B := fullEntryGaussianTrainableThreshold n r qEntry
  let W := fullEntryGaussianOuterThreshold n r qEntry
  let residualCap := B + target.coefficientSum +
    frozenResidualNormLogarithmicRadius n (D + 3)
  let u := logarithmicTailTolerance n (D + 2) / (8 * (1 + residualCap))
  obtain ⟨M, hM, hwidth, hgood, hfield⟩ := hshared
  have henergy :
      (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
        {z | ∃ p : CompactifiedChordEndpoint,
          compactifiedChordConditionalCoefficientEnergy n r M target p.1.1 p.1.2
            (nonAmplitudeEnvironmentTuple n r z)
            (initializationStandardizedOutputAmplitudeEuclideanVector n r z) ≤
              u ^ 2 / 6} <
        ENNReal.ofReal (logarithmicTailTolerance n D) := by
    simpa only [r, B, residualCap, u, show D + 3 + 2 = D + 5 by ring] using
      (hbudget M N deltaEnv hgood.le hfield.le)
  have hn0 : n ≠ 0 := Nat.ne_of_gt (Nat.zero_lt_of_lt hn)
  have hr0 : r ≠ 0 := Nat.ne_of_gt
    (Nat.lt_of_lt_of_le Nat.zero_lt_one (by simpa only [r] using hrank))
  have hqEntry : 0 < qEntry := logarithmicTailTolerance_pos hn (D + 5)
  have hdelta : 0 < qEntry / 8 := by positivity
  have hdeltaSmall : qEntry / 8 ≤ 20 * (r : ℝ) := by
    have hrReal : (1 : ℝ) ≤ r := by exact_mod_cast hrank
    have hqEntryOne : qEntry ≤ 1 := by simpa only [qEntry] using hqOne.le
    linarith
  have hB : 0 ≤ B := Real.sqrt_nonneg _
  have hW : 0 ≤ W := Real.sqrt_nonneg _
  have htail := measure_sharedActualScoreEnergyBand_compl_le_of_goodEnvironment
    (n := n) (r := r) (M := M) (N := N) hn0 hr0 target
    (u ^ 2 / 6) (Real.log (n : ℝ)) B B W B deltaEnv B (D + 3)
    hdelta hdeltaSmall (by linarith) hB hB hW hB hB
      (by linarith) hlog henergy.le
  dsimp only
  refine ⟨M, ?_, ?_, ?_⟩
  · simpa only [r] using hM
  · simpa only [r] using hwidth
  calc
    (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
        (initializationCompactifiedActualScoreSharedEnergyBandEvent n r M target
          (u ^ 2 / 6) (Real.log (n : ℝ)) residualCap B B W B
          (factorialCauchyAllOrderCalibrationAmplitude r (qEntry / 8)))ᶜ ≤
      ENNReal.ofReal (logarithmicTailTolerance n D) +
        ENNReal.ofReal (∑ _k : Fin n,
          2 * Real.exp (-(Real.log (n : ℝ)) ^ 2 / (2 * (1 / 3 : ℝ)))) +
        (scheduledAdaptedChordGoodEnvironmentFailure n r M N deltaEnv B +
          ENNReal.ofReal (logarithmicTailTolerance n (D + 3))) +
        ENNReal.ofReal (fullEntryGaussianFailureBudget n r B B W B + qEntry / 8) := by
      simpa only [r, qEntry, B, W, residualCap, u] using htail
    _ ≤ ENNReal.ofReal (logarithmicTailTolerance n D) +
        ENNReal.ofReal (∑ _k : Fin n,
          2 * Real.exp (-(Real.log (n : ℝ)) ^ 2 / (2 * (1 / 3 : ℝ)))) +
        (ENNReal.ofReal (logarithmicTailTolerance n (D + 3)) +
          ENNReal.ofReal (logarithmicTailTolerance n (D + 3))) +
        ENNReal.ofReal (fullEntryGaussianFailureBudget n r B B W B + qEntry / 8) := by
      gcongr

#print axioms exists_eventually_sharedActualScoreEnergyBand_logAmplitude_tail_quarterRank

end

end MMNNTrain
