import MMNNTrain.Initialization.Fields.ChordJets.InitializationFrozenHiddenTaylorChordJetScheduledSharedTotalAmplitudeGlobalTail
import MMNNTrain.Initialization.EntryEvent.InitializationFullEntryGaussianBudgetLogarithmicRank

/-!
# Inverse-logarithmic charge for the augmented shared chord event

The width-free physical-amplitude energy cap adds only one exponentially small
term to the scheduled shared-event ledger.  All its terms fit a fixed multiple
of the original inverse-logarithmic tolerance.
-/

namespace MMNNTrain

open Filter MeasureTheory
open scoped ENNReal

noncomputable section

/-- The complete shared-event failure ledger costs at most seven copies of the
requested inverse-logarithmic tolerance. -/
theorem exists_eventually_frozenChordJet_sharedTotalAmplitude_logTail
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
            (initializationFrozenChordJetSharedTotalAmplitudeEnergyEvent n r M target
              (u ^ 2 / 6) (Real.log (n : ℝ)) residualCap B B W B
              (factorialCauchyAllOrderCalibrationAmplitude r (qEntry / 8)))ᶜ ≤
            ENNReal.ofReal (7 * logarithmicTailTolerance n D) := by
  obtain ⟨N, deltaEnv, hN, hdeltaEnv, hshared⟩ :=
    exists_eventually_frozenChordJet_sharedTotalAmplitude_tail_quarterRank hR hD target
  have hfull := eventually_fullEntryGaussianFailureBudget_sharedQuantile_logarithmicRank_le
    (show 0 < R by linarith) (show 0 < D + 5 by linarith)
  have hcoord := eventually_logAmplitude_coordinateFailure_lt_logarithmicTailTolerance hD
  have hphysical := eventually_natCast_pow_mul_exp_neg_mul_lt_logarithmicTailTolerance
    1 (1 / 4) D 0 (by norm_num) (by norm_num) hD
  have hq10 := eventually_const_mul_logarithmicTailTolerance_succ_lt
    1 D (by norm_num)
  have hq21 := eventually_const_mul_logarithmicTailTolerance_succ_lt
    1 (D + 1) (by norm_num)
  have hq32 := eventually_const_mul_logarithmicTailTolerance_succ_lt
    1 (D + 2) (by norm_num)
  have hq43 := eventually_const_mul_logarithmicTailTolerance_succ_lt
    1 (D + 3) (by norm_num)
  have hq54 := eventually_const_mul_logarithmicTailTolerance_succ_lt
    1 (D + 4) (by norm_num)
  refine ⟨N, deltaEnv, hN, hdeltaEnv, ?_⟩
  filter_upwards [hshared, hfull, hcoord, hphysical, hq10, hq21, hq32,
    hq43, hq54, eventually_gt_atTop (1 : ℕ)]
    with n hshared hfull hcoord hphysical hq10 hq21 hq32 hq43 hq54 hn
  dsimp only at hshared hfull ⊢
  obtain ⟨M, hM, hwidth, hmeasure⟩ := hshared
  refine ⟨M, hM, hwidth, ?_⟩
  let r := logarithmicHiddenRank R n
  let q0 := logarithmicTailTolerance n D
  let q1 := logarithmicTailTolerance n (D + 1)
  let q2 := logarithmicTailTolerance n (D + 2)
  let q3 := logarithmicTailTolerance n (D + 3)
  let q4 := logarithmicTailTolerance n (D + 4)
  let q5 := logarithmicTailTolerance n (D + 5)
  let B := fullEntryGaussianTrainableThreshold n r q5
  let W := fullEntryGaussianOuterThreshold n r q5
  let c := ∑ _k : Fin n,
    2 * Real.exp (-(Real.log (n : ℝ)) ^ 2 / (2 * (1 / 3 : ℝ)))
  let f := fullEntryGaussianFailureBudget n r B B W B + q5 / 8
  let e := Real.exp (-(n : ℝ) / 4)
  have hq0 : 0 ≤ q0 := (logarithmicTailTolerance_pos hn D).le
  have hq3 : q3 ≤ q0 := by
    have a : q1 ≤ q0 := by simpa only [q0, q1, one_mul] using hq10.le
    have b : q2 ≤ q1 := by
      simpa only [q1, q2, one_mul, show D + 1 + 1 = D + 2 by ring] using hq21.le
    have c : q3 ≤ q2 := by
      simpa only [q2, q3, one_mul, show D + 2 + 1 = D + 3 by ring] using hq32.le
    exact c.trans (b.trans a)
  have hq5 : q5 ≤ q0 := by
    have a : q4 ≤ q3 := by
      simpa only [q3, q4, one_mul, show D + 3 + 1 = D + 4 by ring] using hq43.le
    have b : q5 ≤ q4 := by
      simpa only [q4, q5, one_mul, show D + 4 + 1 = D + 5 by ring] using hq54.le
    exact b.trans (a.trans hq3)
  have hc : c ≤ q0 := hcoord.le
  have he : e ≤ q0 := by
    have hh : e < q0 := by
      simpa only [e, q0, one_mul, pow_zero, mul_one,
        show -(n : ℝ) / 4 = -(1 / 4 : ℝ) * (n : ℝ) by ring] using hphysical
    exact hh.le
  have hf : f ≤ 2 * q0 := by
    have hh : fullEntryGaussianFailureBudget n r B B W B ≤ q5 := hfull
    dsimp only [f]
    linarith
  have hcharge : ENNReal.ofReal q0 + ENNReal.ofReal c +
      (ENNReal.ofReal q3 + ENNReal.ofReal q3) +
      ENNReal.ofReal f + ENNReal.ofReal e ≤ ENNReal.ofReal (7 * q0) := by
    have hsum : q0 + c + (q3 + q3) + f + e ≤ 7 * q0 := by linarith
    have hc0 : 0 ≤ c := by dsimp only [c]; positivity
    have hq30 : 0 ≤ q3 := (logarithmicTailTolerance_pos hn (D + 3)).le
    have hf0 : 0 ≤ f := by
      dsimp only [f]
      exact add_nonneg (fullEntryGaussianFailureBudget_nonneg n r B B W B)
        (div_nonneg (logarithmicTailTolerance_pos hn (D + 5)).le (by norm_num))
    have he0 : 0 ≤ e := Real.exp_pos _ |>.le
    rw [← ENNReal.ofReal_add hq0 hc0, ← ENNReal.ofReal_add hq30 hq30,
      ← ENNReal.ofReal_add (add_nonneg hq0 hc0) (add_nonneg hq30 hq30),
      ← ENNReal.ofReal_add
        (add_nonneg (add_nonneg hq0 hc0) (add_nonneg hq30 hq30)) hf0,
      ← ENNReal.ofReal_add
        (add_nonneg (add_nonneg (add_nonneg hq0 hc0) (add_nonneg hq30 hq30)) hf0) he0]
    exact ENNReal.ofReal_le_ofReal hsum
  exact hmeasure.trans hcharge

#print axioms exists_eventually_frozenChordJet_sharedTotalAmplitude_logTail

end

end MMNNTrain
