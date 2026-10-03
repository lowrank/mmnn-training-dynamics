import MMNNTrain.Initialization.EntryEvent.InitializationFullEntryGaussianBudgetCalibration

/-!
An explicit shared-quantile calibration for the finite output-amplitude
union bound.  The generic Gaussian identity is reused from the full-entry
calibration module, so this file contains only the finite-sum specialization.
-/

namespace MMNNTrain

noncomputable section

/-- The common amplitude threshold spending `q / 8` over `n` coordinates. -/
noncomputable def initializationAmplitudeCapSharedQuantile
    (n : ℕ) (q : ℝ) : ℝ :=
  Real.sqrt (2 * (1 / 3 : ℝ) *
    Real.log (2 * (n : ℝ) / (q / 8)))

/-- The output-amplitude union charge at the shared quantile is at most
`q / 8`. -/
theorem initializationAmplitudeFailureBudget_le_q_div_eight
    (n : ℕ) (hn : n ≠ 0) {q : ℝ} (hq : 0 < q) (hq_le_one : q ≤ 1) :
    (∑ _k : Fin n, 2 * Real.exp
      (-initializationAmplitudeCapSharedQuantile n q ^ 2 /
        (2 * (1 / 3 : ℝ)))) ≤ q / 8 := by
  have hn_pos : 0 < (n : ℝ) := by exact_mod_cast (Nat.zero_lt_of_ne_zero hn)
  have hn_ge_one : (1 : ℝ) ≤ (n : ℝ) := by
    exact_mod_cast (Nat.one_le_iff_ne_zero.mpr hn)
  have hbudget : q / 8 ≤ 2 * (n : ℝ) := by
    nlinarith
  have htail := gaussian_tail_at_shared_quantile
    (variance := (1 / 3 : ℝ)) (count := (n : ℝ)) (δ := q / 8)
    (by norm_num) hn_pos (by positivity) hbudget
  have htail' :
      2 * Real.exp
        (-initializationAmplitudeCapSharedQuantile n q ^ 2 /
          (2 * (1 / 3 : ℝ))) = (q / 8) / (n : ℝ) := by
    simpa only [initializationAmplitudeCapSharedQuantile] using htail
  rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, htail']
  field_simp [ne_of_gt hn_pos]
  norm_num

end

end MMNNTrain
