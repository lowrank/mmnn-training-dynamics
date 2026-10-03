import MMNNTrain.Initialization.Conditioning.Amplitudes.InitializationPhysicalOutputAmplitudeEnergyTail
import MMNNTrain.Initialization.Conditioning.Amplitudes.InitializationAmplitudeEuclideanDomain
import MMNNTrain.Dynamics.Schedules.LogarithmicHiddenRank

/-!
# Width-scale standardized output-amplitude norm tail

The existing physical-amplitude energy tail already controls the much larger
event that the standardized Euclidean amplitude norm exceeds the width.
-/

namespace MMNNTrain

open Filter MeasureTheory

noncomputable section

/-- The squared standardized Euclidean norm is the coordinate energy. -/
theorem norm_sq_initializationStandardizedOutputAmplitudeEuclideanVector
    {n r : ℕ} (z : InitializationCoordinate n r → ℝ) :
    ‖initializationStandardizedOutputAmplitudeEuclideanVector n r z‖ ^ 2 =
      ∑ k, initializationStandardizedOutputAmplitudeVector n r z k ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp only [Real.norm_eq_abs, sq_abs]
  rfl

/-- A standardized norm above the width forces physical amplitude energy
at least one, and hence has the already-proved exponential tail. -/
theorem measureReal_standardizedOutputAmplitudeNorm_gt_width_le_exp_neg_width_div_four
    {n r : ℕ} (hn : 1 ≤ n) :
    (initializationProbabilitySpace n r :
      Measure (InitializationCoordinate n r → ℝ)).real
      {z | (n : ℝ) <
        ‖initializationStandardizedOutputAmplitudeEuclideanVector n r z‖} ≤
      Real.exp (-(n : ℝ) / 4) := by
  have hnpos : (0 : ℝ) < n := by exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hn)
  have hsubset :
      {z | (n : ℝ) <
        ‖initializationStandardizedOutputAmplitudeEuclideanVector n r z‖} ⊆
      {z | (1 : ℝ) ≤ ∑ k, initializationOutputAmplitudeVector n r z k ^ 2} := by
    intro z hz
    have hnOne : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have hnormOne : 1 ≤ ‖initializationStandardizedOutputAmplitudeEuclideanVector n r z‖ :=
      le_trans hnOne (le_of_lt hz)
    have hsq : ‖initializationStandardizedOutputAmplitudeEuclideanVector n r z‖ ≤
        ‖initializationStandardizedOutputAmplitudeEuclideanVector n r z‖ ^ 2 := by
      nlinarith [norm_nonneg (initializationStandardizedOutputAmplitudeEuclideanVector n r z)]
    have henergy : (n : ℝ) ≤ (n : ℝ) *
        ∑ k, initializationOutputAmplitudeVector n r z k ^ 2 := by
      rw [← initialization_standardizedOutputAmplitude_sq_sum_eq_width_mul_physical]
      rw [← norm_sq_initializationStandardizedOutputAmplitudeEuclideanVector]
      exact (le_of_lt hz).trans hsq
    by_contra hnot
    have hless : (∑ k, initializationOutputAmplitudeVector n r z k ^ 2) < 1 :=
      lt_of_not_ge hnot
    have hmul := mul_lt_mul_of_pos_left hless hnpos
    nlinarith
  exact (measureReal_mono hsubset).trans
    (initialization_outputAmplitude_sq_sum_one_le_exp_neg_width_div_four n r
      (by omega : n ≠ 0))

/-- Logarithmic hidden rank incurs no extra charge in this amplitude-only
tail estimate. -/
theorem eventually_measureReal_standardizedOutputAmplitudeNorm_gt_width_logarithmicRank_le
    (R : ℝ) :
    ∀ᶠ n : ℕ in atTop,
      (initializationProbabilitySpace n (logarithmicHiddenRank R n) :
        Measure (InitializationCoordinate n (logarithmicHiddenRank R n) → ℝ)).real
          {z | (n : ℝ) <
            ‖initializationStandardizedOutputAmplitudeEuclideanVector
              n (logarithmicHiddenRank R n) z‖} ≤
        Real.exp (-(n : ℝ) / 4) := by
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
  exact measureReal_standardizedOutputAmplitudeNorm_gt_width_le_exp_neg_width_div_four
    (r := logarithmicHiddenRank R n) hn

end

end MMNNTrain
