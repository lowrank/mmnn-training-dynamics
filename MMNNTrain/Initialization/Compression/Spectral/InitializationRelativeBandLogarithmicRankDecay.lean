import MMNNTrain.Initialization.Covariance.InitializationOuterFeatureMatrixFiberGaussianChordRelativeBandCharge
import MMNNTrain.Dynamics.Schedules.LogarithmicHiddenRankTailRate

/-!
The variance-free relative-band Chernoff charge at the manuscript
polylogarithmic hidden rank.
-/

namespace MMNNTrain

open Filter

noncomputable section

/-- At every rank exponent at least two, the relative-band universal charge
absorbs any fixed polynomial width factor at every inverse-logarithmic rate. -/
theorem eventually_natCast_pow_mul_relativeBandUniversalCharge_logarithmicRank_lt
    {R : ℝ} (hR : 2 ≤ R) (delta D : ℝ) (k : ℕ)
    (hdelta : 0 < delta) (hdelta_lt_one : delta < 1) (hD : 0 ≤ D) :
    ∀ᶠ n : ℕ in atTop,
      (n : ℝ) ^ k *
          uniformFixedBlockGaussianChordRelativeBandUniversalCharge
            (logarithmicHiddenRank R n) delta < logarithmicTailTolerance n D := by
  obtain ⟨c, hc, hcharge⟩ :=
    exists_pos_uniformFixedBlockGaussianChordRelativeBandUniversalCharge_exp_bound
      delta hdelta hdelta_lt_one
  filter_upwards [
    eventually_natCast_pow_mul_exp_neg_logarithmicHiddenRank_lt_logarithmicTailTolerance
      hR 2 c D k (by norm_num) hc hD] with n hrate
  calc
    (n : ℝ) ^ k *
        uniformFixedBlockGaussianChordRelativeBandUniversalCharge
          (logarithmicHiddenRank R n) delta ≤
        (n : ℝ) ^ k * (2 * Real.exp
          (-(c * (logarithmicHiddenRank R n : ℝ)))) := by
      gcongr
      exact hcharge _
    _ = 2 * ((n : ℝ) ^ k * Real.exp
      (-(c * (logarithmicHiddenRank R n : ℝ)))) := by ring
    _ < logarithmicTailTolerance n D := hrate

/-- A fixed nonnegative scalar prefactor is also absorbed by the logarithmic
rank relative-band charge. -/
theorem eventually_const_mul_natCast_pow_mul_relativeBandUniversalCharge_logarithmicRank_lt
    {R : ℝ} (hR : 2 ≤ R) (K delta D : ℝ) (k : ℕ)
    (hK : 0 ≤ K) (hdelta : 0 < delta) (hdelta_lt_one : delta < 1) (hD : 0 ≤ D) :
    ∀ᶠ n : ℕ in atTop,
      K * ((n : ℝ) ^ k *
        uniformFixedBlockGaussianChordRelativeBandUniversalCharge
          (logarithmicHiddenRank R n) delta) < logarithmicTailTolerance n D := by
  obtain ⟨c, hc, hcharge⟩ :=
    exists_pos_uniformFixedBlockGaussianChordRelativeBandUniversalCharge_exp_bound
      delta hdelta hdelta_lt_one
  filter_upwards [
    eventually_natCast_pow_mul_exp_neg_logarithmicHiddenRank_lt_logarithmicTailTolerance
      hR (2 * K) c D k (by positivity) hc hD] with n hrate
  calc
    K * ((n : ℝ) ^ k *
        uniformFixedBlockGaussianChordRelativeBandUniversalCharge
          (logarithmicHiddenRank R n) delta) ≤
        K * ((n : ℝ) ^ k * (2 * Real.exp
          (-(c * (logarithmicHiddenRank R n : ℝ))))) := by
      gcongr
      exact hcharge _
    _ = (2 * K) * ((n : ℝ) ^ k * Real.exp
      (-(c * (logarithmicHiddenRank R n : ℝ)))) := by ring
    _ < logarithmicTailTolerance n D := hrate

/-- Every fixed positive relative-band tolerance eventually satisfies the
rank admissibility condition at a cofinal logarithmic hidden rank. -/
theorem eventually_relativeBandRankAdmissible_logarithmicHiddenRank
    {R delta : ℝ} (hR : 0 < R) (hdelta : 0 < delta) :
    ∀ᶠ n : ℕ in atTop,
      2 / (9 * (logarithmicHiddenRank R n : ℝ) + 2) ≤ delta := by
  obtain ⟨M, hM⟩ : ∃ M : ℕ, 2 / (9 * delta) ≤ (M : ℝ) := exists_nat_ge _
  have hbound : ∀ r : ℕ, M ≤ r → 2 / (9 * (r : ℝ) + 2) ≤ delta := by
    intro r hr
    have hden : 0 < 9 * (r : ℝ) + 2 := by positivity
    apply (div_le_iff₀ hden).mpr
    have hmul := mul_le_mul_of_nonneg_left hM (by positivity : 0 ≤ 9 * delta)
    have hdelta_ne : delta ≠ 0 := ne_of_gt hdelta
    field_simp [hdelta_ne] at hmul
    have hMr : (M : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
    have hscale : 9 * delta * (M : ℝ) ≤ 9 * delta * (r : ℝ) := by gcongr
    nlinarith
  filter_upwards [(tendsto_logarithmicHiddenRank_atTop hR).eventually
    (eventually_ge_atTop M)] with n hn
  exact hbound _ hn

end

end MMNNTrain
