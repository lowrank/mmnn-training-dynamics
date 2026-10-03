import MMNNTrain.Initialization.ProbabilityBounds.InitializationGeneralDeltaStrictComplementGlobalTail
import MMNNTrain.Initialization.Reference.InitializationStrictLocalizedCovarianceFineLogTail

/-!
# Positive strict cutoff with a power-small complement tail

The strict-high Gaussian component requires a positive spectral cutoff. The
general complement Markov theorem charges the Taylor tolerance plus the
cutoff times the square root of the selected finite spectral dimension.
Choosing the cutoff to make those two terms equal preserves the sharp
power-small complement scale.
-/

namespace MMNNTrain

open Filter Topology MeasureTheory
open scoped ENNReal

noncomputable section

/-- Positive cutoff making its spectral-dimension contribution equal to the
direct-Taylor tolerance. -/
def positiveStrictTailCutoff (n r : ℕ) (δ D tolerance : ℝ) : ℝ :=
  tolerance / Real.sqrt (((r + 1) *
    (generalDeltaStrictTailDegree n r δ D tolerance + 1) : ℕ) : ℝ)

theorem positiveStrictTailCutoff_pos (n r : ℕ) (δ D tolerance : ℝ)
    (htolerance : 0 < tolerance) :
    0 < positiveStrictTailCutoff n r δ D tolerance := by
  unfold positiveStrictTailCutoff
  have hcard : 0 < (((r + 1) *
      (generalDeltaStrictTailDegree n r δ D tolerance + 1) : ℕ) : ℝ) := by
    exact_mod_cast Nat.mul_pos (Nat.succ_pos r)
      (Nat.succ_pos (generalDeltaStrictTailDegree n r δ D tolerance))
  exact div_pos htolerance (Real.sqrt_pos.2 hcard)

theorem positiveStrictTailCutoff_mul_sqrt (n r : ℕ) (δ D tolerance : ℝ) :
    positiveStrictTailCutoff n r δ D tolerance *
      Real.sqrt (((r + 1) *
        (generalDeltaStrictTailDegree n r δ D tolerance + 1) : ℕ) : ℝ) =
      tolerance := by
  unfold positiveStrictTailCutoff
  have hcard : 0 < (((r + 1) *
      (generalDeltaStrictTailDegree n r δ D tolerance + 1) : ℕ) : ℝ) := by
    exact_mod_cast Nat.mul_pos (Nat.succ_pos r)
      (Nat.succ_pos (generalDeltaStrictTailDegree n r δ D tolerance))
  exact div_mul_cancel₀ _ (Real.sqrt_pos.2 hcard).ne'

/-- At this positive cutoff, the global strict-complement tail pays only
`2δ` plus four times the zero-cutoff Markov term. -/
theorem measure_initializationActualStrictComplementSourceTailEvent_positiveCutoff
    (n r : ℕ) (hn : n ≠ 0) (hr : r ≠ 0)
    {δ D tolerance radius : ℝ} (hδ : 0 < δ) (hδone : δ ≤ 1)
    (hD : 0 < D) (htolerance : 0 < tolerance) (hradius : 0 < radius) :
    (initializationProbabilitySpace n r :
      Measure (InitializationCoordinate n r → ℝ))
      (initializationActualStrictComplementSourceTailEvent n r
        (generalDeltaStrictTailDegree n r δ D tolerance)
        (positiveStrictTailCutoff n r δ D tolerance) radius) ≤
      ENNReal.ofReal (2 * δ) +
        ENNReal.ofReal ((4 / 3 : ℝ) * tolerance ^ 2 / radius ^ 2) := by
  have hcutoff : 0 ≤ positiveStrictTailCutoff n r δ D tolerance :=
    (positiveStrictTailCutoff_pos n r δ D tolerance htolerance).le
  have htail := generalDelta_logDegree_strictComplement_globalMarkovTail
    n r hn hr hδ hδone hD htolerance hcutoff hradius
  rw [positiveStrictTailCutoff_mul_sqrt] at htail
  have hidentity : (1 / 3 : ℝ) * (tolerance + tolerance) ^ 2 / radius ^ 2 =
      (4 / 3 : ℝ) * tolerance ^ 2 / radius ^ 2 := by ring
  simpa only [hidentity] using htail

/-- A positive cutoff at Taylor tolerance `n⁻²⁰` retains an inverse-power
failure charge at the chord-compatible radius `n⁻¹⁰`. -/
theorem measure_initializationActualStrictComplementSourceTailEvent_positiveCutoff_sharp
    (n r : ℕ) (hn : n ≠ 0) (hr : r ≠ 0)
    {δ : ℝ} (hδ : 0 < δ) (hδone : δ ≤ 1) :
    (initializationProbabilitySpace n r :
      Measure (InitializationCoordinate n r → ℝ))
      (initializationActualStrictComplementSourceTailEvent n r
        (generalDeltaStrictTailDegree n r δ 1 (1 / (n : ℝ) ^ 20))
        (positiveStrictTailCutoff n r δ 1 (1 / (n : ℝ) ^ 20))
        (1 / (n : ℝ) ^ 10)) ≤
      ENNReal.ofReal (2 * δ) +
        ENNReal.ofReal ((4 / 3 : ℝ) / (n : ℝ) ^ 20) := by
  have hnreal : 0 < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
  have hraw := measure_initializationActualStrictComplementSourceTailEvent_positiveCutoff
    n r hn hr hδ hδone (by norm_num : (0 : ℝ) < 1)
      (by positivity : 0 < 1 / (n : ℝ) ^ 20)
      (by positivity : 0 < 1 / (n : ℝ) ^ 10)
  have hidentity : (4 / 3 : ℝ) * (1 / (n : ℝ) ^ 20) ^ 2 /
      (1 / (n : ℝ) ^ 10) ^ 2 = (4 / 3 : ℝ) / (n : ℝ) ^ 20 := by
    field_simp
  simpa only [hidentity] using hraw

/-- The positive-cutoff complement can be charged at any requested
inverse-logarithmic rate on the manuscript logarithmic-rank schedule. -/
theorem eventually_measure_positiveStrictCutoffComplementTail_le_logarithmicTailTolerance
    {R D : ℝ} (hR : 2 ≤ R) (hD : 0 ≤ D) :
    ∀ᶠ n : ℕ in Filter.atTop,
      let r := logarithmicHiddenRank R n
      let q := logarithmicTailTolerance n (D + 5)
      (initializationProbabilitySpace n r :
        Measure (InitializationCoordinate n r → ℝ))
        (initializationActualStrictComplementSourceTailEvent n r
          (generalDeltaStrictTailDegree n r q 1 (1 / (n : ℝ) ^ 20))
          (positiveStrictTailCutoff n r q 1 (1 / (n : ℝ) ^ 20))
          (1 / (n : ℝ) ^ 10)) ≤
        ENNReal.ofReal (logarithmicTailTolerance n D) := by
  have hqOne := eventually_logarithmicTailTolerance_lt
    (by linarith : 0 < D + 5) zero_lt_one
  have hpoly := eventually_strictLocalizedPolynomialRemnants_le_logarithmicTailTolerance
    (D + 5)
  have hscale := eventually_const_mul_logarithmicTailTolerance_succ_lt
    4 (D + 4) (by norm_num)
  have hlog : ∀ᶠ n : ℕ in Filter.atTop, 1 ≤ Real.log (n : ℝ) :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually
      (eventually_ge_atTop 1)
  have hrankPos :=
    (tendsto_logarithmicHiddenRank_atTop (by linarith : 0 < R)).eventually
      (eventually_gt_atTop 0)
  filter_upwards [eventually_gt_atTop 1, hrankPos, hqOne, hpoly, hscale, hlog] with
    n hn hrankPos hqOne hpoly hscale hlog
  let r := logarithmicHiddenRank R n
  let q := logarithmicTailTolerance n (D + 5)
  let s : ℝ := (4 / 3) / (n : ℝ) ^ 20
  have hn0 : n ≠ 0 := by omega
  have hr0 : r ≠ 0 := by dsimp only [r]; omega
  have hq : 0 ≤ q := (logarithmicTailTolerance_pos hn (D + 5)).le
  have hs : 0 ≤ s := by dsimp [s]; positivity
  have htail := measure_initializationActualStrictComplementSourceTailEvent_positiveCutoff_sharp
    n r hn0 hr0 (logarithmicTailTolerance_pos hn (D + 5)) hqOne.le
  have hsbound : s ≤ 2 * q := by
    have hscaled := mul_le_mul_of_nonneg_left hpoly (by norm_num : (0 : ℝ) ≤ 2)
    have hsrepr : s = 2 * ((2 / 3 : ℝ) / (n : ℝ) ^ 20) := by
      dsimp [s]
      ring
    rw [hsrepr]
    have hpositive : 0 ≤ (1 : ℝ) / (n : ℝ) ^ 2 := by positivity
    linarith
  have hqbound : 4 * q ≤ logarithmicTailTolerance n D := by
    have hmiddle : logarithmicTailTolerance n (D + 4) ≤
        logarithmicTailTolerance n D :=
      logarithmicTailTolerance_antitone_of_log_ge_one hlog (by linarith)
    have hstep : 4 * q ≤ logarithmicTailTolerance n (D + 4) := by
      simpa only [q, show D + 4 + 1 = D + 5 by ring] using hscale.le
    exact hstep.trans hmiddle
  dsimp only at htail ⊢
  calc
    (initializationProbabilitySpace n r :
      Measure (InitializationCoordinate n r → ℝ))
        (initializationActualStrictComplementSourceTailEvent n r
          (generalDeltaStrictTailDegree n r q 1 (1 / (n : ℝ) ^ 20))
          (positiveStrictTailCutoff n r q 1 (1 / (n : ℝ) ^ 20))
          (1 / (n : ℝ) ^ 10)) ≤ ENNReal.ofReal (2 * q) + ENNReal.ofReal s := htail
    _ = ENNReal.ofReal (2 * q + s) := by
      rw [ENNReal.ofReal_add (by positivity) hs]
    _ ≤ ENNReal.ofReal (logarithmicTailTolerance n D) :=
      ENNReal.ofReal_le_ofReal (by linarith)

#print axioms measure_initializationActualStrictComplementSourceTailEvent_positiveCutoff
#print axioms eventually_measure_positiveStrictCutoffComplementTail_le_logarithmicTailTolerance

end

end MMNNTrain
