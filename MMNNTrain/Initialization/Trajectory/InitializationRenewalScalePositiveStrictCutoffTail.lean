import MMNNTrain.Initialization.Reference.InitializationPositiveStrictCutoffComplementTail
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# A positive strict cutoff at the renewal power scale

The cutoff is `n⁻¹ᐟ⁸` divided by the square root of the finite spectral
dimension.  Its contribution to the strict-complement Hilbert--Schmidt
radius is exactly `n⁻¹ᐟ⁸`, independent of an as-yet-unproved degree bound.
This is much larger than the direct-Taylor-error cutoff and supports a
complement radius `n⁻¹ᐟ¹⁰` with a power-small Markov charge.
-/

namespace MMNNTrain

open Filter Topology MeasureTheory
open scoped ENNReal

noncomputable section

/-- The dimension-normalized positive cutoff at the manuscript's eighth-power scale. -/
def renewalScalePositiveStrictCutoff (n r M : ℕ) : ℝ :=
  ((n : ℝ) ^ (-(1 : ℝ) / 8)) /
    Real.sqrt (((r + 1) * (M + 1) : ℕ) : ℝ)

theorem renewalScalePositiveStrictCutoff_pos (n r M : ℕ) (hn : n ≠ 0) :
    0 < renewalScalePositiveStrictCutoff n r M := by
  unfold renewalScalePositiveStrictCutoff
  have hnreal : 0 < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
  have hcard : 0 < (((r + 1) * (M + 1) : ℕ) : ℝ) := by
    exact_mod_cast Nat.mul_pos (Nat.succ_pos r) (Nat.succ_pos M)
  exact div_pos (Real.rpow_pos_of_pos hnreal _) (Real.sqrt_pos.2 hcard)

theorem renewalScalePositiveStrictCutoff_mul_sqrt (n r M : ℕ) :
    renewalScalePositiveStrictCutoff n r M *
      Real.sqrt (((r + 1) * (M + 1) : ℕ) : ℝ) =
      (n : ℝ) ^ (-(1 : ℝ) / 8) := by
  unfold renewalScalePositiveStrictCutoff
  have hcard : 0 < (((r + 1) * (M + 1) : ℕ) : ℝ) := by
    exact_mod_cast Nat.mul_pos (Nat.succ_pos r) (Nat.succ_pos M)
  exact div_mul_cancel₀ _ (Real.sqrt_pos.2 hcard).ne'

/-- The eighth-power cutoff keeps the strict-complement failure power-small
at a tenth-power radius, without an explicit spectral-dimension estimate. -/
theorem measure_initializationActualStrictComplementSourceTailEvent_renewalScaleCutoff
    (n r : ℕ) (hn : n ≠ 0) (hr : r ≠ 0)
    {δ : ℝ} (hδ : 0 < δ) (hδone : δ ≤ 1) (hone : 1 ≤ (n : ℝ)) :
    (initializationProbabilitySpace n r :
      Measure (InitializationCoordinate n r → ℝ))
      (initializationActualStrictComplementSourceTailEvent n r
        (generalDeltaStrictTailDegree n r δ 1 (1 / (n : ℝ) ^ 20))
        (renewalScalePositiveStrictCutoff n r
          (generalDeltaStrictTailDegree n r δ 1 (1 / (n : ℝ) ^ 20)))
        ((n : ℝ) ^ (-(1 : ℝ) / 10))) ≤
      ENNReal.ofReal (2 * δ) +
        ENNReal.ofReal ((4 / 3 : ℝ) * (n : ℝ) ^ (-(1 : ℝ) / 20)) := by
  have hnreal : 0 < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
  let t : ℝ := 1 / (n : ℝ) ^ 20
  let x : ℝ := (n : ℝ) ^ (-(1 : ℝ) / 8)
  let y : ℝ := (n : ℝ) ^ (-(1 : ℝ) / 10)
  have ht : 0 < t := by dsimp [t]; positivity
  have hx : 0 < x := Real.rpow_pos_of_pos hnreal _
  have hy : 0 < y := Real.rpow_pos_of_pos hnreal _
  have htx : t ≤ x := by
    dsimp only [t, x]
    rw [← Real.rpow_natCast, one_div, ← Real.rpow_neg hnreal.le]
    apply Real.rpow_le_rpow_of_exponent_le hone
    norm_num
  have hquot : x ^ 2 / y ^ 2 = (n : ℝ) ^ (-(1 : ℝ) / 20) := by
    dsimp only [x, y]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hnreal.le,
      ← Real.rpow_natCast, ← Real.rpow_mul hnreal.le,
      ← Real.rpow_sub hnreal]
    congr 1
    ring
  have hmarkov : (1 / 3 : ℝ) * (t + x) ^ 2 / y ^ 2 ≤
      (4 / 3 : ℝ) * (n : ℝ) ^ (-(1 : ℝ) / 20) := by
    have hsq : (t + x) ^ 2 ≤ (2 * x) ^ 2 := by nlinarith [sq_nonneg (x - t)]
    calc
      (1 / 3 : ℝ) * (t + x) ^ 2 / y ^ 2 ≤
          (1 / 3 : ℝ) * (2 * x) ^ 2 / y ^ 2 := by gcongr
      _ = (4 / 3 : ℝ) * (x ^ 2 / y ^ 2) := by ring
      _ = (4 / 3 : ℝ) * (n : ℝ) ^ (-(1 : ℝ) / 20) := by rw [hquot]
  let M := generalDeltaStrictTailDegree n r δ 1 (1 / (n : ℝ) ^ 20)
  have hraw := generalDelta_logDegree_strictComplement_globalMarkovTail
    (δ := δ) (D := (1 : ℝ)) (tolerance := t)
    (tau := renewalScalePositiveStrictCutoff n r M) (radius := y)
    n r hn hr hδ hδone (by norm_num : (0 : ℝ) < 1) ht
      (renewalScalePositiveStrictCutoff_pos n r M hn).le hy
  rw [renewalScalePositiveStrictCutoff_mul_sqrt] at hraw
  simpa only [t, x, y] using hraw.trans
    (add_le_add le_rfl (ENNReal.ofReal_le_ofReal hmarkov))

/-- The remaining twentieth-power Markov charge is absorbed by half of any
fixed inverse-logarithmic tolerance. -/
theorem eventually_renewalScaleCutoffMarkovCharge_le_half_logTail (D : ℝ) :
    ∀ᶠ n : ℕ in atTop,
      (4 / 3 : ℝ) * (n : ℝ) ^ (-(1 : ℝ) / 20) ≤
        logarithmicTailTolerance n D / 2 := by
  have hsmallBase :
      (fun n : ℕ ↦ (Real.log (n : ℝ)) ^ D) =o[atTop]
        (fun n : ℕ ↦ (n : ℝ) ^ ((1 : ℝ) / 20)) :=
    (isLittleO_log_rpow_rpow_atTop D (by norm_num : (0 : ℝ) < 1 / 20)).comp_tendsto
      tendsto_natCast_atTop_atTop
  have hsmall := hsmallBase.const_mul_left (8 / 3 : ℝ)
  filter_upwards [hsmall.eventuallyLE, eventually_gt_atTop 1] with n hsmall hn
  have hnreal : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hlog : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast hn)
  let L := (Real.log (n : ℝ)) ^ D
  let P := (n : ℝ) ^ ((1 : ℝ) / 20)
  have hL : 0 < L := Real.rpow_pos_of_pos hlog _
  have hP : 0 < P := Real.rpow_pos_of_pos hnreal _
  have hbound : (8 / 3 : ℝ) * L ≤ P := by
    calc
      (8 / 3 : ℝ) * L ≤ |(8 / 3 : ℝ) * L| := le_abs_self _
      _ ≤ |P| := by simpa only [L, P, Real.norm_eq_abs] using hsmall
      _ = P := abs_of_pos hP
  have hdiv : (4 / 3 : ℝ) / P ≤ (1 / L) / 2 := by
    rw [show (1 / L) / 2 = 1 / (2 * L) by ring]
    apply (div_le_div_iff₀ hP (by positivity : 0 < 2 * L)).mpr
    nlinarith
  rw [show -(1 : ℝ) / 20 = -((1 : ℝ) / 20) by ring,
    Real.rpow_neg hnreal.le, inv_eq_one_div]
  calc
    (4 / 3 : ℝ) * (1 / (n : ℝ) ^ ((1 : ℝ) / 20)) = (4 / 3 : ℝ) / P := by
      dsimp only [P]
      ring
    _ ≤ (1 / L) / 2 := hdiv
    _ = logarithmicTailTolerance n D / 2 := by
      dsimp only [L, logarithmicTailTolerance]
      rw [Real.rpow_neg hlog.le]
      ring

/-- At logarithmic rank, the renewal-scale positive cutoff has a full
inverse-logarithmic complement-tail budget. -/
theorem eventually_measure_renewalScalePositiveStrictCutoffComplementTail_le_logTail
    {R D : ℝ} (hR : 2 ≤ R) (hD : 0 ≤ D) :
    ∀ᶠ n : ℕ in atTop,
      let r := logarithmicHiddenRank R n
      let q := logarithmicTailTolerance n (D + 5)
      (initializationProbabilitySpace n r :
        Measure (InitializationCoordinate n r → ℝ))
        (initializationActualStrictComplementSourceTailEvent n r
          (generalDeltaStrictTailDegree n r q 1 (1 / (n : ℝ) ^ 20))
          (renewalScalePositiveStrictCutoff n r
            (generalDeltaStrictTailDegree n r q 1 (1 / (n : ℝ) ^ 20)))
          ((n : ℝ) ^ (-(1 : ℝ) / 10))) ≤
        ENNReal.ofReal (logarithmicTailTolerance n D) := by
  have hqOne := eventually_logarithmicTailTolerance_lt
    (by linarith : 0 < D + 5) zero_lt_one
  have hrankPos :=
    (tendsto_logarithmicHiddenRank_atTop (by linarith : 0 < R)).eventually
      (eventually_gt_atTop 0)
  have hmarkov := eventually_renewalScaleCutoffMarkovCharge_le_half_logTail D
  have hscale := eventually_const_mul_logarithmicTailTolerance_succ_lt
    4 (D + 4) (by norm_num)
  have hlog : ∀ᶠ n : ℕ in atTop, 1 ≤ Real.log (n : ℝ) :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually
      (eventually_ge_atTop 1)
  filter_upwards [eventually_gt_atTop 1, hrankPos, hqOne, hmarkov, hscale, hlog] with
    n hn hrankPos hqOne hmarkov hscale hlog
  let r := logarithmicHiddenRank R n
  let q := logarithmicTailTolerance n (D + 5)
  let p := (4 / 3 : ℝ) * (n : ℝ) ^ (-(1 : ℝ) / 20)
  have hq : 0 < q := logarithmicTailTolerance_pos hn (D + 5)
  have hp : 0 ≤ p := by dsimp [p]; positivity
  have hpbound : p ≤ logarithmicTailTolerance n D / 2 := by
    simpa only [p] using hmarkov
  have hqbound : 2 * q ≤ logarithmicTailTolerance n D / 2 := by
    have hmiddle : logarithmicTailTolerance n (D + 4) ≤
        logarithmicTailTolerance n D :=
      logarithmicTailTolerance_antitone_of_log_ge_one hlog (by linarith)
    have hstep : 4 * q ≤ logarithmicTailTolerance n (D + 4) := by
      simpa only [q, show D + 4 + 1 = D + 5 by ring] using hscale.le
    linarith
  have htail := measure_initializationActualStrictComplementSourceTailEvent_renewalScaleCutoff
    n r (by omega) (by dsimp only [r]; omega) hq hqOne.le
      (by exact_mod_cast (show 1 ≤ n by omega))
  dsimp only at htail ⊢
  calc
    _ ≤ ENNReal.ofReal (2 * q) + ENNReal.ofReal p := by simpa only [r, q, p] using htail
    _ = ENNReal.ofReal (2 * q + p) := by rw [ENNReal.ofReal_add (by positivity) hp]
    _ ≤ ENNReal.ofReal (logarithmicTailTolerance n D) :=
      ENNReal.ofReal_le_ofReal (by linarith)

#print axioms measure_initializationActualStrictComplementSourceTailEvent_renewalScaleCutoff
#print axioms eventually_measure_renewalScalePositiveStrictCutoffComplementTail_le_logTail

end

end MMNNTrain
