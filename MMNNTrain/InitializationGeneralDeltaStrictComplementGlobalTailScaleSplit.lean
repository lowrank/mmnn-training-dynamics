import MMNNTrain.InitializationGeneralDeltaStrictComplementGlobalTailRate

/-!
The split-budget Hilbert--Schmidt ledger for the global general-`δ` tail.

The deterministic Cauchy approximation and the high-sector cutoff contribute
separately to the Hilbert--Schmidt radius.  Splitting a chosen logarithmic
budget between them is the shortest useful interface for the remaining scale
selection argument: it introduces no new probability estimate.
-/

namespace MMNNTrain

open MeasureTheory Set
open scoped ENNReal

noncomputable section

/-- Two half-budgets control the Hilbert--Schmidt radius used by the
strict-complement Gaussian Markov bound. -/
theorem strictComplement_hsScale_le_of_split
    {r M : ℕ} {tolerance tau budget : ℝ}
    (htolerance : tolerance ≤ budget / 2)
    (hcutoff : tau * Real.sqrt (((r + 1) * (M + 1) : ℕ) : ℝ) ≤ budget / 2) :
    tolerance + tau * Real.sqrt (((r + 1) * (M + 1) : ℕ) : ℝ) ≤ budget := by
  calc
    tolerance + tau * Real.sqrt (((r + 1) * (M + 1) : ℕ) : ℝ) ≤
        budget / 2 + budget / 2 := add_le_add htolerance hcutoff
    _ = budget := by ring

/-- A logarithmic cutoff budget and a logarithmic square-root dimension bound
combine by adding their exponents. -/
theorem strictComplement_cutoffTerm_le_of_logBudgets
    {n r M : ℕ} {tau A B C : ℝ}
    (hlog : 1 < Real.log (n : ℝ))
    (htau : tau ≤ (Real.log (n : ℝ)) ^ B / 2)
    (hdimension : Real.sqrt (((r + 1) * (M + 1) : ℕ) : ℝ) ≤
      (Real.log (n : ℝ)) ^ C)
    (hexponents : B + C ≤ A) :
    tau * Real.sqrt (((r + 1) * (M + 1) : ℕ) : ℝ) ≤
      (Real.log (n : ℝ)) ^ A / 2 := by
  let L : ℝ := Real.log (n : ℝ)
  have hL : 1 < L := hlog
  have hLpos : 0 < L := zero_lt_one.trans hL
  have hright : 0 ≤ L ^ B / 2 :=
    div_nonneg (Real.rpow_pos_of_pos hLpos B).le (by norm_num)
  calc
    tau * Real.sqrt (((r + 1) * (M + 1) : ℕ) : ℝ) ≤
        (L ^ B / 2) * L ^ C :=
      mul_le_mul (by simpa only [L] using htau) (by simpa only [L] using hdimension)
        (Real.sqrt_nonneg _) hright
    _ = L ^ (B + C) / 2 := by
      calc
        (L ^ B / 2) * L ^ C = (L ^ B * L ^ C) / 2 := by ring
        _ = L ^ (B + C) / 2 := by rw [← Real.rpow_add hLpos.le]
    _ ≤ L ^ A / 2 :=
      (div_le_div_iff_of_pos_right (by norm_num : (0 : ℝ) < 2)).mpr
        (Real.rpow_le_rpow_of_exponent_le hL.le hexponents)

/-- Independent log-power bounds for the rank and degree give the required
log-power bound for the square root of their product. -/
theorem strictComplement_sqrtRankDegree_le_of_logBudgets
    {n r M : ℕ} {R S : ℝ}
    (hlog : 1 < Real.log (n : ℝ))
    (hrank : ((r + 1 : ℕ) : ℝ) ≤ (Real.log (n : ℝ)) ^ R)
    (hdegree : ((M + 1 : ℕ) : ℝ) ≤ (Real.log (n : ℝ)) ^ S) :
    Real.sqrt (((r + 1) * (M + 1) : ℕ) : ℝ) ≤
      (Real.log (n : ℝ)) ^ ((R + S) / 2) := by
  let L : ℝ := Real.log (n : ℝ)
  have hL : 1 < L := hlog
  have hLpos : 0 < L := zero_lt_one.trans hL
  have hproduct : (((r + 1) * (M + 1) : ℕ) : ℝ) ≤ L ^ (R + S) := by
    calc
      (((r + 1) * (M + 1) : ℕ) : ℝ) =
          ((r + 1 : ℕ) : ℝ) * ((M + 1 : ℕ) : ℝ) := by norm_num
      _ ≤ L ^ R * L ^ S :=
        mul_le_mul (by simpa only [L] using hrank) (by simpa only [L] using hdegree)
          (Nat.cast_nonneg _) (Real.rpow_pos_of_pos hLpos R).le
      _ = L ^ (R + S) := by rw [← Real.rpow_add hLpos.le]
  apply (sq_le_sq₀ (Real.sqrt_nonneg _)
    (Real.rpow_pos_of_pos hLpos ((R + S) / 2)).le).mp
  calc
    Real.sqrt (((r + 1) * (M + 1) : ℕ) : ℝ) ^ 2 =
        (((r + 1) * (M + 1) : ℕ) : ℝ) :=
      Real.sq_sqrt (Nat.cast_nonneg _)
    _ ≤ L ^ (R + S) := hproduct
    _ = (L ^ ((R + S) / 2)) ^ 2 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hLpos.le]
      congr 1
      ring

/-- The general-`δ` global strict-complement tail has the desired
inverse-logarithmic Markov charge once its approximation and cutoff terms
each consume at most half of the chosen Hilbert--Schmidt scale budget. -/
theorem generalDelta_logDegree_strictComplement_globalLogarithmicTail_of_splitScale
    (n r : ℕ) (hn : n ≠ 0) (hr : r ≠ 0)
    {δ meshD tolerance tau A tailD : ℝ}
    (hδ : 0 < δ) (hδone : δ ≤ 1) (hmeshD : 0 < meshD)
    (htolerance : 0 < tolerance) (htau : 0 ≤ tau) (htailD : 0 ≤ tailD)
    (hlog : 1 < Real.log (n : ℝ))
    (hscaleTolerance : tolerance ≤ (Real.log (n : ℝ)) ^ A / 2)
    (hscaleCutoff : tau * Real.sqrt (((r + 1) *
      (generalDeltaStrictTailDegree n r δ meshD tolerance + 1) : ℕ) : ℝ) ≤
        (Real.log (n : ℝ)) ^ A / 2) :
    (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
      (initializationActualStrictComplementSourceTailEvent n r
        (generalDeltaStrictTailDegree n r δ meshD tolerance) tau
        (strictComplementMarkovRadius n A tailD)) ≤
      ENNReal.ofReal (2 * δ) +
        ENNReal.ofReal ((Real.log (n : ℝ)) ^ (-tailD)) := by
  apply generalDelta_logDegree_strictComplement_globalLogarithmicTail n r hn hr
    hδ hδone hmeshD htolerance htau htailD hlog
  · exact add_nonneg htolerance.le (mul_nonneg htau (Real.sqrt_nonneg _))
  · exact strictComplement_hsScale_le_of_split hscaleTolerance hscaleCutoff

/-- A three-line exponent ledger reduces the global general-`δ` source tail
to the two genuinely analytic estimates: Taylor tolerance and square-root
rank-degree size. -/
theorem generalDelta_logDegree_strictComplement_globalLogarithmicTail_of_logBudgets
    (n r : ℕ) (hn : n ≠ 0) (hr : r ≠ 0)
    {δ meshD tolerance tau A B C tailD : ℝ}
    (hδ : 0 < δ) (hδone : δ ≤ 1) (hmeshD : 0 < meshD)
    (htolerance : 0 < tolerance) (htau : 0 ≤ tau) (htailD : 0 ≤ tailD)
    (hlog : 1 < Real.log (n : ℝ))
    (hscaleTolerance : tolerance ≤ (Real.log (n : ℝ)) ^ A / 2)
    (hscaleCutoff : tau ≤ (Real.log (n : ℝ)) ^ B / 2)
    (hscaleDimension : Real.sqrt (((r + 1) *
      (generalDeltaStrictTailDegree n r δ meshD tolerance + 1) : ℕ) : ℝ) ≤
        (Real.log (n : ℝ)) ^ C)
    (hexponents : B + C ≤ A) :
    (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
      (initializationActualStrictComplementSourceTailEvent n r
        (generalDeltaStrictTailDegree n r δ meshD tolerance) tau
        (strictComplementMarkovRadius n A tailD)) ≤
      ENNReal.ofReal (2 * δ) +
        ENNReal.ofReal ((Real.log (n : ℝ)) ^ (-tailD)) := by
  apply generalDelta_logDegree_strictComplement_globalLogarithmicTail_of_splitScale
    n r hn hr hδ hδone hmeshD htolerance htau htailD hlog hscaleTolerance
  exact strictComplement_cutoffTerm_le_of_logBudgets hlog hscaleCutoff hscaleDimension
    hexponents

/-- The rank and degree logarithmic ledger can be supplied separately to the
global strict-complement tail.  The remaining inputs are precisely the three
manuscript schedule bounds and their exponent comparison. -/
theorem generalDelta_logDegree_strictComplement_globalLogarithmicTail_of_rankDegreeBudgets
    (n r : ℕ) (hn : n ≠ 0) (hr : r ≠ 0)
    {δ meshD tolerance tau A B R S tailD : ℝ}
    (hδ : 0 < δ) (hδone : δ ≤ 1) (hmeshD : 0 < meshD)
    (htolerance : 0 < tolerance) (htau : 0 ≤ tau) (htailD : 0 ≤ tailD)
    (hlog : 1 < Real.log (n : ℝ))
    (hscaleTolerance : tolerance ≤ (Real.log (n : ℝ)) ^ A / 2)
    (hscaleCutoff : tau ≤ (Real.log (n : ℝ)) ^ B / 2)
    (hrank : ((r + 1 : ℕ) : ℝ) ≤ (Real.log (n : ℝ)) ^ R)
    (hdegree : ((generalDeltaStrictTailDegree n r δ meshD tolerance + 1 : ℕ) : ℝ) ≤
      (Real.log (n : ℝ)) ^ S)
    (hexponents : B + (R + S) / 2 ≤ A) :
    (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
      (initializationActualStrictComplementSourceTailEvent n r
        (generalDeltaStrictTailDegree n r δ meshD tolerance) tau
        (strictComplementMarkovRadius n A tailD)) ≤
      ENNReal.ofReal (2 * δ) +
        ENNReal.ofReal ((Real.log (n : ℝ)) ^ (-tailD)) := by
  apply generalDelta_logDegree_strictComplement_globalLogarithmicTail_of_logBudgets
    n r hn hr hδ hδone hmeshD htolerance htau htailD hlog hscaleTolerance hscaleCutoff
  · exact strictComplement_sqrtRankDegree_le_of_logBudgets hlog hrank hdegree
  · exact hexponents

end

end MMNNTrain
