import MMNNTrain.Initialization.EntryEvent.InitializationFullEntryDirectTaylorExplicitTailDegreeCertificate
import Mathlib.Analysis.SpecificLimits.Normed

/-!
Existence, but not a rate, for the scalar degree selected by the explicit
full-entry complex-Cauchy tail.  The full-entry amplitude may be far too large
for the manuscript's economical logarithmic degree schedule; this module only
records the elementary fact that geometric decay beats the fixed degree-eleven
polynomial for fixed parameters.
-/

namespace MMNNTrain

open Filter Topology

noncomputable section

/-- The degree-eleven loss in the explicit full-entry Cauchy bound is dominated
by its radius-two geometric factor as the degree tends to infinity. -/
theorem tendsto_invTwo_pow_succ_mul_pow_eleven :
    Tendsto (fun M : ℕ ↦
      ((2 : ℝ)⁻¹) ^ (M + 1) * (M + 1 : ℝ) ^ 11) atTop (𝓝 0) := by
  have hbase := tendsto_pow_const_mul_const_pow_of_lt_one 11
    (r := (2 : ℝ)⁻¹) (by positivity) (by norm_num)
  have hshift := hbase.comp (tendsto_add_atTop_nat 1)
  simpa [Function.comp_def, Nat.cast_add, Nat.cast_one, mul_comm] using hshift

/-- For every positive tolerance and every fixed scalar amplitude, some degree
at least ten satisfies the explicit geometric-times-polynomial bound.  This is
an existence statement only: it provides no useful dependence of the degree on
the amplitude or on the width. -/
theorem exists_invTwo_pow_succ_mul_pow_eleven_mul_le
    (C ε : ℝ) (hε : 0 < ε) :
    ∃ M : ℕ, 10 ≤ M ∧
      ((2 : ℝ)⁻¹) ^ (M + 1) * (C * (M + 1 : ℝ) ^ 11) ≤ ε := by
  have htail : Tendsto (fun M : ℕ ↦
      C * (((2 : ℝ)⁻¹) ^ (M + 1) * (M + 1 : ℝ) ^ 11)) atTop (𝓝 0) :=
    by
      simpa using tendsto_invTwo_pow_succ_mul_pow_eleven.const_mul C
  obtain ⟨N, hN⟩ := eventually_atTop.1
    (htail.eventually (Iio_mem_nhds hε))
  refine ⟨max 10 N, le_max_left _ _, ?_⟩
  have hlt := hN (max 10 N) (le_max_right _ _)
  calc
    ((2 : ℝ)⁻¹) ^ (max 10 N + 1) *
        (C * (max 10 N + 1 : ℝ) ^ 11) =
        C * (((2 : ℝ)⁻¹) ^ (max 10 N + 1) *
          (max 10 N + 1 : ℝ) ^ 11) := by ring
    _ ≤ ε := hlt.le

/-- The explicit full-entry Cauchy degree certificate is inhabited at every
positive tolerance.  It is deliberately nonquantitative, so it does not
assert the manuscript's intended degree scale. -/
theorem exists_fullEntryDirectTaylorExplicitTailDegreeCertificate
    (n r : ℕ) (W H ε : ℝ) (hε : 0 < ε) :
    ∃ M : ℕ, FullEntryDirectTaylorExplicitTailDegreeCertificate n r W H M ε := by
  let C : ℝ := √(11 : ℝ) * entryComplexOuterFeatureRadiusTwoEnvelope n r W H *
    √(1 + (r : ℝ) * W ^ 2)
  obtain ⟨M, hM, htail⟩ := exists_invTwo_pow_succ_mul_pow_eleven_mul_le C ε hε
  refine ⟨M, hM, ?_⟩
  change ((2 : ℝ)⁻¹) ^ (M + 1) *
      (√(11 : ℝ) * entryComplexOuterFeatureRadiusTwoEnvelope n r W H *
        (M + 1 : ℝ) ^ 11 * √(1 + (r : ℝ) * W ^ 2)) ≤ ε
  calc
    ((2 : ℝ)⁻¹) ^ (M + 1) *
        (√(11 : ℝ) * entryComplexOuterFeatureRadiusTwoEnvelope n r W H *
          (M + 1 : ℝ) ^ 11 * √(1 + (r : ℝ) * W ^ 2)) =
        ((2 : ℝ)⁻¹) ^ (M + 1) *
          (C * (M + 1 : ℝ) ^ 11) := by
      dsimp only [C]
      ring
    _ ≤ ε := htail

end

end MMNNTrain
