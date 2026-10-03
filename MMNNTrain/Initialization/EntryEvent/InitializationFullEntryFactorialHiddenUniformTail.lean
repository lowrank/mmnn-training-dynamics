import MMNNTrain.Initialization.EntryEvent.InitializationFullEntryFactorialHiddenSourceTail

/-!
A uniform source-interval form of the hidden factorial Taylor tail.
-/

namespace MMNNTrain

open Set

noncomputable section

/-- The full-entry factorial hidden tail is uniformly geometric on the source
interval. -/
theorem initializationFullEntryFactorialCauchyHiddenGoodEvent_hiddenCoordinate_abs_sub_sourceTaylorPolynomial_le_uniform
    {n r : ℕ} (B A W H : ℝ) {z : InitializationCoordinate n r → ℝ}
    (hcenter : 1 ≤ ((n : ℝ) + 1) * H)
    (hz : z ∈ initializationFullEntryFactorialCauchyHiddenGoodEvent n r B A W H)
    (i : Fin r) (M : ℕ) {x : ℝ} (hx : x ∈ Icc (-1 : ℝ) 1) :
    |hiddenCoordinate (decodeInitialization z).1 (decodeInitialization z).2 i x -
        sourcePolynomialTest
          (sourceTaylorPolynomial
            (hiddenCoordinate (decodeInitialization z).1 (decodeInitialization z).2 i) M) x| ≤
      2 * (((n : ℝ) + 1) * H) * (1 / 2 : ℝ) ^ (M + 1) := by
  have htail :=
    initializationFullEntryFactorialCauchyHiddenGoodEvent_hiddenCoordinate_abs_sub_sourceTaylorPolynomial_le
      B A W H hcenter hz i M hx
  let ρ : ℝ := (1 / 2 : ℝ) * |(x + 1) / 2|
  have hρnonneg : 0 ≤ ρ := by positivity
  have hρle : ρ ≤ 1 / 2 := by
    dsimp only [ρ]
    rw [abs_of_nonneg]
    · nlinarith [hx.2]
    · linarith [hx.1]
  have hdenom : 0 < 1 - ρ := by linarith
  have hinv : (1 - ρ)⁻¹ ≤ 2 := by
    apply (inv_le_iff_one_le_mul₀ hdenom).2
    nlinarith [hρle]
  have hpow : ρ ^ (M + 1) ≤ (1 / 2 : ℝ) ^ (M + 1) :=
    pow_le_pow_left₀ hρnonneg hρle _
  have hC : 0 ≤ ((n : ℝ) + 1) * H := le_trans (by norm_num) hcenter
  change _ ≤ 2 * (((n : ℝ) + 1) * H) * (1 / 2 : ℝ) ^ (M + 1)
  calc
    _ ≤ (((n : ℝ) + 1) * H) * ρ ^ (M + 1) * (1 - ρ)⁻¹ := by
      simpa only [ρ] using htail
    _ ≤ (((n : ℝ) + 1) * H) * (1 / 2 : ℝ) ^ (M + 1) * 2 := by
      gcongr
    _ = _ := by ring

end

end MMNNTrain
