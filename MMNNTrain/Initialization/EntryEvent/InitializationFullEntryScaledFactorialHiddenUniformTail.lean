import MMNNTrain.Initialization.EntryEvent.InitializationFullEntryScaledFactorialCauchyHiddenTail

/-!
The calibrated factorial-Cauchy hidden event has the original uniform
geometric rate, with its common rescaling amplitude kept explicit.
-/

namespace MMNNTrain

open Set

noncomputable section

/-- The rescaled all-order event controls an initialized hidden coordinate at
each source point by its Taylor candidate. -/
theorem initializationFullEntryScaledFactorialCauchyHiddenGoodEvent_hiddenCoordinate_abs_sub_sourceTaylorPolynomial_le
    {n r : ℕ} (B A W H : ℝ) {L : ℝ} {z : InitializationCoordinate n r → ℝ}
    (hL : 1 ≤ L) (hcenter : 1 ≤ ((n : ℝ) + 1) * H)
    (hz : z ∈ initializationFullEntryScaledFactorialCauchyHiddenGoodEvent n r B A W H L)
    (i : Fin r) (M : ℕ) {x : ℝ} (hx : x ∈ Icc (-1 : ℝ) 1) :
    |hiddenCoordinate (decodeInitialization z).1 (decodeInitialization z).2 i x -
        sourcePolynomialTest
          (sourceTaylorPolynomial
            (hiddenCoordinate (decodeInitialization z).1 (decodeInitialization z).2 i) M) x| ≤
      (L * (((n : ℝ) + 1) * H)) * ((1 / 2 : ℝ) * |(x + 1) / 2|) ^ (M + 1) *
          (1 - (1 / 2 : ℝ) * |(x + 1) / 2|)⁻¹ := by
  have ht : (x + 1) / 2 ∈ Icc (0 : ℝ) 1 := by
    constructor <;> linarith [hx.1, hx.2]
  have hqt : (1 / 2 : ℝ) * |(x + 1) / 2| < 1 := by
    rw [abs_of_nonneg ht.1]
    nlinarith [ht.2]
  have htail :=
    initializationFullEntryScaledFactorialCauchyHiddenGoodEvent_abs_sub_taylorWithinEval_le
      B A W H hL hcenter hz i M ht hqt
  rw [sourcePolynomialTest_sourceTaylorPolynomial]
  have hrescaled :
      sourceTaylorRescaled
        (hiddenCoordinate (decodeInitialization z).1 (decodeInitialization z).2 i)
        ((x + 1) / 2) =
        hiddenCoordinate (decodeInitialization z).1 (decodeInitialization z).2 i x := by
    unfold sourceTaylorRescaled
    congr 1
    ring
  rw [hrescaled] at htail
  exact htail

/-- The calibrated all-order hidden tail is uniformly geometric on the source
interval. -/
theorem initializationFullEntryScaledFactorialCauchyHiddenGoodEvent_hiddenCoordinate_abs_sub_sourceTaylorPolynomial_le_uniform
    {n r : ℕ} (B A W H : ℝ) {L : ℝ} {z : InitializationCoordinate n r → ℝ}
    (hL : 1 ≤ L) (hcenter : 1 ≤ ((n : ℝ) + 1) * H)
    (hz : z ∈ initializationFullEntryScaledFactorialCauchyHiddenGoodEvent n r B A W H L)
    (i : Fin r) (M : ℕ) {x : ℝ} (hx : x ∈ Icc (-1 : ℝ) 1) :
    |hiddenCoordinate (decodeInitialization z).1 (decodeInitialization z).2 i x -
        sourcePolynomialTest
          (sourceTaylorPolynomial
            (hiddenCoordinate (decodeInitialization z).1 (decodeInitialization z).2 i) M) x| ≤
      L * (2 * (((n : ℝ) + 1) * H)) * (1 / 2 : ℝ) ^ (M + 1) := by
  have htail :=
    initializationFullEntryScaledFactorialCauchyHiddenGoodEvent_hiddenCoordinate_abs_sub_sourceTaylorPolynomial_le
      B A W H hL hcenter hz i M hx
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
  have hLC : 0 ≤ L * (((n : ℝ) + 1) * H) := by positivity
  change _ ≤ L * (2 * (((n : ℝ) + 1) * H)) * (1 / 2 : ℝ) ^ (M + 1)
  calc
    _ ≤ (L * (((n : ℝ) + 1) * H)) * ρ ^ (M + 1) * (1 - ρ)⁻¹ := by
      simpa only [ρ] using htail
    _ ≤ (L * (((n : ℝ) + 1) * H) * (1 / 2 : ℝ) ^ (M + 1)) * 2 := by
      gcongr
    _ = _ := by ring

end

end MMNNTrain
