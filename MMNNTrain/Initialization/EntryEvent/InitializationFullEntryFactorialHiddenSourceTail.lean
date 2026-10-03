import MMNNTrain.Initialization.EntryEvent.InitializationFullEntryFactorialCauchyHiddenGoodEvent

/-!
The hidden analytic good event gives a source-interval Taylor-polynomial tail
for every actual initialized hidden coordinate.
-/

namespace MMNNTrain

open Set

noncomputable section

/-- On the full-entry factorial hidden good event, an actual hidden coordinate
is close to its source Taylor polynomial at every source point. -/
theorem initializationFullEntryFactorialCauchyHiddenGoodEvent_hiddenCoordinate_abs_sub_sourceTaylorPolynomial_le
    {n r : ℕ} (B A W H : ℝ) {z : InitializationCoordinate n r → ℝ}
    (hcenter : 1 ≤ ((n : ℝ) + 1) * H)
    (hz : z ∈ initializationFullEntryFactorialCauchyHiddenGoodEvent n r B A W H)
    (i : Fin r) (M : ℕ) {x : ℝ} (hx : x ∈ Icc (-1 : ℝ) 1) :
    |hiddenCoordinate (decodeInitialization z).1 (decodeInitialization z).2 i x -
        sourcePolynomialTest
          (sourceTaylorPolynomial
            (hiddenCoordinate (decodeInitialization z).1 (decodeInitialization z).2 i) M) x| ≤
      (((n : ℝ) + 1) * H) *
        ((1 / 2 : ℝ) * |(x + 1) / 2|) ^ (M + 1) *
          (1 - (1 / 2 : ℝ) * |(x + 1) / 2|)⁻¹ := by
  have ht : (x + 1) / 2 ∈ Icc (0 : ℝ) 1 := by
    constructor <;> linarith [hx.1, hx.2]
  have hqt : (1 / 2 : ℝ) * |(x + 1) / 2| < 1 := by
    rw [abs_of_nonneg ht.1]
    nlinarith [ht.2]
  have htail :=
    initializationFullEntryFactorialCauchyHiddenGoodEvent_abs_sub_taylorWithinEval_le
      B A W H hcenter hz i M ht hqt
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

end

end MMNNTrain
