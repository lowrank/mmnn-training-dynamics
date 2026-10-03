import MMNNTrain.Initialization.EntryEvent.InitializationFullEntryFactorialHiddenUniformTail

/-!
Finite outer-affine propagation of the uniform hidden Taylor tails on the
full-entry factorial hidden good event.
-/

namespace MMNNTrain

open Set

noncomputable section

/-- The literal outer affine phase differs from the finite sum of the hidden
source Taylor candidates by the outer-row `ℓ¹` weighted hidden error. -/
theorem initializationFullEntryFactorialCauchyHiddenGoodEvent_outerPhase_abs_sub_hiddenTaylorCandidates_le
    {n r : ℕ} (B A W H : ℝ) {z : InitializationCoordinate n r → ℝ}
    (hcenter : 1 ≤ ((n : ℝ) + 1) * H) (hW : 0 ≤ W)
    (hz : z ∈ initializationFullEntryFactorialCauchyHiddenGoodEvent n r B A W H)
    (k : Fin n) (M : ℕ) {x : ℝ} (hx : x ∈ Icc (-1 : ℝ) 1) :
    |outerPhase (decodeInitialization z).1 (decodeInitialization z).2 k x -
        ((decodeInitialization z).1.outerBias k + ∑ i,
          (decodeInitialization z).1.outerWeight k i *
            sourcePolynomialTest
              (sourceTaylorPolynomial
                (hiddenCoordinate (decodeInitialization z).1
                  (decodeInitialization z).2 i) M) x)| ≤
      (r : ℝ) * W *
        (2 * (((n : ℝ) + 1) * H) * (1 / 2 : ℝ) ^ (M + 1)) := by
  let E : ℝ := 2 * (((n : ℝ) + 1) * H) * (1 / 2 : ℝ) ^ (M + 1)
  have hC : 0 ≤ ((n : ℝ) + 1) * H := le_trans (by norm_num) hcenter
  have hE : 0 ≤ E := by
    dsimp only [E]
    positivity
  have houter := fullEntryEvent_decoded_outerWeight_bounds B A W H z hz.1
  have hhidden : ∀ i : Fin r,
      |hiddenCoordinate (decodeInitialization z).1 (decodeInitialization z).2 i x -
          sourcePolynomialTest
            (sourceTaylorPolynomial
              (hiddenCoordinate (decodeInitialization z).1
                (decodeInitialization z).2 i) M) x| ≤ E := by
    intro i
    simpa only [E] using
      initializationFullEntryFactorialCauchyHiddenGoodEvent_hiddenCoordinate_abs_sub_sourceTaylorPolynomial_le_uniform
        B A W H hcenter hz i M hx
  unfold outerPhase hiddenCurve
  have hsum :
      (decodeInitialization z).1.outerBias k + ∑ i,
          (decodeInitialization z).1.outerWeight k i *
            hiddenCoordinate (decodeInitialization z).1 (decodeInitialization z).2 i x -
        ((decodeInitialization z).1.outerBias k + ∑ i,
          (decodeInitialization z).1.outerWeight k i *
            sourcePolynomialTest
              (sourceTaylorPolynomial
                (hiddenCoordinate (decodeInitialization z).1
                  (decodeInitialization z).2 i) M) x) =
        ∑ i, (decodeInitialization z).1.outerWeight k i *
          (hiddenCoordinate (decodeInitialization z).1 (decodeInitialization z).2 i x -
            sourcePolynomialTest
              (sourceTaylorPolynomial
                (hiddenCoordinate (decodeInitialization z).1
                  (decodeInitialization z).2 i) M) x) := by
    calc
      _ = (∑ i, (decodeInitialization z).1.outerWeight k i *
          hiddenCoordinate (decodeInitialization z).1 (decodeInitialization z).2 i x) -
          ∑ i, (decodeInitialization z).1.outerWeight k i *
            sourcePolynomialTest
              (sourceTaylorPolynomial
                (hiddenCoordinate (decodeInitialization z).1
                  (decodeInitialization z).2 i) M) x := by ring
      _ = ∑ i, ((decodeInitialization z).1.outerWeight k i *
          hiddenCoordinate (decodeInitialization z).1 (decodeInitialization z).2 i x -
          (decodeInitialization z).1.outerWeight k i *
            sourcePolynomialTest
              (sourceTaylorPolynomial
                (hiddenCoordinate (decodeInitialization z).1
                  (decodeInitialization z).2 i) M) x) :=
        by
          rw [Finset.sum_sub_distrib]
      _ = _ := by
        apply Finset.sum_congr rfl
        intro i _
        ring
  rw [hsum]
  calc
    |∑ i, (decodeInitialization z).1.outerWeight k i *
        (hiddenCoordinate (decodeInitialization z).1 (decodeInitialization z).2 i x -
          sourcePolynomialTest
            (sourceTaylorPolynomial
              (hiddenCoordinate (decodeInitialization z).1
                (decodeInitialization z).2 i) M) x)| ≤
        ∑ i, |(decodeInitialization z).1.outerWeight k i| *
          |hiddenCoordinate (decodeInitialization z).1 (decodeInitialization z).2 i x -
            sourcePolynomialTest
              (sourceTaylorPolynomial
                (hiddenCoordinate (decodeInitialization z).1
                  (decodeInitialization z).2 i) M) x| := by
      calc
        _ ≤ ∑ i, |(decodeInitialization z).1.outerWeight k i *
          (hiddenCoordinate (decodeInitialization z).1 (decodeInitialization z).2 i x -
            sourcePolynomialTest
              (sourceTaylorPolynomial
                (hiddenCoordinate (decodeInitialization z).1
                  (decodeInitialization z).2 i) M) x)| := Finset.abs_sum_le_sum_abs _ _
        _ = _ := by simp_rw [abs_mul]
    _ ≤ ∑ _i : Fin r, W * E := by
      apply Finset.sum_le_sum
      intro i _
      exact mul_le_mul (houter k i) (hhidden i) (abs_nonneg _) hW
    _ = (r : ℝ) * W * E := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul]
      ring
    _ = _ := by rfl

end

end MMNNTrain
