import MMNNTrain.Initialization.EntryEvent.InitializationFullEntryFactorialOuterSineTail

/-!
The deterministic finite-row transfer from a uniform hidden Taylor error to
the corresponding outer-affine phase error.  This is deliberately independent
of the event used to obtain the hidden bound.
-/

namespace MMNNTrain

noncomputable section

/-- A componentwise hidden Taylor approximation with error at most `E`
induces an outer-phase error at most the row-size bound `r * W * E`. -/
theorem outerPhase_abs_sub_hiddenTaylorCandidate_le_of_uniform_hidden_bound
    {n r : ℕ} (fixed : FixedParameters n r) (trainable : TrainableParameters n r)
    (W E : ℝ) (hW : 0 ≤ W) (houter : ∀ k i, |fixed.outerWeight k i| ≤ W)
    (k : Fin n) (M : ℕ) (x : ℝ)
    (hhidden : ∀ i : Fin r,
      |hiddenCoordinate fixed trainable i x -
          sourcePolynomialTest
            (sourceTaylorPolynomial (hiddenCoordinate fixed trainable i) M) x| ≤ E) :
    |outerPhase fixed trainable k x -
        outerPhaseHiddenTaylorCandidate fixed trainable k M x| ≤
      (r : ℝ) * W * E := by
  unfold outerPhase outerPhaseHiddenTaylorCandidate hiddenCurve
  have hsum :
      fixed.outerBias k + ∑ i, fixed.outerWeight k i * hiddenCoordinate fixed trainable i x -
        (fixed.outerBias k + ∑ i, fixed.outerWeight k i *
          sourcePolynomialTest
            (sourceTaylorPolynomial (hiddenCoordinate fixed trainable i) M) x) =
        ∑ i, fixed.outerWeight k i *
          (hiddenCoordinate fixed trainable i x -
            sourcePolynomialTest
              (sourceTaylorPolynomial (hiddenCoordinate fixed trainable i) M) x) := by
    calc
      _ = (∑ i, fixed.outerWeight k i * hiddenCoordinate fixed trainable i x) -
          ∑ i, fixed.outerWeight k i *
            sourcePolynomialTest
              (sourceTaylorPolynomial (hiddenCoordinate fixed trainable i) M) x := by ring
      _ = ∑ i, (fixed.outerWeight k i * hiddenCoordinate fixed trainable i x -
          fixed.outerWeight k i *
            sourcePolynomialTest
              (sourceTaylorPolynomial (hiddenCoordinate fixed trainable i) M) x) := by
        rw [Finset.sum_sub_distrib]
      _ = _ := by
        apply Finset.sum_congr rfl
        intro i _
        ring
  rw [hsum]
  calc
    |∑ i, fixed.outerWeight k i *
        (hiddenCoordinate fixed trainable i x -
          sourcePolynomialTest
            (sourceTaylorPolynomial (hiddenCoordinate fixed trainable i) M) x)| ≤
        ∑ i, |fixed.outerWeight k i| *
          |hiddenCoordinate fixed trainable i x -
            sourcePolynomialTest
              (sourceTaylorPolynomial (hiddenCoordinate fixed trainable i) M) x| := by
      calc
        _ ≤ ∑ i, |fixed.outerWeight k i *
          (hiddenCoordinate fixed trainable i x -
            sourcePolynomialTest
              (sourceTaylorPolynomial (hiddenCoordinate fixed trainable i) M) x)| :=
          Finset.abs_sum_le_sum_abs _ _
        _ = _ := by simp_rw [abs_mul]
    _ ≤ ∑ _i : Fin r, W * E := by
      apply Finset.sum_le_sum
      intro i _
      exact mul_le_mul (houter k i) (hhidden i) (abs_nonneg _) hW
    _ = (r : ℝ) * W * E := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      ring

end

end MMNNTrain
