import MMNNTrain.Initialization.Covariance.InitializationOuterFeatureMatrixFiberDirectTaylorActualConditionalError

/-!
The pathwise bridge from the row-truncated direct-Taylor Gram to the bounded
actual-test Gram outside the existing row-failure union.
-/

namespace MMNNTrain

noncomputable section

namespace RealTrigPolynomial

/-- Outside the retained-row failure union, the row-truncated direct-Taylor
sum differs from the bounded-test sum by its deterministic conditional cap. -/
theorem abs_outerFeatureMatrixFiberDirectTaylorTruncatedRowSum_sub_targetBasisTest_le
    {n r : ℕ}
    (e : (Finset.univ \ initializationOuterFeatureCoordinates n r :
      Finset (InitializationCoordinate n r)) → ℝ)
    (target : RealTrigPolynomial) (M : ℕ) {W H : ℝ}
    (hW : 0 ≤ W) (hH : 0 ≤ H)
    (hfrequency : ∀ a : Fin n,
      |e ⟨.innerFrequency a, by
        simp [initializationOuterFeatureCoordinates, initializationOuterBiasCoordinates,
          initializationOuterWeightCoordinates]⟩| ≤ 1)
    (hhidden : ∀ a : Fin r, ∀ b : Fin n,
      |e ⟨.hiddenWeight a b, by
        simp [initializationOuterFeatureCoordinates, initializationOuterBiasCoordinates,
          initializationOuterWeightCoordinates]⟩| ≤ H)
    (rows : Fin n → ℝ × (Fin r → ℝ)) (i j : Fin 2)
    (hrows : rows ∉ outerFeatureMatrixFiberDirectTaylorTruncationBadEvent
      (outerFeatureMatrixFiberOuterWeightRowGoodSet r W)) :
    |target.outerFeatureMatrixFiberDirectTaylorGramEntryTruncatedRowSum e M
        (outerFeatureMatrixFiberOuterWeightRowGoodSet r W) rows i j -
        target.outerFeatureMatrixFiberTargetBasisTestGramEntryRowSum e rows i j| ≤
      ∑ _k : Fin n,
        target.outerFeatureMatrixFiberDirectTaylorGramEntrySummandConditionalErrorCap
          (n := n) (r := r) M W H i j := by
  rw [← outerFeatureMatrixFiberDirectTaylorGramEntryRowSum_eq_truncatedRowSum_of_not_mem
    e target M (outerFeatureMatrixFiberOuterWeightRowGoodSet r W) rows i j hrows]
  apply
    abs_outerFeatureMatrixFiberDirectTaylorGramEntryRowSum_sub_targetBasisTest_le_of_rows_good
      e target M hW hH hfrequency hhidden rows i j
  intro k
  by_contra hnot
  exact hrows ⟨k, hnot⟩

end RealTrigPolynomial

end

end MMNNTrain
