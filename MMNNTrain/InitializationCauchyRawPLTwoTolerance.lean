import MMNNTrain.InitializationCauchyActualReferenceRawPLSmallTolerance
import MMNNTrain.InitializationCauchyRawPLPositiveReferenceTolerance

/-!
Simultaneous positive Cauchy and reference tolerances for raw PL budgets.
-/

namespace MMNNTrain

noncomputable section

namespace RealTrigPolynomial

/-- A positive determinant baseline admits strictly positive Cauchy and
reference tolerances that preserve both strict raw-PL scalar budgets. -/
theorem exists_pos_directTaylorActualReferenceRawPL_twoTolerance_budgets
    (target : RealTrigPolynomial) (n r : ℕ) (d : ℝ) (hd : 0 < d) :
    ∃ tolerance epsilon : ℝ, 0 < tolerance ∧ 0 < epsilon ∧
      target.directTaylorActualReferenceDeterminantLoss n r tolerance epsilon < d ∧
      (2 * tolerance + tolerance ^ 2) *
          ((1 + tolerance) ^ 2 * (1 + target.centeredTargetL2Energy) *
            max 1 target.centeredTargetL2Energy) <
        target.directTaylorActualReferenceDeterminantThreshold n r d tolerance epsilon := by
  obtain ⟨tolerance, htolerance, hloss, hbudget⟩ :=
    target.exists_pos_directTaylorActualReferenceRawPL_budgets n r d hd
  obtain ⟨epsilon, hepsilon, hloss', hbudget'⟩ :=
    target.exists_pos_referenceTolerance_of_directTaylorActualReferenceRawPL_budgets
      n r d tolerance hloss hbudget
  exact ⟨tolerance, epsilon, htolerance, hepsilon, hloss', hbudget'⟩

end RealTrigPolynomial

end

end MMNNTrain
