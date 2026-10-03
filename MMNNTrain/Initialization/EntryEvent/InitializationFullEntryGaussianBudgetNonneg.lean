import MMNNTrain.Initialization.EntryEvent.InitializationFullEntryFactorialProbabilityCalibration

/-!
Basic sign information for the finite-coordinate full-entry Gaussian budget.
-/

namespace MMNNTrain

open scoped ENNReal

noncomputable section

/-- The literal full-entry Gaussian failure budget is nonnegative. -/
theorem fullEntryGaussianFailureBudget_nonneg (n r : ℕ) (B A W H : ℝ) :
    0 ≤ fullEntryGaussianFailureBudget n r B A W H := by
  unfold fullEntryGaussianFailureBudget
  positivity

end

end MMNNTrain
