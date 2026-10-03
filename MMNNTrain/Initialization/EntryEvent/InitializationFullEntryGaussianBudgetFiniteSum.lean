import MMNNTrain.Initialization.EntryEvent.InitializationFullEntryFactorialProbabilityCalibration

/-!
Finite-sum calibration for the charged full-entry Gaussian budget.  It only
counts the finitely many coordinate families; no dimension asymptotics or
probabilistic independence is used.
-/

namespace MMNNTrain

noncomputable section

/-- If every charged coordinate-tail summand is at most `q`, then the
full-entry Gaussian failure budget is at most the literal number of charged
coordinates times `q`. -/
theorem fullEntryGaussianFailureBudget_le_common_coordinate_tail
    (n r : ℕ) (B A W H q : ℝ)
    (hB : 2 * Real.exp (-B ^ 2 / (2 * (trainableVariance n : ℝ))) ≤ q)
    (hA : 2 * Real.exp (-A ^ 2 / (2 * (trainableVariance n : ℝ))) ≤ q)
    (hW : 2 * Real.exp (-W ^ 2 / (2 * (outerWeightVariance r : ℝ))) ≤ q)
    (hH : 2 * Real.exp (-H ^ 2 / (2 * (trainableVariance n : ℝ))) ≤ q) :
    fullEntryGaussianFailureBudget n r B A W H ≤
      ((2 + n + n * r + r + r * n : ℕ) : ℝ) * q := by
  unfold fullEntryGaussianFailureBudget
  calc
    ((2 * Real.exp (-B ^ 2 / (2 * (trainableVariance n : ℝ))) +
        ∑ _k : Fin n, 2 * Real.exp (-A ^ 2 / (2 * (trainableVariance n : ℝ)))) +
      ∑ _k : Fin n, ∑ _i : Fin r,
        2 * Real.exp (-W ^ 2 / (2 * (outerWeightVariance r : ℝ)))) +
    (2 * Real.exp (-H ^ 2 / (2 * (trainableVariance n : ℝ))) +
      (∑ _i : Fin r, 2 * Real.exp (-H ^ 2 / (2 * (trainableVariance n : ℝ)))) +
        ∑ _i : Fin r, ∑ _j : Fin n,
          2 * Real.exp (-H ^ 2 / (2 * (trainableVariance n : ℝ)))) ≤
        ((q + ∑ _k : Fin n, q) + ∑ _k : Fin n, ∑ _i : Fin r, q) +
          (q + (∑ _i : Fin r, q) + ∑ _i : Fin r, ∑ _j : Fin n, q) := by
      gcongr
    _ = ((2 + n + n * r + r + r * n : ℕ) : ℝ) * q := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul]
      push_cast
      ring

end

end MMNNTrain
