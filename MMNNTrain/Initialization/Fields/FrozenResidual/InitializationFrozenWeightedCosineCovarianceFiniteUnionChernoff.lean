import MMNNTrain.Initialization.Fields.FrozenResidual.InitializationFrozenWeightedCosineCovarianceChernoff

/-!
A finite union of fixed-direction frozen covariance lower tails.

The direction family is supplied externally.  This is only the probability
bookkeeping for a future deterministic net; it creates no such net itself.
-/

namespace MMNNTrain

open MeasureTheory ProbabilityTheory

noncomputable section

universe u

/-- A finite family of fixed directions has a bad covariance event when one direction falls
below the displayed threshold. -/
def initializationFrozenHiddenTaylorStandardizedCosineCovarianceFiniteBadEvent
    {ι : Type u} [Fintype ι] (n r M : ℕ) (e : OuterWeightMatrixEnvironment n r)
    (A : Fin n → Fin r → ℝ) (f : ι → Lp ℝ 2 normalizedIntervalMeasure) (threshold : ℝ) :
    Set (InitializationCoordinate n r → ℝ) :=
  ⋃ i, {z | (n : ℝ) * inner ℝ
    (outerWeightMatrixEnvironmentFrozenHiddenTaylorStandardizedCosineCovariance n r M e A
      (fun k ↦ initializationStandardizedOutputAmplitudeVector n r z k) (f i)) (f i) ≤ threshold}

/-- A finite external family of frozen covariance directions costs the literal sum of their
fixed-direction Chernoff bounds.  No covering property of the family is assumed. -/
theorem initialization_frozenHiddenTaylor_standardizedCosineCovariance_finiteBadEvent_measureReal_le
    {ι : Type u} [Fintype ι] (n r M : ℕ) (hn : n ≠ 0) (e : OuterWeightMatrixEnvironment n r)
    (A : Fin n → Fin r → ℝ) (f : ι → Lp ℝ 2 normalizedIntervalMeasure) (threshold c : ℝ)
    (hc : 0 ≤ c) :
    (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).real
      (initializationFrozenHiddenTaylorStandardizedCosineCovarianceFiniteBadEvent
        n r M e A f threshold) ≤
      ∑ i, Real.exp (c * threshold / 2) * ∏ k,
        (Real.sqrt (1 + c *
          (inner ℝ
            (outerWeightMatrixEnvironmentFrozenHiddenTaylorCosineFeatureL2 n r M e A k) (f i)) ^ 2 *
          (1 / 3 : ℝ)))⁻¹ := by
  have hchernoff (i : ι) :=
    initialization_frozenHiddenTaylor_standardizedCosineCovariance_quadratic_measureReal_le_chernoff
      n r M hn e A (f i) threshold c hc
  calc
    (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).real
        (initializationFrozenHiddenTaylorStandardizedCosineCovarianceFiniteBadEvent
          n r M e A f threshold) =
      (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).real
        (⋃ i, {z | (n : ℝ) * inner ℝ
          (outerWeightMatrixEnvironmentFrozenHiddenTaylorStandardizedCosineCovariance n r M e A
            (fun k ↦ initializationStandardizedOutputAmplitudeVector n r z k) (f i))
            (f i) ≤ threshold}) := rfl
    _ ≤ ∑ i, (initializationProbabilitySpace n r :
        Measure (InitializationCoordinate n r → ℝ)).real
        {z | (n : ℝ) * inner ℝ
          (outerWeightMatrixEnvironmentFrozenHiddenTaylorStandardizedCosineCovariance n r M e A
            (fun k ↦ initializationStandardizedOutputAmplitudeVector n r z k) (f i))
            (f i) ≤ threshold} :=
      measureReal_iUnion_fintype_le (fun i : ι =>
        {z | (n : ℝ) * inner ℝ
          (outerWeightMatrixEnvironmentFrozenHiddenTaylorStandardizedCosineCovariance n r M e A
            (fun k ↦ initializationStandardizedOutputAmplitudeVector n r z k) (f i))
            (f i) ≤ threshold})
    _ ≤ ∑ i, Real.exp (c * threshold / 2) * ∏ k,
        (Real.sqrt (1 + c *
          (inner ℝ
            (outerWeightMatrixEnvironmentFrozenHiddenTaylorCosineFeatureL2 n r M e A k) (f i)) ^ 2 *
          (1 / 3 : ℝ)))⁻¹ := by
      apply Finset.sum_le_sum
      intro i _
      exact hchernoff i

end

end MMNNTrain
