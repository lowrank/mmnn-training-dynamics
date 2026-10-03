import MMNNTrain.Initialization.Fields.FrozenResidual.InitializationFrozenWeightedCosineCovarianceChernoffMassCap
import MMNNTrain.Initialization.Fields.FrozenResidual.InitializationFrozenWeightedCosineCovarianceFiniteUnionChernoff

/-!
A finite-union energy-and-cap tail for frozen cosine covariance directions.

The family is external and shares its deterministic mass-and-cap parameters.
This is probability bookkeeping for a future net, not a net construction or
an operator concentration theorem.
-/

namespace MMNNTrain

open MeasureTheory ProbabilityTheory

noncomputable section

universe u

/-- A finite family whose directions have the displayed overlap energy and cap
has the corresponding sum of mass-and-cap covariance lower tails. -/
theorem
    initialization_frozenCosineCovariance_finiteBadEvent_chernoff_of_sum_lower_of_upper
    {ι : Type u} [Fintype ι] (n r M m : ℕ) (hn : n ≠ 0) (e : OuterWeightMatrixEnvironment n r)
    (A : Fin n → Fin r → ℝ) (f : ι → Lp ℝ 2 normalizedIntervalMeasure)
    (threshold c lower upper mass : ℝ) (hc : 0 ≤ c) (hlower : 0 ≤ lower)
    (hupper : 0 ≤ upper)
    (hweight_upper : ∀ i k,
      (inner ℝ
        (outerWeightMatrixEnvironmentFrozenHiddenTaylorCosineFeatureL2 n r M e A k) (f i)) ^ 2 ≤
        upper)
    (hmass : ∀ i, mass ≤ ∑ k,
      (inner ℝ
        (outerWeightMatrixEnvironmentFrozenHiddenTaylorCosineFeatureL2 n r M e A k) (f i)) ^ 2)
    (hseparation : (m : ℝ) * upper + (n : ℝ) * lower < mass) :
    (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).real
      (initializationFrozenHiddenTaylorStandardizedCosineCovarianceFiniteBadEvent
        n r M e A f threshold) ≤
      ∑ _i : ι, Real.exp (c * threshold / 2) *
        (Real.sqrt (1 + c * lower * (1 / 3 : ℝ)))⁻¹ ^ m := by
  have hchernoff (i : ι) :=
    initialization_frozenCosineCovariance_quadratic_chernoff_of_sum_lower_of_upper n r M m hn e A
      (f i) threshold c lower upper mass hc hlower hupper (hweight_upper i) (hmass i)
      hseparation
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
      measureReal_iUnion_fintype_le (fun i : ι ↦
        {z | (n : ℝ) * inner ℝ
          (outerWeightMatrixEnvironmentFrozenHiddenTaylorStandardizedCosineCovariance n r M e A
            (fun k ↦ initializationStandardizedOutputAmplitudeVector n r z k) (f i))
            (f i) ≤ threshold})
    _ ≤ ∑ _i : ι, Real.exp (c * threshold / 2) *
        (Real.sqrt (1 + c * lower * (1 / 3 : ℝ)))⁻¹ ^ m := by
      apply Finset.sum_le_sum
      intro i _
      exact hchernoff i

end

end MMNNTrain
