import MMNNTrain.Initialization.Fields.FrozenResidual.InitializationFrozenWeightedCosineCovarianceChernoffEnergy
import MMNNTrain.Initialization.Fields.FrozenResidual.InitializationFrozenWeightedCosineCovarianceFiniteUnionChernoffMassCap

/-!
An energy-only finite-union tail for frozen cosine covariance directions.

For a supplied finite family of directions in the unit ball, the cosine-row
bound removes the coordinate-cap hypothesis from the mass-and-cap ledger.
This does not construct the family or prove its overlap-energy lower bounds.
-/

namespace MMNNTrain

open MeasureTheory ProbabilityTheory

noncomputable section

universe u

/-- A finite unit-ball direction family with a uniform total overlap-energy
lower bound has the displayed sum of frozen covariance lower tails. -/
theorem initialization_frozenCosineCovariance_finiteBadEvent_chernoff_of_sum_lower
    {ι : Type u} [Fintype ι] (n r M m : ℕ) (hn : n ≠ 0) (e : OuterWeightMatrixEnvironment n r)
    (A : Fin n → Fin r → ℝ) (f : ι → Lp ℝ 2 normalizedIntervalMeasure)
    (threshold c lower mass : ℝ) (hc : 0 ≤ c) (hlower : 0 ≤ lower)
    (hnorm : ∀ i, ‖f i‖ ≤ 1)
    (hmass : ∀ i, mass ≤ ∑ k,
      (inner ℝ
        (outerWeightMatrixEnvironmentFrozenHiddenTaylorCosineFeatureL2 n r M e A k) (f i)) ^ 2)
    (hseparation : (m : ℝ) + (n : ℝ) * lower < mass) :
    (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).real
      (initializationFrozenHiddenTaylorStandardizedCosineCovarianceFiniteBadEvent
        n r M e A f threshold) ≤
      ∑ _i : ι, Real.exp (c * threshold / 2) *
        (Real.sqrt (1 + c * lower * (1 / 3 : ℝ)))⁻¹ ^ m := by
  have hnorm_sq (i : ι) : ‖f i‖ ^ 2 ≤ 1 := by
    calc
      ‖f i‖ ^ 2 ≤ 1 ^ 2 :=
        (sq_le_sq₀ (norm_nonneg _) zero_le_one).mpr (hnorm i)
      _ = 1 := by norm_num
  have hseparation_i (i : ι) : (m : ℝ) * ‖f i‖ ^ 2 + (n : ℝ) * lower < mass := by
    calc
      (m : ℝ) * ‖f i‖ ^ 2 + (n : ℝ) * lower ≤
          (m : ℝ) * 1 + (n : ℝ) * lower :=
        add_le_add (mul_le_mul_of_nonneg_left (hnorm_sq i) (by positivity)) le_rfl
      _ = (m : ℝ) + (n : ℝ) * lower := by ring
      _ < mass := hseparation
  have hchernoff (i : ι) :=
    initialization_frozenCosineCovariance_quadratic_chernoff_of_sum_lower n r M m hn e A (f i)
      threshold c lower mass hc hlower (hmass i) (hseparation_i i)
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
