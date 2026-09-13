import MMNNTrain.InitializationFrozenWeightedCosineCovarianceFiniteNetLower
import MMNNTrain.InitializationStandardizedOutputAmplitudeTails

/-!
The joint finite-net covariance and standardized-amplitude bad event.

This module only combines two already explicit failure events.  It does not
construct a finite net or establish the lower overlap energy needed for the
covariance tail.
-/

namespace MMNNTrain

open MeasureTheory ProbabilityTheory

noncomputable section

universe u

/-- Failure of either the frozen covariance net inequalities or the uniform
standardized-amplitude cap. -/
def initializationFrozenHiddenTaylorStandardizedCosineCovarianceNetAmplitudeBadEvent
    {ι : Type u} [Fintype ι] (n r M : ℕ) (e : OuterWeightMatrixEnvironment n r)
    (A : Fin n → Fin r → ℝ) (f : ι → Lp ℝ 2 normalizedIntervalMeasure)
    (threshold B : ℝ) : Set (InitializationCoordinate n r → ℝ) :=
  initializationFrozenHiddenTaylorStandardizedCosineCovarianceFiniteBadEvent n r M e A f threshold ∪
    initializationAllStandardizedOutputAmplitudeAbsTailEvent n r B

/-- The combined bad-event probability is bounded by a supplied covariance
failure budget plus the literal finite standardized-amplitude tail. -/
theorem initialization_frozenCosineCovariance_netAmplitudeBadEvent_measureReal_le
    {ι : Type u} [Fintype ι] (n r M : ℕ) (hn : n ≠ 0) (e : OuterWeightMatrixEnvironment n r)
    (A : Fin n → Fin r → ℝ) (f : ι → Lp ℝ 2 normalizedIntervalMeasure)
    (threshold B p : ℝ) (hB : 0 ≤ B)
    (hcov : (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).real
      (initializationFrozenHiddenTaylorStandardizedCosineCovarianceFiniteBadEvent
        n r M e A f threshold) ≤ p) :
    (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).real
      (initializationFrozenHiddenTaylorStandardizedCosineCovarianceNetAmplitudeBadEvent
        n r M e A f threshold B) ≤
      p + ∑ _k : Fin n, 2 * Real.exp (-B ^ 2 / (2 * (1 / 3 : ℝ))) := by
  unfold initializationFrozenHiddenTaylorStandardizedCosineCovarianceNetAmplitudeBadEvent
  calc
    (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).real
        (initializationFrozenHiddenTaylorStandardizedCosineCovarianceFiniteBadEvent
          n r M e A f threshold ∪ initializationAllStandardizedOutputAmplitudeAbsTailEvent n r B) ≤
        (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).real
          (initializationFrozenHiddenTaylorStandardizedCosineCovarianceFiniteBadEvent
            n r M e A f threshold) +
        (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).real
          (initializationAllStandardizedOutputAmplitudeAbsTailEvent n r B) :=
      measureReal_union_le _ _
    _ ≤ p + ∑ _k : Fin n, 2 * Real.exp (-B ^ 2 / (2 * (1 / 3 : ℝ))) := by
      gcongr
      exact initialization_allStandardizedOutputAmplitude_absTail_measure_le n r hn hB

/-- Outside the joint finite-net covariance and amplitude-cap bad event, the
frozen covariance has the `B²`-scaled lower form on the supplied unit cover. -/
theorem frozenCosineCovariance_quadratic_lower_of_not_mem_netAmplitudeBadEvent
    {ι : Type u} [Fintype ι] (n r M : ℕ) (hn : n ≠ 0) (e : OuterWeightMatrixEnvironment n r)
    (A : Fin n → Fin r → ℝ) (f : ι → Lp ℝ 2 normalizedIntervalMeasure)
    (B kappa delta : ℝ) (hB : 0 ≤ B) (z : InitializationCoordinate n r → ℝ)
    (hunit : ∀ i, ‖f i‖ = 1)
    (hcover : ∀ g : Lp ℝ 2 normalizedIntervalMeasure, ‖g‖ = 1 → ∃ i, ‖g - f i‖ ≤ delta)
    (hz : z ∉ initializationFrozenHiddenTaylorStandardizedCosineCovarianceNetAmplitudeBadEvent
      n r M e A f ((n : ℝ) * kappa) B) :
    ∀ g : Lp ℝ 2 normalizedIntervalMeasure, ‖g‖ = 1 →
      kappa - 2 * B ^ 2 * delta ≤ inner ℝ
        (outerWeightMatrixEnvironmentFrozenHiddenTaylorStandardizedCosineCovariance n r M e A
          (fun k ↦ initializationStandardizedOutputAmplitudeVector n r z k) g) g := by
  apply frozenCosineCovariance_quadratic_lower_of_not_mem_finiteBadEvent_of_abs_le
    n r M hn e A f B kappa delta hB z ?_ hunit hcover ?_
  · apply abs_standardizedOutputAmplitude_le_of_not_mem_allTail n r z
    intro hcap
    apply hz
    exact Set.mem_union_right _ hcap
  · intro hcov
    apply hz
    exact Set.mem_union_left _ hcov

end

end MMNNTrain
