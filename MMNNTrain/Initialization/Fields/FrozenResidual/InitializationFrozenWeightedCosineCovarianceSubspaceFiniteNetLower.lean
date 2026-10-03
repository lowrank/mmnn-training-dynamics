import MMNNTrain.Scaffold.LinearAlgebra.FiniteNetQuadraticLower
import MMNNTrain.Initialization.Fields.FrozenResidual.InitializationFrozenWeightedCosineCovarianceContraction
import MMNNTrain.Initialization.Fields.FrozenResidual.InitializationFrozenWeightedCosineCovarianceFiniteUnionChernoff
import MMNNTrain.Initialization.Fields.FrozenResidual.InitializationFrozenWeightedCosineCovarianceNetAmplitudeBadEvent
import MMNNTrain.Initialization.Fields.FrozenResidual.InitializationFrozenWeightedCosineCovarianceOperator

/-!
Frozen covariance lower forms on a subspace finite net.

The covariance acts on ambient `L²`; only the tested vectors are restricted to
a subspace.  This avoids an unsupported invariance claim for the subspace.
-/

namespace MMNNTrain

open MeasureTheory ProbabilityTheory

noncomputable section

universe u

/-- Outside a finite covariance bad event, an ambient covariance norm cap and
a unit net in a subspace give the lower form on that subspace's unit sphere. -/
theorem frozenCosineCovariance_quadratic_lower_on_subtype_of_not_mem_finiteBadEvent_of_norm_le
    (U : Submodule ℝ (Lp ℝ 2 normalizedIntervalMeasure)) {ι : Type u} [Fintype ι]
    (n r M : ℕ) (hn : n ≠ 0) (e : OuterWeightMatrixEnvironment n r)
    (A : Fin n → Fin r → ℝ) (net : ι → U) (L kappa delta : ℝ)
    (z : InitializationCoordinate n r → ℝ)
    (hnorm :
      ‖outerWeightMatrixEnvironmentFrozenHiddenTaylorStandardizedCosineCovariance n r M e A
        (fun k ↦ initializationStandardizedOutputAmplitudeVector n r z k)‖ ≤ L)
    (hunit : ∀ i, ‖net i‖ = 1)
    (hcover : ∀ g : U, ‖g‖ = 1 → ∃ i, ‖g - net i‖ ≤ delta)
    (hgood : z ∉ initializationFrozenHiddenTaylorStandardizedCosineCovarianceFiniteBadEvent
      n r M e A (fun i ↦ (net i : Lp ℝ 2 normalizedIntervalMeasure)) ((n : ℝ) * kappa)) :
    ∀ g : U, ‖g‖ = 1 → kappa - 2 * L * delta ≤
      inner ℝ
        (outerWeightMatrixEnvironmentFrozenHiddenTaylorStandardizedCosineCovariance n r M e A
          (fun k ↦ initializationStandardizedOutputAmplitudeVector n r z k)
          (g : Lp ℝ 2 normalizedIntervalMeasure))
        (g : Lp ℝ 2 normalizedIntervalMeasure) := by
  let xi : Fin n → ℝ := fun k ↦ initializationStandardizedOutputAmplitudeVector n r z k
  let C : Lp ℝ 2 normalizedIntervalMeasure →L[ℝ] Lp ℝ 2 normalizedIntervalMeasure :=
    outerWeightMatrixEnvironmentFrozenHiddenTaylorStandardizedCosineCovariance n r M e A xi
  have hself : IsSelfAdjoint C := by
    dsimp [C]
    exact frozenStandardizedCosineCovariance_isSelfAdjoint n r M e A xi
  have hpositive : ∀ g, 0 ≤ inner ℝ (C g) g := by
    intro g
    dsimp [C]
    exact frozenStandardizedCosineCovariance_quadratic_nonneg n r M e A xi g
  have hnormC : ‖C‖ ≤ L := by
    simpa only [C, xi] using hnorm
  have hn_pos : 0 < (n : ℝ) := by
    exact_mod_cast Nat.pos_of_ne_zero hn
  have hnetlower (i : ι) : kappa ≤ inner ℝ (C (net i : Lp ℝ 2 normalizedIntervalMeasure))
      (net i : Lp ℝ 2 normalizedIntervalMeasure) := by
    by_contra hle
    have hlt : inner ℝ (C (net i : Lp ℝ 2 normalizedIntervalMeasure))
        (net i : Lp ℝ 2 normalizedIntervalMeasure) < kappa := lt_of_not_ge hle
    apply hgood
    change z ∈ ⋃ i, {z | (n : ℝ) * inner ℝ
      (outerWeightMatrixEnvironmentFrozenHiddenTaylorStandardizedCosineCovariance n r M e A
        (fun k ↦ initializationStandardizedOutputAmplitudeVector n r z k)
        (net i : Lp ℝ 2 normalizedIntervalMeasure))
        (net i : Lp ℝ 2 normalizedIntervalMeasure) ≤ (n : ℝ) * kappa}
    apply Set.mem_iUnion.2
    refine ⟨i, ?_⟩
    exact mul_le_mul_of_nonneg_left (by simpa only [C, xi] using hlt.le) hn_pos.le
  simpa only [C, xi] using
    (quadratic_lower_of_subtype_unit_finite_net_of_norm_le U C hself hpositive L hnormC kappa
      delta net hunit hnetlower hcover)

/-- Outside a finite covariance bad event, a uniform standardized-amplitude
cap gives the `B²`-scaled lower form on the unit sphere of the subspace net. -/
theorem frozenCosineCovariance_quadratic_lower_on_subtype_of_not_mem_finiteBadEvent_of_abs_le
    (U : Submodule ℝ (Lp ℝ 2 normalizedIntervalMeasure)) {ι : Type u} [Fintype ι]
    (n r M : ℕ) (hn : n ≠ 0) (e : OuterWeightMatrixEnvironment n r)
    (A : Fin n → Fin r → ℝ) (net : ι → U) (B kappa delta : ℝ) (hB : 0 ≤ B)
    (z : InitializationCoordinate n r → ℝ)
    (hxi : ∀ k, |initializationStandardizedOutputAmplitudeVector n r z k| ≤ B)
    (hunit : ∀ i, ‖net i‖ = 1)
    (hcover : ∀ g : U, ‖g‖ = 1 → ∃ i, ‖g - net i‖ ≤ delta)
    (hgood : z ∉ initializationFrozenHiddenTaylorStandardizedCosineCovarianceFiniteBadEvent
      n r M e A (fun i ↦ (net i : Lp ℝ 2 normalizedIntervalMeasure)) ((n : ℝ) * kappa)) :
    ∀ g : U, ‖g‖ = 1 → kappa - 2 * B ^ 2 * delta ≤
      inner ℝ
        (outerWeightMatrixEnvironmentFrozenHiddenTaylorStandardizedCosineCovariance n r M e A
          (fun k ↦ initializationStandardizedOutputAmplitudeVector n r z k)
          (g : Lp ℝ 2 normalizedIntervalMeasure))
        (g : Lp ℝ 2 normalizedIntervalMeasure) := by
  apply frozenCosineCovariance_quadratic_lower_on_subtype_of_not_mem_finiteBadEvent_of_norm_le
    U n r M hn e A net (B ^ 2) kappa delta z ?_ hunit hcover hgood
  exact frozenStandardizedCosineCovariance_norm_le_sq_of_abs_le hn r M e A
    (fun k ↦ initializationStandardizedOutputAmplitudeVector n r z k) B hB hxi

/-- Outside the joint covariance-net and amplitude-cap bad event, the frozen
covariance has the `B²`-scaled lower form on the subspace unit sphere. -/
theorem frozenCosineCovariance_quadratic_lower_on_subtype_of_not_mem_netAmplitudeBadEvent
    (U : Submodule ℝ (Lp ℝ 2 normalizedIntervalMeasure)) {ι : Type u} [Fintype ι]
    (n r M : ℕ) (hn : n ≠ 0) (e : OuterWeightMatrixEnvironment n r)
    (A : Fin n → Fin r → ℝ) (net : ι → U) (B kappa delta : ℝ) (hB : 0 ≤ B)
    (z : InitializationCoordinate n r → ℝ)
    (hunit : ∀ i, ‖net i‖ = 1)
    (hcover : ∀ g : U, ‖g‖ = 1 → ∃ i, ‖g - net i‖ ≤ delta)
    (hz : z ∉ initializationFrozenHiddenTaylorStandardizedCosineCovarianceNetAmplitudeBadEvent
      n r M e A (fun i ↦ (net i : Lp ℝ 2 normalizedIntervalMeasure)) ((n : ℝ) * kappa) B) :
    ∀ g : U, ‖g‖ = 1 → kappa - 2 * B ^ 2 * delta ≤
      inner ℝ
        (outerWeightMatrixEnvironmentFrozenHiddenTaylorStandardizedCosineCovariance n r M e A
          (fun k ↦ initializationStandardizedOutputAmplitudeVector n r z k)
          (g : Lp ℝ 2 normalizedIntervalMeasure))
        (g : Lp ℝ 2 normalizedIntervalMeasure) := by
  change z ∉ (initializationFrozenHiddenTaylorStandardizedCosineCovarianceFiniteBadEvent
    n r M e A (fun i ↦ (net i : Lp ℝ 2 normalizedIntervalMeasure)) ((n : ℝ) * kappa) ∪
      initializationAllStandardizedOutputAmplitudeAbsTailEvent n r B) at hz
  apply frozenCosineCovariance_quadratic_lower_on_subtype_of_not_mem_finiteBadEvent_of_abs_le
    U n r M hn e A net B kappa delta hB z ?_ hunit hcover ?_
  · apply abs_standardizedOutputAmplitude_le_of_not_mem_allTail n r z
    intro hcap
    apply hz
    exact Set.mem_union_right _ hcap
  · intro hcov
    apply hz
    exact Set.mem_union_left _ hcov

/-- A unit net in a subspace has the joint covariance-and-amplitude Chernoff
budget whenever its coerced directions have the required overlap energy. -/
theorem initialization_frozenCosineCovariance_subtypeNetAmplitudeBadEvent_chernoff_of_sum_lower
    (U : Submodule ℝ (Lp ℝ 2 normalizedIntervalMeasure)) {ι : Type u} [Fintype ι]
    (n r M m : ℕ) (hn : n ≠ 0) (e : OuterWeightMatrixEnvironment n r)
    (A : Fin n → Fin r → ℝ) (net : ι → U)
    (threshold B c lower mass : ℝ) (hB : 0 ≤ B) (hc : 0 ≤ c) (hlower : 0 ≤ lower)
    (hunit : ∀ i, ‖net i‖ = 1)
    (hmass : ∀ i, mass ≤ ∑ k,
      (inner ℝ
        (outerWeightMatrixEnvironmentFrozenHiddenTaylorCosineFeatureL2 n r M e A k)
        (net i : Lp ℝ 2 normalizedIntervalMeasure)) ^ 2)
    (hseparation : (m : ℝ) + (n : ℝ) * lower < mass) :
    (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).real
      (initializationFrozenHiddenTaylorStandardizedCosineCovarianceNetAmplitudeBadEvent
        n r M e A (fun i ↦ (net i : Lp ℝ 2 normalizedIntervalMeasure)) threshold B) ≤
      (∑ _i : ι, Real.exp (c * threshold / 2) *
        (Real.sqrt (1 + c * lower * (1 / 3 : ℝ)))⁻¹ ^ m) +
      ∑ _k : Fin n, 2 * Real.exp (-B ^ 2 / (2 * (1 / 3 : ℝ))) := by
  apply initialization_frozenCosineCovariance_netAmplitudeBadEvent_chernoff_of_sum_lower
    n r M m hn e A (fun i ↦ (net i : Lp ℝ 2 normalizedIntervalMeasure))
    threshold B c lower mass hB hc hlower ?_ hmass hseparation
  intro i
  simpa using (le_of_eq (hunit i))

end

end MMNNTrain
