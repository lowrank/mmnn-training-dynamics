import MMNNTrain.Scaffold.LinearAlgebra.FiniteNetQuadraticLower
import MMNNTrain.Initialization.Fields.FrozenResidual.InitializationFrozenWeightedCosineCovarianceContraction
import MMNNTrain.Initialization.Fields.FrozenResidual.InitializationFrozenWeightedCosineCovarianceFiniteUnionChernoff
import MMNNTrain.Initialization.Fields.FrozenResidual.InitializationFrozenWeightedCosineCovarianceOperator

/-!
The frozen covariance lower form on the complement of a finite bad event.

The probability ledger supplies the net inequalities on this complement.
Together with an external unit-net cover and contraction bound, positivity and
self-adjointness upgrade them to a uniform unit-sphere lower form.
-/

namespace MMNNTrain

open MeasureTheory ProbabilityTheory

noncomputable section

universe u

/-- Outside the finite frozen-covariance bad event, a covered unit net and a
norm cap `L` yield a lower form on every unit direction with loss
`2 * L * delta`. -/
theorem frozenCosineCovariance_quadratic_lower_of_not_mem_finiteBadEvent_of_norm_le
    {ι : Type u} [Fintype ι] (n r M : ℕ) (hn : n ≠ 0) (e : OuterWeightMatrixEnvironment n r)
    (A : Fin n → Fin r → ℝ) (f : ι → Lp ℝ 2 normalizedIntervalMeasure)
    (L kappa delta : ℝ) (z : InitializationCoordinate n r → ℝ)
    (hnorm :
      ‖outerWeightMatrixEnvironmentFrozenHiddenTaylorStandardizedCosineCovariance n r M e A
        (fun k ↦ initializationStandardizedOutputAmplitudeVector n r z k)‖ ≤ L)
    (hunit : ∀ i, ‖f i‖ = 1)
    (hcover : ∀ g : Lp ℝ 2 normalizedIntervalMeasure, ‖g‖ = 1 → ∃ i, ‖g - f i‖ ≤ delta)
    (hgood : z ∉ initializationFrozenHiddenTaylorStandardizedCosineCovarianceFiniteBadEvent
      n r M e A f ((n : ℝ) * kappa)) :
    ∀ g : Lp ℝ 2 normalizedIntervalMeasure, ‖g‖ = 1 →
      kappa - 2 * L * delta ≤ inner ℝ
        (outerWeightMatrixEnvironmentFrozenHiddenTaylorStandardizedCosineCovariance n r M e A
          (fun k ↦ initializationStandardizedOutputAmplitudeVector n r z k) g) g := by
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
  have hnetlower (i : ι) : kappa ≤ inner ℝ (C (f i)) (f i) := by
    by_contra hle
    have hlt : inner ℝ (C (f i)) (f i) < kappa := lt_of_not_ge hle
    apply hgood
    change z ∈ ⋃ i, {z | (n : ℝ) * inner ℝ
      (outerWeightMatrixEnvironmentFrozenHiddenTaylorStandardizedCosineCovariance n r M e A
        (fun k ↦ initializationStandardizedOutputAmplitudeVector n r z k) (f i))
        (f i) ≤ (n : ℝ) * kappa}
    apply Set.mem_iUnion.2
    refine ⟨i, ?_⟩
    exact mul_le_mul_of_nonneg_left (by simpa only [C, xi] using hlt.le) hn_pos.le
  simpa only [C, xi] using
    (quadratic_lower_of_unit_finite_net_of_norm_le C hself hpositive L hnormC kappa delta f hunit
      hnetlower hcover)

/-- Outside the finite frozen-covariance bad event, a uniform cap on the
standardized amplitudes gives the corresponding `B²`-scaled net loss. -/
theorem frozenCosineCovariance_quadratic_lower_of_not_mem_finiteBadEvent_of_abs_le
    {ι : Type u} [Fintype ι] (n r M : ℕ) (hn : n ≠ 0) (e : OuterWeightMatrixEnvironment n r)
    (A : Fin n → Fin r → ℝ) (f : ι → Lp ℝ 2 normalizedIntervalMeasure)
    (B kappa delta : ℝ) (hB : 0 ≤ B) (z : InitializationCoordinate n r → ℝ)
    (hxi : ∀ k, |initializationStandardizedOutputAmplitudeVector n r z k| ≤ B)
    (hunit : ∀ i, ‖f i‖ = 1)
    (hcover : ∀ g : Lp ℝ 2 normalizedIntervalMeasure, ‖g‖ = 1 → ∃ i, ‖g - f i‖ ≤ delta)
    (hgood : z ∉ initializationFrozenHiddenTaylorStandardizedCosineCovarianceFiniteBadEvent
      n r M e A f ((n : ℝ) * kappa)) :
    ∀ g : Lp ℝ 2 normalizedIntervalMeasure, ‖g‖ = 1 →
      kappa - 2 * B ^ 2 * delta ≤ inner ℝ
        (outerWeightMatrixEnvironmentFrozenHiddenTaylorStandardizedCosineCovariance n r M e A
          (fun k ↦ initializationStandardizedOutputAmplitudeVector n r z k) g) g := by
  apply frozenCosineCovariance_quadratic_lower_of_not_mem_finiteBadEvent_of_norm_le n r M hn e A
    f (B ^ 2) kappa delta z ?_ hunit hcover hgood
  exact frozenStandardizedCosineCovariance_norm_le_sq_of_abs_le hn r M e A
    (fun k ↦ initializationStandardizedOutputAmplitudeVector n r z k) B hB hxi

/-- Outside the finite frozen-covariance bad event, a covered unit net and a
contraction bound yield a lower form on every unit direction. -/
theorem frozenCosineCovariance_quadratic_lower_of_not_mem_finiteBadEvent
    {ι : Type u} [Fintype ι] (n r M : ℕ) (hn : n ≠ 0) (e : OuterWeightMatrixEnvironment n r)
    (A : Fin n → Fin r → ℝ) (f : ι → Lp ℝ 2 normalizedIntervalMeasure)
    (kappa delta : ℝ) (z : InitializationCoordinate n r → ℝ)
    (hcontract :
      ‖outerWeightMatrixEnvironmentFrozenHiddenTaylorStandardizedCosineCovariance n r M e A
        (fun k ↦ initializationStandardizedOutputAmplitudeVector n r z k)‖ ≤ 1)
    (hunit : ∀ i, ‖f i‖ = 1)
    (hcover : ∀ g : Lp ℝ 2 normalizedIntervalMeasure, ‖g‖ = 1 → ∃ i, ‖g - f i‖ ≤ delta)
    (hgood : z ∉ initializationFrozenHiddenTaylorStandardizedCosineCovarianceFiniteBadEvent
      n r M e A f ((n : ℝ) * kappa)) :
    ∀ g : Lp ℝ 2 normalizedIntervalMeasure, ‖g‖ = 1 →
      kappa - 2 * delta ≤ inner ℝ
        (outerWeightMatrixEnvironmentFrozenHiddenTaylorStandardizedCosineCovariance n r M e A
          (fun k ↦ initializationStandardizedOutputAmplitudeVector n r z k) g) g := by
  simpa using frozenCosineCovariance_quadratic_lower_of_not_mem_finiteBadEvent_of_norm_le n r M hn
    e A f 1 kappa delta z hcontract hunit hcover hgood

end

end MMNNTrain
