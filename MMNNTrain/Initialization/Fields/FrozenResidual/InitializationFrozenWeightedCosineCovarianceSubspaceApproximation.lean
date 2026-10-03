import MMNNTrain.Initialization.Fields.FrozenResidual.InitializationFrozenWeightedCosineCovarianceSubspaceFiniteNetLower
import MMNNTrain.Scaffold.LinearAlgebra.SubspaceQuadraticLowerApproximation

/-!
Extension of the frozen covariance lower form from a finite-dimensional
subspace to an explicitly approximable ambient class.
-/

namespace MMNNTrain

open MeasureTheory ProbabilityTheory

noncomputable section

universe u

/-- On the complement of the joint finite bad event, a subspace-net lower
form extends to an explicitly approximable ambient unit class. -/
theorem frozenCosineCovariance_quadratic_lower_on_set_of_not_mem_netAmplitudeBadEvent
    (U : Submodule ℝ (Lp ℝ 2 normalizedIntervalMeasure))
    (S : Set (Lp ℝ 2 normalizedIntervalMeasure)) {ι : Type u} [Fintype ι]
    (n r M : ℕ) (hn : n ≠ 0) (e : OuterWeightMatrixEnvironment n r)
    (A : Fin n → Fin r → ℝ) (net : ι → U) (B kappa delta epsilon : ℝ) (hB : 0 ≤ B)
    (z : InitializationCoordinate n r → ℝ)
    (hunit : ∀ i, ‖net i‖ = 1)
    (hcover : ∀ g : U, ‖g‖ = 1 → ∃ i, ‖g - net i‖ ≤ delta)
    (happrox : ∀ f : Lp ℝ 2 normalizedIntervalMeasure, f ∈ S → ‖f‖ = 1 →
      ∃ g : U, ‖g‖ = 1 ∧ ‖f - (g : Lp ℝ 2 normalizedIntervalMeasure)‖ ≤ epsilon)
    (hz : z ∉ initializationFrozenHiddenTaylorStandardizedCosineCovarianceNetAmplitudeBadEvent
      n r M e A (fun i ↦ (net i : Lp ℝ 2 normalizedIntervalMeasure)) ((n : ℝ) * kappa) B) :
    ∀ f : Lp ℝ 2 normalizedIntervalMeasure, f ∈ S → ‖f‖ = 1 →
      (kappa - 2 * B ^ 2 * delta) - 2 * B ^ 2 * epsilon ≤
        inner ℝ
          (outerWeightMatrixEnvironmentFrozenHiddenTaylorStandardizedCosineCovariance n r M e A
            (fun k ↦ initializationStandardizedOutputAmplitudeVector n r z k) f) f := by
  change z ∉ (initializationFrozenHiddenTaylorStandardizedCosineCovarianceFiniteBadEvent
    n r M e A (fun i ↦ (net i : Lp ℝ 2 normalizedIntervalMeasure)) ((n : ℝ) * kappa) ∪
      initializationAllStandardizedOutputAmplitudeAbsTailEvent n r B) at hz
  have hxi : ∀ k, |initializationStandardizedOutputAmplitudeVector n r z k| ≤ B :=
    abs_standardizedOutputAmplitude_le_of_not_mem_allTail n r z fun hcap ↦
      hz (Set.mem_union_right _ hcap)
  have hnorm :
      ‖outerWeightMatrixEnvironmentFrozenHiddenTaylorStandardizedCosineCovariance n r M e A
        (fun k ↦ initializationStandardizedOutputAmplitudeVector n r z k)‖ ≤ B ^ 2 :=
    frozenStandardizedCosineCovariance_norm_le_sq_of_abs_le hn r M e A
      (fun k ↦ initializationStandardizedOutputAmplitudeVector n r z k) B hB hxi
  have hsub : ∀ g : U, ‖g‖ = 1 →
      kappa - 2 * B ^ 2 * delta ≤
        inner ℝ
          (outerWeightMatrixEnvironmentFrozenHiddenTaylorStandardizedCosineCovariance n r M e A
            (fun k ↦ initializationStandardizedOutputAmplitudeVector n r z k)
            (g : Lp ℝ 2 normalizedIntervalMeasure))
          (g : Lp ℝ 2 normalizedIntervalMeasure) := by
    intro g hg
    exact frozenCosineCovariance_quadratic_lower_on_subtype_of_not_mem_netAmplitudeBadEvent
      U n r M hn e A net B kappa delta hB z hunit hcover hz g hg
  exact quadratic_lower_on_set_of_unit_subspace_approximation_of_norm_le U S
    (outerWeightMatrixEnvironmentFrozenHiddenTaylorStandardizedCosineCovariance n r M e A
      (fun k ↦ initializationStandardizedOutputAmplitudeVector n r z k))
    (frozenStandardizedCosineCovariance_isSelfAdjoint n r M e A _)
    (fun f ↦ frozenStandardizedCosineCovariance_quadratic_nonneg n r M e A _ f)
    (B ^ 2) (kappa - 2 * B ^ 2 * delta) epsilon hnorm hsub happrox

/-- The same joint-event lower form accepts an ordinary subspace residual,
with the normalization loss made explicit. -/
theorem frozenCosineCovariance_quadratic_lower_on_set_of_not_mem_netAmplitudeBadEvent_of_norm_sub_le
    (U : Submodule ℝ (Lp ℝ 2 normalizedIntervalMeasure))
    (S : Set (Lp ℝ 2 normalizedIntervalMeasure)) {ι : Type u} [Fintype ι]
    (n r M : ℕ) (hn : n ≠ 0) (e : OuterWeightMatrixEnvironment n r)
    (A : Fin n → Fin r → ℝ) (net : ι → U) (B kappa delta epsilon : ℝ) (hepsilon : epsilon < 1)
    (hB : 0 ≤ B) (z : InitializationCoordinate n r → ℝ)
    (hunit : ∀ i, ‖net i‖ = 1)
    (hcover : ∀ g : U, ‖g‖ = 1 → ∃ i, ‖g - net i‖ ≤ delta)
    (happrox : ∀ f : Lp ℝ 2 normalizedIntervalMeasure, f ∈ S → ‖f‖ = 1 →
      ∃ g : U, ‖f - (g : Lp ℝ 2 normalizedIntervalMeasure)‖ ≤ epsilon)
    (hz : z ∉ initializationFrozenHiddenTaylorStandardizedCosineCovarianceNetAmplitudeBadEvent
      n r M e A (fun i ↦ (net i : Lp ℝ 2 normalizedIntervalMeasure)) ((n : ℝ) * kappa) B) :
    ∀ f : Lp ℝ 2 normalizedIntervalMeasure, f ∈ S → ‖f‖ = 1 →
      (kappa - 2 * B ^ 2 * delta) - 4 * B ^ 2 * epsilon ≤
        inner ℝ
          (outerWeightMatrixEnvironmentFrozenHiddenTaylorStandardizedCosineCovariance n r M e A
            (fun k ↦ initializationStandardizedOutputAmplitudeVector n r z k) f) f := by
  have hunitApprox : ∀ f : Lp ℝ 2 normalizedIntervalMeasure, f ∈ S → ‖f‖ = 1 →
      ∃ g : U, ‖g‖ = 1 ∧ ‖f - (g : Lp ℝ 2 normalizedIntervalMeasure)‖ ≤ 2 * epsilon := by
    intro f hfS hf
    obtain ⟨g, hfg⟩ := happrox f hfS hf
    exact exists_unit_subspace_approximation_of_norm_sub_le U f epsilon hepsilon hf g hfg
  have hresult := frozenCosineCovariance_quadratic_lower_on_set_of_not_mem_netAmplitudeBadEvent
    U S n r M hn e A net B kappa delta (2 * epsilon) hB z hunit hcover hunitApprox hz
  convert hresult using 1
  ring_nf

/-- The joint-event lower form consumes an actual orthogonal-projection
residual without an existential approximation wrapper. -/
theorem frozenCosineCovariance_quadratic_lower_of_starProjection_residual
    (U : Submodule ℝ (Lp ℝ 2 normalizedIntervalMeasure)) [U.HasOrthogonalProjection]
    (S : Set (Lp ℝ 2 normalizedIntervalMeasure)) {ι : Type u} [Fintype ι]
    (n r M : ℕ) (hn : n ≠ 0) (e : OuterWeightMatrixEnvironment n r)
    (A : Fin n → Fin r → ℝ) (net : ι → U) (B kappa delta epsilon : ℝ) (hepsilon : epsilon < 1)
    (hB : 0 ≤ B) (z : InitializationCoordinate n r → ℝ)
    (hunit : ∀ i, ‖net i‖ = 1)
    (hcover : ∀ g : U, ‖g‖ = 1 → ∃ i, ‖g - net i‖ ≤ delta)
    (hresidual : ∀ f : Lp ℝ 2 normalizedIntervalMeasure, f ∈ S → ‖f‖ = 1 →
      ‖f - U.starProjection f‖ ≤ epsilon)
    (hz : z ∉ initializationFrozenHiddenTaylorStandardizedCosineCovarianceNetAmplitudeBadEvent
      n r M e A (fun i ↦ (net i : Lp ℝ 2 normalizedIntervalMeasure)) ((n : ℝ) * kappa) B) :
    ∀ f : Lp ℝ 2 normalizedIntervalMeasure, f ∈ S → ‖f‖ = 1 →
      (kappa - 2 * B ^ 2 * delta) - 4 * B ^ 2 * epsilon ≤
        inner ℝ
          (outerWeightMatrixEnvironmentFrozenHiddenTaylorStandardizedCosineCovariance n r M e A
            (fun k ↦ initializationStandardizedOutputAmplitudeVector n r z k) f) f := by
  refine
    frozenCosineCovariance_quadratic_lower_on_set_of_not_mem_netAmplitudeBadEvent_of_norm_sub_le
      U S n r M hn e A net B kappa delta epsilon hepsilon hB z hunit hcover ?_ hz
  intro f hfS hf
  refine ⟨U.orthogonalProjectionOnto f, ?_⟩
  simpa using hresidual f hfS hf

end

end MMNNTrain
