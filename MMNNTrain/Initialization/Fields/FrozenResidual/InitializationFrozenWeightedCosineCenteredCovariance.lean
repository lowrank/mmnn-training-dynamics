import MMNNTrain.Initialization.Fields.FrozenResidual.InitializationFrozenWeightedCosineCovarianceContraction
import MMNNTrain.Initialization.Conditioning.Amplitudes.InitializationStandardizedOutputAmplitudeFourthMoment
import MMNNTrain.Model.Operators.OuterCovarianceLowerPerturbation

/-!
The centered frozen cosine covariance.

For frozen cosine rows `cₖ`, the standardized amplitude covariance is
`R_ξ = n⁻¹ Σₖ ξₖ² cₖ ⊗ cₖ`.  This file defines its deterministic reference
`R₀ = (3 n)⁻¹ Σₖ cₖ ⊗ cₖ` and records the exact centered-square identity
for their difference.  It makes no concentration or operator-norm claim.
-/

namespace MMNNTrain

open MeasureTheory ProbabilityTheory

noncomputable section

/-- The deterministic reference covariance of frozen cosine rows at the
standardized output-amplitude variance `1 / 3`. -/
def outerWeightMatrixEnvironmentFrozenHiddenTaylorReferenceCosineCovariance
    (n r M : ℕ) (e : OuterWeightMatrixEnvironment n r) (A : Fin n → Fin r → ℝ) :
    Lp ℝ 2 normalizedIntervalMeasure →L[ℝ] Lp ℝ 2 normalizedIntervalMeasure :=
  (1 / 3 : ℝ) • (n : ℝ)⁻¹ • finiteRankL2EnergyOperator normalizedIntervalMeasure
    (outerWeightMatrixEnvironmentFrozenHiddenTaylorCosineFeatureL2 n r M e A)

/-- The amplitude-dependent fluctuation about the exact deterministic
reference covariance. -/
def outerWeightMatrixEnvironmentFrozenHiddenTaylorCenteredCosineCovariance
    (n r M : ℕ) (e : OuterWeightMatrixEnvironment n r) (A : Fin n → Fin r → ℝ)
    (xi : Fin n → ℝ) :
    Lp ℝ 2 normalizedIntervalMeasure →L[ℝ] Lp ℝ 2 normalizedIntervalMeasure :=
  outerWeightMatrixEnvironmentFrozenHiddenTaylorStandardizedCosineCovariance n r M e A xi -
    outerWeightMatrixEnvironmentFrozenHiddenTaylorReferenceCosineCovariance n r M e A

/-- The reference covariance has the deterministic weighted cosine Gram
quadratic form. -/
theorem inner_outerWeightMatrixEnvironmentFrozenHiddenTaylorReferenceCosineCovariance_apply
    (n r M : ℕ) (e : OuterWeightMatrixEnvironment n r) (A : Fin n → Fin r → ℝ)
    (f : Lp ℝ 2 normalizedIntervalMeasure) :
    inner ℝ
      (outerWeightMatrixEnvironmentFrozenHiddenTaylorReferenceCosineCovariance n r M e A f) f =
      (1 / 3 : ℝ) * (n : ℝ)⁻¹ * ∑ k,
        (inner ℝ
          (outerWeightMatrixEnvironmentFrozenHiddenTaylorCosineFeatureL2 n r M e A k) f) ^ 2 := by
  unfold outerWeightMatrixEnvironmentFrozenHiddenTaylorReferenceCosineCovariance
  rw [smul_apply, inner_smul_left, smul_apply, inner_smul_left,
    inner_finiteRankL2EnergyOperator_apply]
  simp only [starRingEnd_apply, star_trivial]
  ring

/-- The centered covariance acts by the literal sum of centered amplitude
square coefficients times the frozen cosine rank-one rows. -/
theorem outerWeightMatrixEnvironmentFrozenHiddenTaylorCenteredCosineCovariance_apply
    (n r M : ℕ) (e : OuterWeightMatrixEnvironment n r) (A : Fin n → Fin r → ℝ)
    (xi : Fin n → ℝ) (f : Lp ℝ 2 normalizedIntervalMeasure) :
    outerWeightMatrixEnvironmentFrozenHiddenTaylorCenteredCosineCovariance n r M e A xi f =
      (n : ℝ)⁻¹ • ∑ k,
        ((xi k ^ 2 - 1 / 3) *
          inner ℝ
            (outerWeightMatrixEnvironmentFrozenHiddenTaylorCosineFeatureL2 n r M e A k) f) •
          outerWeightMatrixEnvironmentFrozenHiddenTaylorCosineFeatureL2 n r M e A k := by
  let phi : Fin n → Lp ℝ 2 normalizedIntervalMeasure := fun k ↦
    outerWeightMatrixEnvironmentFrozenHiddenTaylorCosineFeatureL2 n r M e A k
  have hstandard :
      ∑ k, InnerProductSpace.rankOne ℝ (xi k • phi k) (xi k • phi k) f =
        ∑ k, (xi k ^ 2 * inner ℝ (phi k) f) • phi k := by
    apply Finset.sum_congr rfl
    intro k _
    rw [InnerProductSpace.rankOne_apply, inner_smul_left, starRingEnd_apply,
      star_trivial, smul_smul]
    module
  have hreference :
      (1 / 3 : ℝ) • (n : ℝ)⁻¹ • ∑ k,
          InnerProductSpace.rankOne ℝ (phi k) (phi k) f =
        (n : ℝ)⁻¹ • ∑ k, ((1 / 3 : ℝ) * inner ℝ (phi k) f) • phi k := by
    calc
      (1 / 3 : ℝ) • (n : ℝ)⁻¹ • ∑ k,
          InnerProductSpace.rankOne ℝ (phi k) (phi k) f =
          ((1 / 3 : ℝ) * (n : ℝ)⁻¹) • ∑ k,
            InnerProductSpace.rankOne ℝ (phi k) (phi k) f := by
              rw [smul_smul]
      _ = ∑ k, ((1 / 3 : ℝ) * (n : ℝ)⁻¹) •
          InnerProductSpace.rankOne ℝ (phi k) (phi k) f := by
          rw [Finset.smul_sum]
      _ = ∑ k, (n : ℝ)⁻¹ • ((1 / 3 : ℝ) * inner ℝ (phi k) f) • phi k := by
          apply Finset.sum_congr rfl
          intro k _
          rw [InnerProductSpace.rankOne_apply, smul_smul]
          module
      _ = (n : ℝ)⁻¹ • ∑ k, ((1 / 3 : ℝ) * inner ℝ (phi k) f) • phi k := by
          rw [Finset.smul_sum]
  unfold outerWeightMatrixEnvironmentFrozenHiddenTaylorCenteredCosineCovariance
    outerWeightMatrixEnvironmentFrozenHiddenTaylorStandardizedCosineCovariance
    outerWeightMatrixEnvironmentFrozenHiddenTaylorReferenceCosineCovariance
    finiteRankL2EnergyOperator
  simp only [sub_apply, smul_apply, sum_apply]
  change ((n : ℝ)⁻¹ •
      ∑ k, InnerProductSpace.rankOne ℝ (xi k • phi k) (xi k • phi k) f) -
      (1 / 3 : ℝ) • (n : ℝ)⁻¹ •
        ∑ k, InnerProductSpace.rankOne ℝ (phi k) (phi k) f =
    (n : ℝ)⁻¹ • ∑ k,
      ((xi k ^ 2 - 1 / 3) * inner ℝ (phi k) f) • phi k
  rw [hstandard, hreference]
  calc
    (n : ℝ)⁻¹ • ∑ k, (xi k ^ 2 * inner ℝ (phi k) f) • phi k -
        (n : ℝ)⁻¹ • ∑ k, ((1 / 3 : ℝ) * inner ℝ (phi k) f) • phi k =
        (n : ℝ)⁻¹ •
          (∑ k, (xi k ^ 2 * inner ℝ (phi k) f) • phi k -
            ∑ k, ((1 / 3 : ℝ) * inner ℝ (phi k) f) • phi k) := by
          rw [smul_sub]
    _ = (n : ℝ)⁻¹ • ∑ k,
        ((xi k ^ 2 - 1 / 3) * inner ℝ (phi k) f) • phi k := by
          rw [← Finset.sum_sub_distrib]
          apply congrArg ((n : ℝ)⁻¹ • ·)
          apply Finset.sum_congr rfl
          intro k _
          rw [← sub_smul]
          congr 1
          ring
    _ = (n : ℝ)⁻¹ • ∑ k,
        ((xi k ^ 2 - 1 / 3) *
          inner ℝ
            (outerWeightMatrixEnvironmentFrozenHiddenTaylorCosineFeatureL2 n r M e A k) f) •
          outerWeightMatrixEnvironmentFrozenHiddenTaylorCosineFeatureL2 n r M e A k := by
          rfl

/-- The centered covariance quadratic form is exactly the weighted sum of
the independent centered amplitude squares. -/
theorem inner_outerWeightMatrixEnvironmentFrozenHiddenTaylorCenteredCosineCovariance_apply
    (n r M : ℕ) (e : OuterWeightMatrixEnvironment n r) (A : Fin n → Fin r → ℝ)
    (xi : Fin n → ℝ) (f : Lp ℝ 2 normalizedIntervalMeasure) :
    inner ℝ
      (outerWeightMatrixEnvironmentFrozenHiddenTaylorCenteredCosineCovariance n r M e A xi f) f =
      (n : ℝ)⁻¹ * ∑ k,
        (xi k ^ 2 - 1 / 3) *
          (inner ℝ
            (outerWeightMatrixEnvironmentFrozenHiddenTaylorCosineFeatureL2 n r M e A k) f) ^ 2 := by
  rw [outerWeightMatrixEnvironmentFrozenHiddenTaylorCenteredCosineCovariance,
    sub_apply, inner_sub_left,
    inner_outerWeightMatrixEnvironmentFrozenHiddenTaylorStandardizedCosineCovariance_apply,
    inner_outerWeightMatrixEnvironmentFrozenHiddenTaylorReferenceCosineCovariance_apply]
  have hsum :
      ∑ k, (xi k * inner ℝ
        (outerWeightMatrixEnvironmentFrozenHiddenTaylorCosineFeatureL2 n r M e A k) f) ^ 2 =
        ∑ k, xi k ^ 2 *
          (inner ℝ
            (outerWeightMatrixEnvironmentFrozenHiddenTaylorCosineFeatureL2 n r M e A k) f) ^ 2 := by
    apply Finset.sum_congr rfl
    intro k _
    ring
  rw [hsum]
  have hscale :
      (1 / 3 : ℝ) * (n : ℝ)⁻¹ * ∑ k,
          (inner ℝ
            (outerWeightMatrixEnvironmentFrozenHiddenTaylorCosineFeatureL2 n r M e A k) f) ^ 2 =
        (n : ℝ)⁻¹ * ∑ k, (1 / 3 : ℝ) *
          (inner ℝ
            (outerWeightMatrixEnvironmentFrozenHiddenTaylorCosineFeatureL2 n r M e A k) f) ^ 2 := by
    calc
      (1 / 3 : ℝ) * (n : ℝ)⁻¹ * ∑ k,
          (inner ℝ
            (outerWeightMatrixEnvironmentFrozenHiddenTaylorCosineFeatureL2 n r M e A k) f) ^ 2 =
          ∑ k, (1 / 3 : ℝ) * (n : ℝ)⁻¹ *
            (inner ℝ
              (outerWeightMatrixEnvironmentFrozenHiddenTaylorCosineFeatureL2 n r M e A k) f) ^
                2 := by
            rw [Finset.mul_sum]
      _ = ∑ k, (n : ℝ)⁻¹ * (1 / 3 : ℝ) *
          (inner ℝ
            (outerWeightMatrixEnvironmentFrozenHiddenTaylorCosineFeatureL2 n r M e A k) f) ^ 2 := by
          apply Finset.sum_congr rfl
          intro k _
          ring
      _ = (n : ℝ)⁻¹ * ∑ k, (1 / 3 : ℝ) *
          (inner ℝ
            (outerWeightMatrixEnvironmentFrozenHiddenTaylorCosineFeatureL2 n r M e A k) f) ^ 2 :=
          by
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro k _
            ring
  calc
    (n : ℝ)⁻¹ * ∑ k, xi k ^ 2 *
        (inner ℝ
          (outerWeightMatrixEnvironmentFrozenHiddenTaylorCosineFeatureL2 n r M e A k) f) ^ 2 -
        (1 / 3 : ℝ) * (n : ℝ)⁻¹ * ∑ k,
          (inner ℝ
            (outerWeightMatrixEnvironmentFrozenHiddenTaylorCosineFeatureL2 n r M e A k) f) ^ 2 =
        (n : ℝ)⁻¹ * ∑ k, xi k ^ 2 *
          (inner ℝ
            (outerWeightMatrixEnvironmentFrozenHiddenTaylorCosineFeatureL2 n r M e A k) f) ^ 2 -
          (n : ℝ)⁻¹ * ∑ k, (1 / 3 : ℝ) *
            (inner ℝ
              (outerWeightMatrixEnvironmentFrozenHiddenTaylorCosineFeatureL2 n r M e A k) f) ^
                2 := by
          rw [hscale]
    _ =
        (n : ℝ)⁻¹ *
          (∑ k, xi k ^ 2 *
            (inner ℝ
              (outerWeightMatrixEnvironmentFrozenHiddenTaylorCosineFeatureL2 n r M e A k) f) ^ 2 -
            ∑ k, (1 / 3 : ℝ) *
              (inner ℝ
                (outerWeightMatrixEnvironmentFrozenHiddenTaylorCosineFeatureL2 n r M e A k) f) ^
                  2) := by
          ring
    _ = (n : ℝ)⁻¹ * ∑ k,
        (xi k ^ 2 - 1 / 3) *
          (inner ℝ
            (outerWeightMatrixEnvironmentFrozenHiddenTaylorCosineFeatureL2 n r M e A k) f) ^ 2 := by
          rw [← Finset.sum_sub_distrib]
          apply congrArg ((n : ℝ)⁻¹ * ·)
          apply Finset.sum_congr rfl
          intro k _
          ring

/-- For a fixed frozen test direction, the centered covariance has the
exact scalar second moment supplied by the standardized Gaussian fourth
moment. -/
theorem integral_sq_inner_outerWeightMatrixEnvironmentFrozenHiddenTaylorCenteredCosineCovariance
    (n r M : ℕ) (hn : n ≠ 0) (e : OuterWeightMatrixEnvironment n r)
    (A : Fin n → Fin r → ℝ) (f : Lp ℝ 2 normalizedIntervalMeasure) :
    ∫ z,
      (inner ℝ
        (outerWeightMatrixEnvironmentFrozenHiddenTaylorCenteredCosineCovariance n r M e A
          (fun k ↦ initializationStandardizedOutputAmplitudeVector n r z k) f) f) ^ 2
      ∂(initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)) =
      (2 / 9 : ℝ) * ∑ k,
        ((n : ℝ)⁻¹ *
          (inner ℝ
            (outerWeightMatrixEnvironmentFrozenHiddenTaylorCosineFeatureL2 n r M e A k) f) ^ 2) ^
              2 := by
  let weight : Fin n → ℝ := fun k ↦
    (n : ℝ)⁻¹ *
      (inner ℝ
        (outerWeightMatrixEnvironmentFrozenHiddenTaylorCosineFeatureL2 n r M e A k) f) ^ 2
  calc
    ∫ z,
        (inner ℝ
          (outerWeightMatrixEnvironmentFrozenHiddenTaylorCenteredCosineCovariance n r M e A
            (fun k ↦ initializationStandardizedOutputAmplitudeVector n r z k) f) f) ^ 2
        ∂(initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)) =
        ∫ z, (∑ k, weight k *
          (initializationStandardizedOutputAmplitudeVector n r z k ^ 2 - 1 / 3)) ^ 2
          ∂(initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)) := by
            apply integral_congr_ae
            filter_upwards with z
            rw [inner_outerWeightMatrixEnvironmentFrozenHiddenTaylorCenteredCosineCovariance_apply]
            simp only [weight]
            rw [Finset.mul_sum]
            congr 1
            apply Finset.sum_congr rfl
            intro k _
            ring
    _ = (2 / 9 : ℝ) * ∑ k, weight k ^ 2 :=
      initialization_standardizedOutputAmplitude_integral_sum_centered_sq_sq n r hn weight
    _ = (2 / 9 : ℝ) * ∑ k,
        ((n : ℝ)⁻¹ *
          (inner ℝ
            (outerWeightMatrixEnvironmentFrozenHiddenTaylorCosineFeatureL2 n r M e A k) f) ^ 2) ^
              2 := by
          rfl

/-- A covariance-norm control has the manuscript's deterministic
reference-minus-error lower form for every test direction. -/
theorem frozenHiddenTaylorReferenceCosineCovariance_sub_opNorm_le
    (n r M : ℕ) (e : OuterWeightMatrixEnvironment n r) (A : Fin n → Fin r → ℝ)
    (xi : Fin n → ℝ) (epsilon : ℝ) (f : Lp ℝ 2 normalizedIntervalMeasure)
    (hcovariance :
      ‖outerWeightMatrixEnvironmentFrozenHiddenTaylorCenteredCosineCovariance n r M e A xi‖ ≤
        epsilon) :
    inner ℝ
      (outerWeightMatrixEnvironmentFrozenHiddenTaylorReferenceCosineCovariance n r M e A f) f -
        epsilon * ‖f‖ ^ 2 ≤
      inner ℝ
        (outerWeightMatrixEnvironmentFrozenHiddenTaylorStandardizedCosineCovariance n r M e A xi f)
        f := by
  apply quadratic_reference_sub_opNorm_le
    (outerWeightMatrixEnvironmentFrozenHiddenTaylorReferenceCosineCovariance n r M e A)
    (outerWeightMatrixEnvironmentFrozenHiddenTaylorStandardizedCosineCovariance n r M e A xi)
    epsilon f
  rw [norm_sub_rev]
  simpa only [outerWeightMatrixEnvironmentFrozenHiddenTaylorCenteredCosineCovariance] using
    hcovariance

end

end MMNNTrain
