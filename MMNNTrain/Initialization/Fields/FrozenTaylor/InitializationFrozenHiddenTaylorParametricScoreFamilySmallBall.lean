import MMNNTrain.Scaffold.Probability.SmallBall.GaussianFiveCovarianceSmallBall
import MMNNTrain.Initialization.Fields.FrozenTaylor.InitializationFrozenHiddenTaylorParametricScoreFamilyKernel

/-!
Conditional five-coordinate small balls for the full frozen hidden-Taylor
candidate.  The tangential component is an exposed deterministic translation;
the theorem assumes, rather than proves, the required frozen covariance
certificates.
-/

namespace MMNNTrain

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Real

noncomputable section

/-- The full phase-exposed frozen candidate family obeys the five-coordinate
Gaussian box bound once the frozen coefficient and projected-test Gram factors
have the supplied off-diagonal and diagonal certificates. -/
theorem initializationFrozenHiddenTaylorParametricScoreFamily_finFive_abs_le_of_explicit_factors
    (n r M : ℕ) {target : ℝ → ℝ} {v : Fin 5 → ℝ → ℝ}
    (htarget : Continuous target) (hv : ∀ j, Continuous (v j))
    (u : Fin 5 → Fin r → ℝ) (ep : OuterWeightMatrixEnvironment n r × (Fin n → Fin r → ℝ))
    {s t : ℝ} (hs : 0 < s)
    (hoffDiagonal : ∀ i j : Fin 5, i ≠ j →
      (∑ k, outerWeightMatrixEnvironmentFrozenHiddenTaylorCoefficient n r M ep.1 ep.2
        target (v i) k *
        outerWeightMatrixEnvironmentFrozenHiddenTaylorCoefficient n r M ep.1 ep.2
          target (v j) k) = 0 ∨
        inner ℝ
          (outerWeightNormalProjection r
            (outerWeightMatrixEnvironmentHiddenTaylorSubspace n r M ep.1)
            ((EuclideanSpace.equiv (Fin r) ℝ).symm (u i)))
          (outerWeightNormalProjection r
            (outerWeightMatrixEnvironmentHiddenTaylorSubspace n r M ep.1)
            ((EuclideanSpace.equiv (Fin r) ℝ).symm (u j))) = 0)
    (hdiagonal : ∀ i : Fin 5,
      s ^ 2 ≤ (outerWeightVariance r : ℝ) *
        (∑ k, outerWeightMatrixEnvironmentFrozenHiddenTaylorCoefficient n r M ep.1 ep.2
          target (v i) k ^ 2) *
        ‖outerWeightNormalProjection r
          (outerWeightMatrixEnvironmentHiddenTaylorSubspace n r M ep.1)
          ((EuclideanSpace.equiv (Fin r) ℝ).symm (u i))‖ ^ 2) :
    (((((initializationOuterWeightMatrixEnvironmentHiddenTaylorNormalConditionalKernel n r M) ⊗ₖ
      Kernel.deterministic
        (outerWeightMatrixEnvironmentFrozenHiddenTaylorParametricNormalFamily n r M 5 target v u)
        (measurable_outerWeightMatrixEnvironmentFrozenHiddenTaylorParametricNormalFamily
          n r M 5 htarget hv u)).snd) ⊗ₖ
      Kernel.deterministic
        (outerWeightMatrixEnvironmentFrozenHiddenTaylorParametricScoreFamily n r M 5 target v u)
        (measurable_outerWeightMatrixEnvironmentFrozenHiddenTaylorParametricScoreFamily
          n r M 5 htarget hv u)).snd) ep {x | ∀ i, |x i| ≤ t} ≤
      (ENNReal.ofReal ((√(2 * Real.pi) * s)⁻¹) * ENNReal.ofReal (2 * t)) ^ 5 := by
  rw [initializationFrozenHiddenTaylorParametricScoreFamilyKernel_apply
    n r M 5 htarget hv u ep]
  let K := initializationOuterWeightMatrixEnvironmentHiddenTaylorNormalResponseConditionalKernel
    n r M 5
    (fun j k ↦ outerWeightMatrixEnvironmentFrozenHiddenTaylorCoefficient n r M ep.1 ep.2
      target (v j) k)
    u ep
  let c := outerWeightMatrixEnvironmentFrozenHiddenTaylorParametricTangentialFamily
    n r M 5 target v u ep
  have hbox : MeasurableSet {x : Fin 5 → ℝ | ∀ i, |x i| ≤ t} := by
    rw [show {x : Fin 5 → ℝ | ∀ i, |x i| ≤ t} =
      ⋂ i, {x : Fin 5 → ℝ | |x i| ≤ t} by
        ext x
        simp]
    apply MeasurableSet.iInter
    intro i
    exact measurableSet_le (continuous_abs.measurable.comp (measurable_pi_apply i))
      measurable_const
  have htranslation : Measurable (fun y : Fin 5 → ℝ ↦ c + y) :=
    measurable_const.add measurable_id
  rw [Measure.map_apply htranslation hbox]
  change K {y | ∀ i, |c i + y i| ≤ t} ≤ _
  apply measure_finFive_abs_le_of_joint_hasGaussianLaw_const_add c
  · exact initializationOuterWeightMatrixEnvironmentHiddenTaylorNormalResponseKernel_hasGaussianLaw
      n r M 5
      (fun j k ↦ outerWeightMatrixEnvironmentFrozenHiddenTaylorCoefficient n r M ep.1 ep.2
        target (v j) k)
      u ep
  · intro i j hij
    rw [normalResponseCoordinate_covariance]
    rcases hoffDiagonal i j hij with hrow | htest
    · rw [hrow]
      ring
    · rw [htest]
      ring
  · exact hs
  · intro i
    rw [← covariance_self (measurable_pi_apply i).aemeasurable,
      normalResponseCoordinate_covariance, real_inner_self_eq_norm_sq]
    simpa only [pow_two] using hdiagonal i

end

end MMNNTrain
