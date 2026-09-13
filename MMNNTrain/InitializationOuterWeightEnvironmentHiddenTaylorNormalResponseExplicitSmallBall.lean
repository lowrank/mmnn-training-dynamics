import MMNNTrain.InitializationOuterWeightEnvironmentHiddenTaylorNormalResponseCoordinateCovariance
import MMNNTrain.InitializationOuterWeightEnvironmentHiddenTaylorNormalResponseSmallBall

/-!
Five-coordinate small-ball handoff from explicit deterministic covariance
factors for a frozen hidden-Taylor normal response.  It contains no assertion
that a concrete response family satisfies those factors.
-/

namespace MMNNTrain

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Real

noncomputable section

/-- Explicit diagonal and off-diagonal covariance-factor hypotheses imply the
five-coordinate box bound for the phase-exposed normal response kernel. -/
theorem normalResponse_finFive_abs_le_of_explicit_factors
    (n r M : ℕ) (d : Fin 5 → Fin n → ℝ) (u : Fin 5 → Fin r → ℝ)
    (ep : OuterWeightMatrixEnvironment n r × (Fin n → Fin r → ℝ)) {s t : ℝ}
    (hs : 0 < s)
    (hoffDiagonal : ∀ i j : Fin 5, i ≠ j →
      (∑ k, d i k * d j k) = 0 ∨
        inner ℝ
          (outerWeightNormalProjection r
            (outerWeightMatrixEnvironmentHiddenTaylorSubspace n r M ep.1)
            ((EuclideanSpace.equiv (Fin r) ℝ).symm (u i)))
          (outerWeightNormalProjection r
            (outerWeightMatrixEnvironmentHiddenTaylorSubspace n r M ep.1)
            ((EuclideanSpace.equiv (Fin r) ℝ).symm (u j))) = 0)
    (hdiagonal : ∀ i : Fin 5,
      s ^ 2 ≤ (outerWeightVariance r : ℝ) * (∑ k, d i k ^ 2) *
        ‖outerWeightNormalProjection r
          (outerWeightMatrixEnvironmentHiddenTaylorSubspace n r M ep.1)
          ((EuclideanSpace.equiv (Fin r) ℝ).symm (u i))‖ ^ 2) :
    initializationOuterWeightMatrixEnvironmentHiddenTaylorNormalResponseConditionalKernel
      n r M 5 d u ep {x | ∀ i, |x i| ≤ t} ≤
      (ENNReal.ofReal ((√(2 * Real.pi) * s)⁻¹) * ENNReal.ofReal (2 * t)) ^ 5 := by
  apply normalResponse_finFive_abs_le n r M d u ep hs
  · intro i j hij
    rw [normalResponseCoordinate_covariance]
    rcases hoffDiagonal i j hij with hrow | htest
    · rw [hrow]
      ring
    · rw [htest]
      ring
  · intro i
    rw [← covariance_self (measurable_pi_apply i).aemeasurable,
      normalResponseCoordinate_covariance]
    rw [real_inner_self_eq_norm_sq]
    simpa only [pow_two] using hdiagonal i

end

end MMNNTrain
