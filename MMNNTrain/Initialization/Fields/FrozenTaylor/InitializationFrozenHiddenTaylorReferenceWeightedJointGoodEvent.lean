import MMNNTrain.Initialization.Fields.FrozenTaylor.InitializationFrozenHiddenTaylorCosineImageReferenceGoodEvent
import MMNNTrain.Initialization.Fields.FrozenTaylor.InitializationFrozenHiddenTaylorReferenceWeightedSineCovarianceTail

/-!
# Joint cosine-image and weighted sine-covariance reference event

This intersects the strong cosine-image reference event with the complement of
the weighted sine-covariance Hoeffding bad event.  Its failure ledger remains
modular: the first term is the cosine-image reference failure probability and
the second is the exact finite-family Hoeffding charge.
-/

namespace MMNNTrain

open MeasureTheory Set

noncomputable section

/-- The joint event on which the five empirical cosine images are close to
their finite reference images and the weighted middle sine covariance is close
to its fibre mean. -/
def initializationFrozenHiddenTaylorReferenceWeightedJointGoodEvent
    (n r N M t : ℕ) (B A W H deviation tau : ℝ)
    (v : C(Set.Icc (-1 : ℝ) 1, ℝ)) (cosineEpsilon sineEpsilon : ℝ) :
    Set (InitializationCoordinate n r → ℝ) :=
  initializationFrozenHiddenTaylorCosineImageReferenceGoodEvent
      n r N M B A W H deviation tau cosineEpsilon ∩
    (initializationFrozenHiddenTaylorReferenceWeightedSineCovarianceBadEvent
      n r M t v sineEpsilon)ᶜ

/-- The joint event fails only if the cosine-image reference event fails or
one of the twenty-five weighted sine-covariance entries violates its Hoeffding
bound. -/
theorem measure_initializationFrozenHiddenTaylorReferenceWeightedJointGoodEvent_compl_le
    {n r N : ℕ} (M t : ℕ) (B A W H deviation tau : ℝ)
    (v : C(Set.Icc (-1 : ℝ) 1, ℝ)) (hv : ‖v‖ ≤ 1)
    (cosineEpsilon : ℝ) {sineEpsilon : ℝ} (hsineEpsilon : 0 ≤ sineEpsilon) :
    (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
        (initializationFrozenHiddenTaylorReferenceWeightedJointGoodEvent
          n r N M t B A W H deviation tau v cosineEpsilon sineEpsilon)ᶜ ≤
      (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
          (initializationFrozenHiddenTaylorCosineImageReferenceGoodEvent
            n r N M B A W H deviation tau cosineEpsilon)ᶜ +
        ENNReal.ofReal (∑ _ij : Fin 5 × Fin 5,
          4 * Real.exp (-(2 * sineEpsilon) ^ 2 /
            (2 * ∑ _k : Fin n,
              boundedIntervalSubgaussianVariance 0 ((n : ℝ)⁻¹ * (2 * 1) ^ 2)))) := by
  rw [initializationFrozenHiddenTaylorReferenceWeightedJointGoodEvent,
    compl_inter, compl_compl]
  calc
    (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
        ((initializationFrozenHiddenTaylorCosineImageReferenceGoodEvent
            n r N M B A W H deviation tau cosineEpsilon)ᶜ ∪
          initializationFrozenHiddenTaylorReferenceWeightedSineCovarianceBadEvent
            n r M t v sineEpsilon) ≤
      (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
          (initializationFrozenHiddenTaylorCosineImageReferenceGoodEvent
            n r N M B A W H deviation tau cosineEpsilon)ᶜ +
        (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
          (initializationFrozenHiddenTaylorReferenceWeightedSineCovarianceBadEvent
            n r M t v sineEpsilon) := measure_union_le _ _
    _ ≤
      (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
          (initializationFrozenHiddenTaylorCosineImageReferenceGoodEvent
            n r N M B A W H deviation tau cosineEpsilon)ᶜ +
        ENNReal.ofReal (∑ _ij : Fin 5 × Fin 5,
          4 * Real.exp (-(2 * sineEpsilon) ^ 2 /
            (2 * ∑ _k : Fin n,
              boundedIntervalSubgaussianVariance 0 ((n : ℝ)⁻¹ * (2 * 1) ^ 2)))) :=
      add_le_add_right
        (measure_initializationFrozenHiddenTaylorReferenceWeightedSineCovarianceBadEvent_le
          M t v hv hsineEpsilon) _

end

end MMNNTrain
