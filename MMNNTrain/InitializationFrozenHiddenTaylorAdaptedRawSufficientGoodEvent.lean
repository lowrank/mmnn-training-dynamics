import MMNNTrain.InitializationAllFrequencySupport
import MMNNTrain.InitializationFrozenHiddenTaylorReferenceWeightedJointGoodEvent
import MMNNTrain.InitializationUniformFixedBlockCompactifiedChordUniformHoeffding
import MMNNTrain.InitializationUniformSineFeatureLimitSectionNorm

/-!
# Raw sufficient event for the adapted compactified-chord comparison

This module intersects the almost-sure frequency support, the uniform source-section
approximation, and the joint cosine-image/weighted-sine reference event.  The complement
bound keeps the three corresponding charges explicit and does not use a determinant theorem.
-/

namespace MMNNTrain

open MeasureTheory Set

noncomputable section

/-- Raw event supplying frequency support, section approximation, and both adapted reference
comparisons for one endpoint pair. -/
def initializationFrozenHiddenTaylorAdaptedRawSufficientGoodEvent
    (n r sourceMesh kernelMesh M t : ℕ) (B A W H deviation tau x y sectionEpsilon : ℝ)
    (cosineEpsilon sineEpsilon : ℝ) : Set (InitializationCoordinate n r → ℝ) :=
  allInnerFrequencyUnitEvent n r ∩
    (initializationCompactifiedChordSourceUniformTailEvent
      n r sourceMesh x y sectionEpsilon)ᶜ ∩
    initializationFrozenHiddenTaylorReferenceWeightedJointGoodEvent
      n r kernelMesh M t B A W H deviation tau
        (uniformSineFeatureLimitCompactifiedChordCompactSection x y)
        cosineEpsilon sineEpsilon

/-- Failure of the raw sufficient event is bounded by the source-grid charge, the existing
cosine-image reference failure, and the weighted sine-covariance Hoeffding charge. -/
theorem measure_initializationFrozenHiddenTaylorAdaptedRawSufficientGoodEvent_compl_le
    {n r sourceMesh : ℕ} (kernelMesh M t : ℕ)
    (B A W H deviation tau x y sectionEpsilon cosineEpsilon : ℝ)
    {sineEpsilon : ℝ} (hn : n ≠ 0) (hsourceMesh : 0 < sourceMesh)
    (hsectionEpsilon : 0 ≤ sectionEpsilon) (hsineEpsilon : 0 ≤ sineEpsilon) :
    (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
        (initializationFrozenHiddenTaylorAdaptedRawSufficientGoodEvent
          n r sourceMesh kernelMesh M t B A W H deviation tau x y sectionEpsilon
            cosineEpsilon sineEpsilon)ᶜ ≤
      ENNReal.ofReal (((sourceMesh + 1 : ℕ) : ℝ) *
        (2 * Real.exp (-((n : ℝ) * sectionEpsilon) ^ 2 /
          (2 * ∑ _j ∈ (Finset.univ : Finset (Fin n)),
            boundedIntervalSubgaussianVariance (-1) 1)))) +
      (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
        (initializationFrozenHiddenTaylorCosineImageReferenceGoodEvent
          n r kernelMesh M B A W H deviation tau cosineEpsilon)ᶜ +
      ENNReal.ofReal (∑ _ij : Fin 5 × Fin 5,
        4 * Real.exp (-(2 * sineEpsilon) ^ 2 /
          (2 * ∑ _k : Fin n,
            boundedIntervalSubgaussianVariance 0 ((n : ℝ)⁻¹ * (2 * 1) ^ 2)))) := by
  let μ : Measure (InitializationCoordinate n r → ℝ) := initializationProbabilitySpace n r
  let F := allInnerFrequencyUnitEvent n r
  let S := initializationCompactifiedChordSourceUniformTailEvent
    n r sourceMesh x y sectionEpsilon
  let J := initializationFrozenHiddenTaylorReferenceWeightedJointGoodEvent
    n r kernelMesh M t B A W H deviation tau
      (uniformSineFeatureLimitCompactifiedChordCompactSection x y)
      cosineEpsilon sineEpsilon
  have hfrequency : μ Fᶜ = 0 := by
    exact ae_iff.mp (ae_mem_allInnerFrequencyUnitEvent n r)
  have hsource : μ S ≤ ENNReal.ofReal (((sourceMesh + 1 : ℕ) : ℝ) *
      (2 * Real.exp (-((n : ℝ) * sectionEpsilon) ^ 2 /
        (2 * ∑ _j ∈ (Finset.univ : Finset (Fin n)),
          boundedIntervalSubgaussianVariance (-1) 1)))) := by
    rw [← MeasureTheory.ofReal_measureReal]
    exact ENNReal.ofReal_le_ofReal
      (initializationCompactifiedChordSourceUniformTailEvent_measureReal_le
        (Nat.pos_of_ne_zero hn) hsourceMesh x y sectionEpsilon hsectionEpsilon)
  have hjoint : μ Jᶜ ≤
      μ (initializationFrozenHiddenTaylorCosineImageReferenceGoodEvent
        n r kernelMesh M B A W H deviation tau cosineEpsilon)ᶜ +
      ENNReal.ofReal (∑ _ij : Fin 5 × Fin 5,
        4 * Real.exp (-(2 * sineEpsilon) ^ 2 /
          (2 * ∑ _k : Fin n,
            boundedIntervalSubgaussianVariance 0 ((n : ℝ)⁻¹ * (2 * 1) ^ 2)))) := by
    simpa only [μ, J] using
      (measure_initializationFrozenHiddenTaylorReferenceWeightedJointGoodEvent_compl_le
        M t B A W H deviation tau
          (uniformSineFeatureLimitCompactifiedChordCompactSection x y)
          (norm_uniformSineFeatureLimitCompactifiedChordCompactSection_le_one x y)
          cosineEpsilon hsineEpsilon)
  change μ ((F ∩ Sᶜ ∩ J)ᶜ) ≤ _
  rw [compl_inter, compl_inter, compl_compl]
  calc
    μ (Fᶜ ∪ S ∪ Jᶜ) ≤ (μ Fᶜ + μ S) + μ Jᶜ := by
      exact (measure_union_le _ _).trans
        (add_le_add (measure_union_le _ _) le_rfl)
    _ ≤ _ := by
      rw [hfrequency, zero_add]
      simpa only [add_assoc] using add_le_add hsource hjoint

end

end MMNNTrain
