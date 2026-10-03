import MMNNTrain.Model.Initialization.InitializationAllFrequencySupport
import MMNNTrain.Initialization.Fields.FrozenTaylor.InitializationFrozenHiddenTaylorKernelAdaptedGeneralWidthReferenceComparison
import MMNNTrain.Initialization.Fields.Uniform.InitializationUniformFixedBlockCompactifiedChordUniformHoeffding
import MMNNTrain.Initialization.Fields.Uniform.InitializationUniformSineFeatureLimitSectionNorm

/-!
# General-width raw event for the adapted compactified-chord comparison

This is the manuscript-width version of the raw sufficient event.  It keeps
the hidden width `n` and outer rank `r` independent and combines frequency
support, source-section approximation, the strong cosine-image event, and the
general `K_{n,r}`-weighted sine covariance event.
-/

namespace MMNNTrain

open MeasureTheory Set
open scoped ENNReal

noncomputable section

/-- Raw sufficient event for one compactified endpoint pair at independent
hidden width and outer rank. -/
def initializationFrozenHiddenTaylorAdaptedGeneralWidthRawSufficientGoodEvent
    (n r sourceMesh kernelMesh M : ℕ)
    (B A W H deviation tau x y sectionEpsilon cosineEpsilon sineEpsilon : ℝ) :
    Set (InitializationCoordinate n r → ℝ) :=
  allInnerFrequencyUnitEvent n r ∩
    (initializationCompactifiedChordSourceUniformTailEvent
      n r sourceMesh x y sectionEpsilon)ᶜ ∩
    initializationFrozenHiddenTaylorGeneralWidthReferenceWeightedJointGoodEvent
      n r kernelMesh M B A W H deviation tau
        (uniformSineFeatureLimitCompactifiedChordCompactSection x y)
        cosineEpsilon sineEpsilon

/-- Failure of the general-width raw event is bounded by its explicit source,
cosine-image, and weighted-sine charges. -/
theorem measure_initializationFrozenHiddenTaylorAdaptedGeneralWidthRawSufficientGoodEvent_compl_le
    {n r sourceMesh : ℕ} (kernelMesh M : ℕ)
    (B A W H deviation tau x y sectionEpsilon cosineEpsilon : ℝ)
    {sineEpsilon : ℝ} (hn : n ≠ 0) (hsourceMesh : 0 < sourceMesh)
    (hsectionEpsilon : 0 ≤ sectionEpsilon) (hsineEpsilon : 0 ≤ sineEpsilon) :
    (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
        (initializationFrozenHiddenTaylorAdaptedGeneralWidthRawSufficientGoodEvent
          n r sourceMesh kernelMesh M B A W H deviation tau x y sectionEpsilon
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
  let C := initializationFrozenHiddenTaylorCosineImageReferenceGoodEvent
    n r kernelMesh M B A W H deviation tau cosineEpsilon
  let Q := initializationFrozenHiddenTaylorGeneralReferenceWeightedSineCovarianceBadEvent
    n r M (uniformSineFeatureLimitCompactifiedChordCompactSection x y) sineEpsilon
  have hfrequency : μ Fᶜ = 0 :=
    ae_iff.mp (ae_mem_allInnerFrequencyUnitEvent n r)
  have hsource : μ S ≤ ENNReal.ofReal (((sourceMesh + 1 : ℕ) : ℝ) *
      (2 * Real.exp (-((n : ℝ) * sectionEpsilon) ^ 2 /
        (2 * ∑ _j ∈ (Finset.univ : Finset (Fin n)),
          boundedIntervalSubgaussianVariance (-1) 1)))) := by
    rw [← MeasureTheory.ofReal_measureReal]
    exact ENNReal.ofReal_le_ofReal
      (initializationCompactifiedChordSourceUniformTailEvent_measureReal_le
        (Nat.pos_of_ne_zero hn) hsourceMesh x y sectionEpsilon hsectionEpsilon)
  have hsine : μ Q ≤ ENNReal.ofReal (∑ _ij : Fin 5 × Fin 5,
      4 * Real.exp (-(2 * sineEpsilon) ^ 2 /
        (2 * ∑ _k : Fin n,
          boundedIntervalSubgaussianVariance 0 ((n : ℝ)⁻¹ * (2 * 1) ^ 2)))) := by
    simpa only [μ, Q] using
      measure_initializationFrozenHiddenTaylorGeneralReferenceWeightedSineCovarianceBadEvent_le
        M (uniformSineFeatureLimitCompactifiedChordCompactSection x y)
          (norm_uniformSineFeatureLimitCompactifiedChordCompactSection_le_one x y)
          hsineEpsilon
  change μ ((F ∩ Sᶜ ∩ (C ∩ Qᶜ))ᶜ) ≤ _
  rw [compl_inter, compl_inter, compl_inter, compl_compl, compl_compl]
  calc
    μ (Fᶜ ∪ S ∪ (Cᶜ ∪ Q)) ≤ (μ Fᶜ + μ S) + (μ Cᶜ + μ Q) := by
      exact (measure_union_le _ _).trans
        (add_le_add (measure_union_le _ _) (measure_union_le _ _))
    _ ≤ _ := by
      rw [hfrequency, zero_add]
      simpa only [add_assoc] using add_le_add hsource (add_le_add le_rfl hsine)

end

end MMNNTrain
