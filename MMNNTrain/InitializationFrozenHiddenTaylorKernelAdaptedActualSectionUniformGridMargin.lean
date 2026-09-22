import MMNNTrain.CompactifiedChordFiniteGrid
import MMNNTrain.InitializationFrozenHiddenTaylorAdaptedRawSufficientGoodEvent
import MMNNTrain.InitializationFrozenHiddenTaylorKernelAdaptedActualSectionSingularValueMargin

/-!
# Uniform endpoint-grid margin for the actual compactified section

The eventual determinant margin for the finite triple reference is uniform
over the whole compactified endpoint square.  Consequently one common error
budget and one common singular-value budget suffice at every node of any
positive-resolution endpoint grid.  This module only performs that
deterministic reduction; probability bounds for the raw good events remain
separate.
-/

namespace MMNNTrain

open Filter MeasureTheory Set Topology

noncomputable section

/-- Eventually in the diagonal width, one positive finite-reference margin
simultaneously gives the same fifth-singular-value margin at every endpoint
grid node, provided the common explicit budgets hold and the raw good event
holds at every node. -/
theorem
    exists_pos_eventually_uniform_frozenHiddenTaylorKernelAdaptedActualSection_grid_margin :
    ∃ d : ℝ, 0 < d ∧ ∀ᶠ t : ℕ in atTop,
      ∀ {endpointN sourceMesh kernelMesh M : ℕ}, t ≠ 0 → 0 < endpointN →
      ∀ (B A W H deviation tau sectionEpsilon cosineEpsilon sineEpsilon sigma : ℝ),
      1 ≤ ((t : ℝ) + 1) * H →
      initializationFrozenHiddenTaylorGaussianChordUniformError t t M H ≤ 1 →
      (let rho :=
        2 * (sectionEpsilon + 4 / (sourceMesh : ℝ)) / 3 +
          (2 * (cosineEpsilon + 2 *
              (initializationFrozenHiddenTaylorGaussianChordUniformError t t M H +
                (deviation +
                  initializationOuterFeatureMatrixFiberGaussianChordReferenceAbsTailMeshExcess
                    t t kernelMesh tau))) +
            (sineEpsilon +
              (initializationFrozenHiddenTaylorGaussianChordUniformError t t M H +
                (deviation +
                  initializationOuterFeatureMatrixFiberGaussianChordReferenceAbsTailMeshExcess
                    t t kernelMesh tau)))) / 3
       600 * rho * (1 + rho) ^ 4 ≤ d / (2 * 3 ^ 5)) →
      0 < sigma → sigma ^ 2 ≤ (d / (2 * 3 ^ 5)) / 5 ^ 4 →
      ∀ {z : InitializationCoordinate t t → ℝ},
      (∀ x ∈ compactifiedChordSourceGrid endpointN,
        ∀ y ∈ compactifiedChordSourceGrid endpointN,
          z ∈ initializationFrozenHiddenTaylorAdaptedRawSufficientGoodEvent
            t t sourceMesh kernelMesh M t B A W H deviation tau x y sectionEpsilon
              cosineEpsilon sineEpsilon) →
      ∀ x ∈ compactifiedChordSourceGrid endpointN,
        ∀ y ∈ compactifiedChordSourceGrid endpointN,
          sigma ≤ LinearMap.singularValues
            (frozenHiddenTaylorConditionalCosineKernelAdaptedAnalysisMap
              (n := t) (r := t) (M := M) (nonAmplitudeEnvironmentTuple t t z)
              (nonAmplitudeEnvironmentCompactifiedChordSection t t x y
                (nonAmplitudeEnvironmentTuple t t z))
              (continuous_nonAmplitudeEnvironmentCompactifiedChordSection t t x y
                (nonAmplitudeEnvironmentTuple t t z))
              trigonometricFiveTests) 4 := by
  obtain ⟨d, hd, hreference⟩ :=
    exists_pos_eventually_uniform_compactifiedTripleKernelFiveTestMatrix_det_lower
  refine ⟨d, hd, ?_⟩
  filter_upwards [hreference] with t htReference
  intro endpointN sourceMesh kernelMesh M ht hendpointN
    B A W H deviation tau sectionEpsilon cosineEpsilon sineEpsilon sigma
    hcenter hsmall hbudget hsigma hsigmaSq z hraw x hx y hy
  have hxIcc : x ∈ Set.Icc (-1 : ℝ) 1 :=
    mem_Icc_of_mem_compactifiedChordSourceGrid hendpointN hx
  have hyIcc : y ∈ Set.Icc (-1 : ℝ) 1 :=
    mem_Icc_of_mem_compactifiedChordSourceGrid hendpointN hy
  have hrawxy := hraw x hx y hy
  change z ∈ allInnerFrequencyUnitEvent t t ∩
      (initializationCompactifiedChordSourceUniformTailEvent
        t t sourceMesh x y sectionEpsilon)ᶜ ∩
      initializationFrozenHiddenTaylorReferenceWeightedJointGoodEvent
        t t kernelMesh M t B A W H deviation tau
          (uniformSineFeatureLimitCompactifiedChordCompactSection x y)
          cosineEpsilon sineEpsilon at hrawxy
  rcases hrawxy with ⟨⟨hfrequencyRaw, hsection⟩, hgood⟩
  have hfrequency : nonAmplitudeEnvironmentTuple t t z ∈
      nonAmplitudeEnvironmentInnerFrequencyUnitEvent t t :=
    (mem_nonAmplitudeEnvironmentInnerFrequencyUnitEvent_iff z).mpr hfrequencyRaw
  have hdet : d ≤
      (initializationGaussianChordReferenceTripleKernelFiveTestMatrix t
        (uniformSineFeatureLimitCompactifiedChordCompactSection x y)).det := by
    simpa only using htReference
      ((⟨x, hxIcc⟩ : Set.Icc (-1 : ℝ) 1), (⟨y, hyIcc⟩ : Set.Icc (-1 : ℝ) 1))
  exact
    frozenHiddenTaylorCosineKernelAdaptedActualSectionAnalysisMap_singularValue_four_lower
      ht M B A W H deviation tau x y sectionEpsilon cosineEpsilon sineEpsilon d sigma hd
        hcenter hsmall hfrequency hsection hgood hdet (by simpa only using hbudget)
        hsigma hsigmaSq

end

end MMNNTrain
