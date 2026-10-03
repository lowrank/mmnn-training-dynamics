import MMNNTrain.Initialization.Fields.AdaptedGrids.InitializationKernelAdaptedChordGramGridEvent
import MMNNTrain.Initialization.Fields.FrozenTaylor.InitializationFrozenHiddenTaylorKernelAdaptedGeneralWidthActualSectionDeterminantEventTail

/-!
# Actual adapted determinant tail on the endpoint grid

The general-width fixed-node determinant tail is uniform in the endpoint
pair once the finite reference determinant has one compact-chart floor.
The measurable grid event therefore costs exactly the endpoint-grid
cardinality times the existing fixed-node ledger.
-/

namespace MMNNTrain

open MeasureTheory Set
open scoped ENNReal

noncomputable section

/-- The endpoint-independent failure charge in the actual-section adapted
determinant estimate. -/
def frozenHiddenTaylorAdaptedChordGridNodeFailureCharge
    (n r sourceMesh kernelMesh M : ℕ)
    (B A W H deviation tau sectionEpsilon cosineEpsilon sineEpsilon : ℝ) : ℝ≥0∞ :=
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
        boundedIntervalSubgaussianVariance 0 ((n : ℝ)⁻¹ * (2 * 1) ^ 2))))

/-- A uniform finite-reference determinant floor and one common error
budget give an explicit finite-grid probability tail at independent widths. -/
theorem measure_map_frozenHiddenTaylorAdaptedChordGridDetEvent_compl_le
    {n r sourceMesh kernelMesh M N : ℕ} (hn : n ≠ 0) (hN : 0 < N)
    (B A W H deviation tau sectionEpsilon cosineEpsilon sineEpsilon d : ℝ)
    (hsourceMesh : 0 < sourceMesh) (hsectionEpsilon : 0 ≤ sectionEpsilon)
    (hsineEpsilon : 0 ≤ sineEpsilon)
    (hcenter : 1 ≤ ((n : ℝ) + 1) * H)
    (hsmall : initializationFrozenHiddenTaylorGaussianChordUniformError n r M H ≤ 1)
    (hdet : ∀ xy : Set.Icc (-1 : ℝ) 1 × Set.Icc (-1 : ℝ) 1,
      d ≤ (initializationGaussianChordReferenceTripleKernelFiveTestMatrixGeneral n r
        (uniformSineFeatureLimitCompactifiedChordCompactSection xy.1 xy.2)).det)
    (hbudget :
      let rho :=
        2 * (sectionEpsilon + 4 / (sourceMesh : ℝ)) / 3 +
          (2 * (cosineEpsilon + 2 *
              (initializationFrozenHiddenTaylorGaussianChordUniformError n r M H +
                (deviation +
                  initializationOuterFeatureMatrixFiberGaussianChordReferenceAbsTailMeshExcess
                    n r kernelMesh tau))) +
            (sineEpsilon +
              (initializationFrozenHiddenTaylorGaussianChordUniformError n r M H +
                (deviation +
                  initializationOuterFeatureMatrixFiberGaussianChordReferenceAbsTailMeshExcess
                    n r kernelMesh tau)))) / 3
      600 * rho * (1 + rho) ^ 4 ≤ d / (2 * 3 ^ 5)) :
    ((initializationProbabilitySpace n r :
        Measure (InitializationCoordinate n r → ℝ)).map
      (nonAmplitudeEnvironmentTuple n r))
      (frozenHiddenTaylorConditionalCosineKernelAdaptedChordGridDetEvent
        n r M N (d / (2 * 3 ^ 5)))ᶜ ≤
      ((N + 1) ^ 2 : ℕ) *
        frozenHiddenTaylorAdaptedChordGridNodeFailureCharge
          n r sourceMesh kernelMesh M B A W H deviation tau sectionEpsilon
            cosineEpsilon sineEpsilon := by
  have hnode (q : ℝ × ℝ) (hq : q ∈ compactifiedChordEndpointGrid N) :
      ((initializationProbabilitySpace n r :
          Measure (InitializationCoordinate n r → ℝ)).map
        (nonAmplitudeEnvironmentTuple n r))
        (frozenHiddenTaylorConditionalCosineKernelAdaptedAnalysisGramCompactifiedDetEvent
          (n := n) (r := r) (M := M) q.1 q.2 (d / (2 * 3 ^ 5))
            trigonometricFiveTests)ᶜ ≤
        frozenHiddenTaylorAdaptedChordGridNodeFailureCharge
          n r sourceMesh kernelMesh M B A W H deviation tau sectionEpsilon
            cosineEpsilon sineEpsilon := by
    have hqx := mem_Icc_of_mem_compactifiedChordSourceGrid hN
      (Finset.mem_product.mp hq).1
    have hqy := mem_Icc_of_mem_compactifiedChordSourceGrid hN
      (Finset.mem_product.mp hq).2
    have hreference := hdet (⟨q.1, hqx⟩, ⟨q.2, hqy⟩)
    simpa only [frozenHiddenTaylorAdaptedChordGridNodeFailureCharge] using
      measure_map_generalWidthActualSectionAdaptedGramCompactifiedDetEvent_compl_le
        hn M B A W H deviation tau q.1 q.2 sectionEpsilon cosineEpsilon sineEpsilon d
        hsourceMesh hsectionEpsilon hsineEpsilon hcenter hsmall hreference hbudget
  have hgrid :=
    measure_map_frozenHiddenTaylorConditionalCosineKernelAdaptedChordGridDetEvent_compl_le
      n r M N (d / (2 * 3 ^ 5))
        (fun _ ↦ frozenHiddenTaylorAdaptedChordGridNodeFailureCharge
          n r sourceMesh kernelMesh M B A W H deviation tau sectionEpsilon
            cosineEpsilon sineEpsilon)
        hnode
  simpa only [Finset.sum_const, card_compactifiedChordEndpointGrid hN,
    nsmul_eq_mul] using hgrid

end

end MMNNTrain
