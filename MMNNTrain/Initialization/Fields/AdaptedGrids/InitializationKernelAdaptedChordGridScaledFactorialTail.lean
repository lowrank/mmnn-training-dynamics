import MMNNTrain.Initialization.Fields.FrozenTaylor.InitializationFrozenHiddenTaylorScaledFactorialActualSectionDeterminantTail
import MMNNTrain.Initialization.Fields.AdaptedGrids.InitializationKernelAdaptedChordGramGridEvent

/-!
# Calibrated actual-section adapted determinant tail on the endpoint grid

The fixed-node determinant estimate is uniform in the endpoint pair once the
finite reference determinant has a compact-chart floor. The grid therefore
costs exactly its finite cardinality times the calibrated node charge.
-/

namespace MMNNTrain

open MeasureTheory Set
open scoped ENNReal

noncomputable section

/-- Endpoint-independent calibrated failure charge for one adapted
determinant node. -/
def scaledFactorialAdaptedChordGridNodeFailureCharge
    (n r sourceMesh kernelMesh : ℕ)
    (B A W H q delta eta tau sectionEpsilon cosineEpsilon sineEpsilon : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (((sourceMesh + 1 : ℕ) : ℝ) *
    (2 * Real.exp (-((n : ℝ) * sectionEpsilon) ^ 2 /
      (2 * ∑ _j ∈ (Finset.univ : Finset (Fin n)),
        boundedIntervalSubgaussianVariance (-1) 1)))) +
  ((ENNReal.ofReal (fullEntryGaussianFailureBudget n r B A W H + q / 8) +
    ENNReal.ofReal
      (((kernelMesh + 1 : ℕ) : ℝ) ^ 2 *
          initializationOuterFeatureMatrixFiberGaussianChordRelativeBandReferenceTailRankCharge
            n r delta eta +
        2 * (r : ℝ) * (n : ℝ) * Real.exp (-(3 * tau / 2))) +
    ENNReal.ofReal (20 / ((n : ℝ) * cosineEpsilon ^ 2))) +
  ENNReal.ofReal (∑ _ij : Fin 5 × Fin 5,
    4 * Real.exp (-(2 * sineEpsilon) ^ 2 /
      (2 * ∑ _k : Fin n,
        boundedIntervalSubgaussianVariance 0 ((n : ℝ)⁻¹ * (2 * 1) ^ 2)))))

/-- The calibrated actual-section determinant tail on the finite endpoint
grid, with exact grid factor `(N+1)^2`. -/
theorem measure_map_scaledFactorialAdaptedChordGridDetEvent_compl_le
    {n r sourceMesh kernelMesh M N : ℕ} (k : Fin n)
    (hn : n ≠ 0) (hr : r ≠ 0) (hN : 0 < N) (hkernelMesh : 0 < kernelMesh)
    (B A W H delta eta tau sectionEpsilon cosineEpsilon sineEpsilon d : ℝ)
    {q : ℝ} (hq : 0 < q) (hq_le_one : q ≤ 1)
    (hsourceMesh : 0 < sourceMesh) (hsectionEpsilon : 0 ≤ sectionEpsilon)
    (hsineEpsilon : 0 ≤ sineEpsilon) (hcosineEpsilon : 0 < cosineEpsilon)
    (hB : 0 ≤ B) (hA : 0 ≤ A) (hW : 0 ≤ W) (hH : 0 ≤ H)
    (hdelta : 0 ≤ delta) (hdelta_lt_one : delta < 1)
    (hdelta_rank : 2 / (9 * (r : ℝ) + 2) ≤ delta)
    (heta : 0 ≤ eta) (htau : 0 ≤ tau)
    (hcenter : 1 ≤ ((n : ℝ) + 1) * H)
    (hsmall : initializationFrozenHiddenTaylorScaledGaussianChordUniformError
      n r M H (factorialCauchyAllOrderCalibrationAmplitude r (q / 8)) ≤ 1)
    (hdet : ∀ xy : Set.Icc (-1 : ℝ) 1 × Set.Icc (-1 : ℝ) 1,
      d ≤ (initializationGaussianChordReferenceTripleKernelFiveTestMatrixGeneral n r
        (uniformSineFeatureLimitCompactifiedChordCompactSection xy.1 xy.2)).det)
    (hbudget :
      let L := factorialCauchyAllOrderCalibrationAmplitude r (q / 8)
      let deviation :=
        initializationOuterFeatureMatrixFiberGaussianChordRelativeBandProfileMeshDeviation
          n delta eta
      let rho :=
        2 * (sectionEpsilon + 4 / (sourceMesh : ℝ)) / 3 +
          (2 * (cosineEpsilon + 2 *
              (initializationFrozenHiddenTaylorScaledGaussianChordUniformError n r M H L +
                (deviation +
                  initializationOuterFeatureMatrixFiberGaussianChordReferenceAbsTailMeshExcess
                    n r kernelMesh tau))) +
            (sineEpsilon +
              (initializationFrozenHiddenTaylorScaledGaussianChordUniformError n r M H L +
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
        scaledFactorialAdaptedChordGridNodeFailureCharge
          n r sourceMesh kernelMesh B A W H q delta eta tau sectionEpsilon
            cosineEpsilon sineEpsilon := by
  have hnode (p : ℝ × ℝ) (hp : p ∈ compactifiedChordEndpointGrid N) :
      ((initializationProbabilitySpace n r :
          Measure (InitializationCoordinate n r → ℝ)).map
        (nonAmplitudeEnvironmentTuple n r))
        (frozenHiddenTaylorConditionalCosineKernelAdaptedAnalysisGramCompactifiedDetEvent
          (n := n) (r := r) (M := M) p.1 p.2 (d / (2 * 3 ^ 5))
            trigonometricFiveTests)ᶜ ≤
        scaledFactorialAdaptedChordGridNodeFailureCharge
          n r sourceMesh kernelMesh B A W H q delta eta tau sectionEpsilon
            cosineEpsilon sineEpsilon := by
    have hpx := mem_Icc_of_mem_compactifiedChordSourceGrid hN
      (Finset.mem_product.mp hp).1
    have hpy := mem_Icc_of_mem_compactifiedChordSourceGrid hN
      (Finset.mem_product.mp hp).2
    have hreference := hdet (⟨p.1, hpx⟩, ⟨p.2, hpy⟩)
    simpa only [scaledFactorialAdaptedChordGridNodeFailureCharge] using
      measure_map_scaledFactorialActualSectionDetEvent_compl_le_relativeBand
        k hn hr hkernelMesh M B A W H delta eta tau p.1 p.2
          sectionEpsilon cosineEpsilon sineEpsilon d hq hq_le_one
          hsourceMesh hsectionEpsilon hsineEpsilon hcosineEpsilon
          hB hA hW hH hdelta hdelta_lt_one hdelta_rank heta htau
          hcenter hsmall hreference hbudget
  have hgrid :=
    measure_map_frozenHiddenTaylorConditionalCosineKernelAdaptedChordGridDetEvent_compl_le
      n r M N (d / (2 * 3 ^ 5))
        (fun _ ↦ scaledFactorialAdaptedChordGridNodeFailureCharge
          n r sourceMesh kernelMesh B A W H q delta eta tau sectionEpsilon
            cosineEpsilon sineEpsilon)
        hnode
  simpa only [Finset.sum_const, card_compactifiedChordEndpointGrid hN,
    nsmul_eq_mul] using hgrid

end

end MMNNTrain
