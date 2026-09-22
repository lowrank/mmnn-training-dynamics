import MMNNTrain.InitializationFrozenResidualCompactifiedChordDeterminantGoodEnvironment
import MMNNTrain.InitializationFrozenHiddenTaylorFiberGaussianChordReferenceTail

/-!
The raw initialization good event whose image under the non-amplitude
projection lies in the literal compactified frozen-Gram determinant event.
-/

namespace MMNNTrain

open MeasureTheory ProbabilityTheory Set

noncomputable section

/-- The deterministic limiting compactified section supplies the five weighted
tests used by the centered covariance event. -/
def limitingCompactifiedChordWeightedFiveTests (x y : ℝ) :
    Fin 5 → Lp ℝ 2 normalizedIntervalMeasure := fun i ↦
  weightedTrigonometricFiveTestL2
    (uniformSineFeatureCompactDensityExtension
      (uniformSineFeatureLimitCompactifiedChordCompactSection x y))
    (continuous_uniformSineFeatureCompactDensityExtension
      (uniformSineFeatureLimitCompactifiedChordCompactSection x y)) i

/-- The four initialization events needed for the literal determinant floor:
unit frequencies, source-uniform section concentration, centered weighted
covariance concentration, and the frozen-kernel reference comparison. -/
def initializationFrozenResidualCompactifiedChordDeterminantGoodEvent
    (n r M sourceMesh kernelMesh : ℕ) (B A W H x y sectionEpsilon
      centeredEpsilon deviation tau : ℝ) :
    Set (InitializationCoordinate n r → ℝ) :=
  allInnerFrequencyUnitEvent n r ∩
    (initializationCompactifiedChordSourceUniformTailEvent
      n r sourceMesh x y sectionEpsilon)ᶜ ∩
    initializationFrozenHiddenTaylorSineCosineCenteredCovarianceMatrixGoodEvent M
      (limitingCompactifiedChordWeightedFiveTests x y) centeredEpsilon ∩
    initializationFrozenHiddenTaylorGaussianChordReferenceGoodEvent
      n r kernelMesh B A W H deviation tau

private theorem initializationFrozenHiddenTaylorGaussianChordUniformError_nonneg'
    {n r M : ℕ} {H : ℝ} (hcenter : 1 ≤ ((n : ℝ) + 1) * H) :
    0 ≤ initializationFrozenHiddenTaylorGaussianChordUniformError n r M H := by
  have hH : 0 ≤ H := by
    have hn : 0 < (n : ℝ) + 1 := by positivity
    nlinarith
  unfold initializationFrozenHiddenTaylorGaussianChordUniformError
    initializationFrozenHiddenTaylorUniformRemainder
  positivity

/-- The raw joint event is contained in the pullback of the exact determinant
event required by the conditional-amplitude five-Gram tail. -/
theorem initializationFrozenResidualCompactifiedChordDeterminantGoodEvent_subset_preimage
    {n r M sourceMesh kernelMesh : ℕ} (hn : n ≠ 0)
    (B A W H x y : ℝ)
    {sectionEpsilon centeredEpsilon deviation tau rho d : ℝ}
    (hcenter : 1 ≤ ((n : ℝ) + 1) * H)
    (hsectionError : 0 ≤ sectionEpsilon + 4 / (sourceMesh : ℝ))
    (hdeviation : 0 ≤ deviation) (htau : 0 ≤ tau)
    (hsmall : initializationFrozenHiddenTaylorGaussianChordUniformError n r M H ≤ 1)
    (hrho : 0 ≤ rho)
    (hbudget : 8 * (sectionEpsilon + 4 / (sourceMesh : ℝ)) +
      (centeredEpsilon + 4 *
        (initializationFrozenHiddenTaylorGaussianChordUniformError n r M H +
          (deviation +
            initializationOuterFeatureMatrixFiberGaussianChordReferenceAbsTailMeshExcess
              n r kernelMesh tau))) ≤ rho)
    (hdet : d ≤ Matrix.det
      (initializationGaussianChordReferenceWeightedFiveTestMatrix n r
        (uniformSineFeatureLimitCompactifiedChordCompactSection x y))) :
    initializationFrozenResidualCompactifiedChordDeterminantGoodEvent
        n r M sourceMesh kernelMesh B A W H x y sectionEpsilon centeredEpsilon deviation tau ⊆
      (nonAmplitudeEnvironmentTuple n r) ⁻¹'
        frozenResidualFiveRowGramDeterminantEvent n r M x y
          (d - 600 * rho * (2 + rho) ^ 4) := by
  intro z hz
  change z ∈ allInnerFrequencyUnitEvent n r ∩
      (initializationCompactifiedChordSourceUniformTailEvent
        n r sourceMesh x y sectionEpsilon)ᶜ ∩
      initializationFrozenHiddenTaylorSineCosineCenteredCovarianceMatrixGoodEvent M
        (limitingCompactifiedChordWeightedFiveTests x y) centeredEpsilon ∩
      (initializationFullEntryFactorialCauchyHiddenGoodEvent n r B A W H ∩
        (initializationOuterFeatureMatrixFiberGaussianChordReferenceAbsTailCompactifiedEvent
          n r kernelMesh deviation tau)ᶜ) at hz
  obtain ⟨hzABC, hjoint⟩ := hz
  obtain ⟨hzAB, hcentered⟩ := hzABC
  obtain ⟨hfrequency, hsection⟩ := hzAB
  obtain ⟨hfactorial, htail⟩ := hjoint
  have hfrequency' : nonAmplitudeEnvironmentTuple n r z ∈
      nonAmplitudeEnvironmentInnerFrequencyUnitEvent n r :=
    (mem_nonAmplitudeEnvironmentInnerFrequencyUnitEvent_iff z).mpr hfrequency
  have hkernelError : 0 ≤
      initializationFrozenHiddenTaylorGaussianChordUniformError n r M H +
        (deviation +
          initializationOuterFeatureMatrixFiberGaussianChordReferenceAbsTailMeshExcess
            n r kernelMesh tau) := by
    apply add_nonneg (initializationFrozenHiddenTaylorGaussianChordUniformError_nonneg' hcenter)
    apply add_nonneg hdeviation
    unfold initializationOuterFeatureMatrixFiberGaussianChordReferenceAbsTailMeshExcess
    positivity
  have hkernel :=
    abs_frozenHiddenTaylorGaussianChordKernel_sub_reference_le_of_mem_and_not_mem_tail
      B A W H hcenter hfactorial M hsmall htail
  exact frozenResidualFiveRowGram_compactifiedChord_det_lower_of_goodEnvironment
    (N := sourceMesh) hn x y hsectionError hkernelError hrho hbudget z hfrequency'
    hsection hcentered hkernel hdet

end

end MMNNTrain
