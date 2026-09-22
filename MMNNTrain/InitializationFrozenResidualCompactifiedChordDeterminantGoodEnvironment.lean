import MMNNTrain.InitializationFrozenResidualFiveRowGramFiniteReferenceComparison
import MMNNTrain.InitializationFrozenResidualFiveRowGramFiniteReferenceDeterminantTransfer
import MMNNTrain.InitializationFrozenResidualWeightedCovarianceReferenceComparison
import MMNNTrain.InitializationUniformFixedBlockCompactifiedChordSectionApproximation
import MMNNTrain.InitializationNonAmplitudeFrequencySupport

/-!
Deterministic assembly of the three stochastic approximation inputs into the
literal compactified frozen-residual five-Gram determinant floor.
-/

namespace MMNNTrain

open Set

noncomputable section

set_option maxHeartbeats 200000
/-- Uniform section concentration, centered covariance concentration, and the
common-environment kernel comparison jointly transfer a finite weighted
reference determinant floor to the literal frozen residual row Gram. -/
theorem frozenResidualFiveRowGram_compactifiedChord_det_lower_of_goodEnvironment
    {n r M N : ℕ} (hn : n ≠ 0) (x y : ℝ)
    {sectionEpsilon centeredEpsilon kernelEpsilon rho d : ℝ}
    (hsectionError : 0 ≤ sectionEpsilon + 4 / (N : ℝ))
    (hkernelError : 0 ≤ kernelEpsilon)
    (hrho : 0 ≤ rho)
    (hbudget : 8 * (sectionEpsilon + 4 / (N : ℝ)) +
      (centeredEpsilon + 4 * kernelEpsilon) ≤ rho)
    (z : InitializationCoordinate n r → ℝ)
    (hfrequency : nonAmplitudeEnvironmentTuple n r z ∈
      nonAmplitudeEnvironmentInnerFrequencyUnitEvent n r)
    (hsection : z ∉
      initializationCompactifiedChordSourceUniformTailEvent n r N x y sectionEpsilon)
    (hcentered : z ∈
      initializationFrozenHiddenTaylorSineCosineCenteredCovarianceMatrixGoodEvent M
        (fun i ↦ weightedTrigonometricFiveTestL2
          (uniformSineFeatureCompactDensityExtension
            (uniformSineFeatureLimitCompactifiedChordCompactSection x y))
          (continuous_uniformSineFeatureCompactDensityExtension
            (uniformSineFeatureLimitCompactifiedChordCompactSection x y)) i) centeredEpsilon)
    (hkernel : ∀ s ∈ Set.Icc (-1 : ℝ) 1, ∀ t ∈ Set.Icc (-1 : ℝ) 1,
      |outerFeatureMatrixFiberFrozenHiddenTaylorGaussianChordKernel M
          (outerFeatureMatrixEnvironmentTuple n r z) s t -
        initializationOuterFeatureMatrixFiberGaussianChordReferenceKernel n r s t| ≤
          kernelEpsilon)
    (hdet : d ≤
      Matrix.det (initializationGaussianChordReferenceWeightedFiveTestMatrix n r
        (uniformSineFeatureLimitCompactifiedChordCompactSection x y))) :
    d - 600 * rho * (2 + rho) ^ 4 ≤
      Matrix.det (frozenResidualFiveRowGram (M := M)
        (nonAmplitudeEnvironmentTuple n r z)
        (nonAmplitudeEnvironmentCompactifiedChordSection n r x y
          (nonAmplitudeEnvironmentTuple n r z))
        (continuous_nonAmplitudeEnvironmentCompactifiedChordSection n r x y
          (nonAmplitudeEnvironmentTuple n r z))) := by
  let w := uniformSineFeatureLimitCompactifiedChordCompactSection x y
  let v := nonAmplitudeEnvironmentCompactifiedChordSection n r x y
    (nonAmplitudeEnvironmentTuple n r z)
  let hv := continuous_nonAmplitudeEnvironmentCompactifiedChordSection n r x y
    (nonAmplitudeEnvironmentTuple n r z)
  let sectionError := sectionEpsilon + 4 / (N : ℝ)
  let covarianceError := centeredEpsilon + 4 * kernelEpsilon
  have hw : ‖w‖ ≤ 1 :=
    norm_uniformSineFeatureLimitCompactifiedChordCompactSection_le_one x y
  have hcentered' : z ∈
      initializationFrozenHiddenTaylorSineCosineCenteredCovarianceMatrixGoodEvent M
        (fun i ↦ weightedTrigonometricFiveTestL2
          (uniformSineFeatureCompactDensityExtension w)
          (continuous_uniformSineFeatureCompactDensityExtension w) i) centeredEpsilon := by
    simpa only [w] using hcentered
  have hvunit : ∀ s ∈ Set.Icc (-1 : ℝ) 1, |v s| ≤ 1 := by
    intro s hs
    exact abs_nonAmplitudeEnvironmentCompactifiedChordSection_le_one_of_mem
      hn (nonAmplitudeEnvironmentTuple n r z) hfrequency x y s
  have hclose : ∀ s ∈ Set.Icc (-1 : ℝ) 1,
      |v s - uniformSineFeatureCompactDensityExtension w s| ≤ sectionError := by
    intro s hs
    rw [uniformSineFeatureCompactDensityExtension_of_mem w s hs]
    rw [uniformSineFeatureLimitCompactifiedChordCompactSection_apply]
    exact abs_nonAmplitudeEnvironmentCompactifiedChordSection_sub_limit_le_of_not_mem
      x y sectionEpsilon z hsection s hs
  have hcovariance : ∀ i j : Fin 5,
      |inner ℝ
          (frozenHiddenTaylorConditionalSineCovariance n r M
            (nonAmplitudeEnvironmentTuple n r z)
            (weightedTrigonometricFiveTestL2
              (uniformSineFeatureCompactDensityExtension w)
              (continuous_uniformSineFeatureCompactDensityExtension w) i))
          (weightedTrigonometricFiveTestL2
            (uniformSineFeatureCompactDensityExtension w)
            (continuous_uniformSineFeatureCompactDensityExtension w) j) -
        initializationGaussianChordReferenceWeightedFiveTestMatrix n r w i j| ≤
          covarianceError := by
    intro i j
    exact abs_frozenHiddenTaylorConditionalSineCovariance_weighted_sub_reference_le_of_mem
      (n := n) (r := r) (M := M) hn w hw hkernelError hcentered' hkernel i j
  have hentries : ∀ i j,
      |frozenResidualFiveRowGram (M := M) (nonAmplitudeEnvironmentTuple n r z)
          v hv i j - initializationGaussianChordReferenceWeightedFiveTestMatrix n r w i j| ≤
        rho := by
    intro i j
    exact (abs_frozenResidualFiveRowGram_sub_finiteReference_le
      (M := M) (nRef := n) (rRef := r) hn
      (nonAmplitudeEnvironmentTuple n r z) v hv w hvunit hw hsectionError
      hclose i j (hcovariance i j)).trans (by
        simpa only [sectionError, covarianceError] using hbudget)
  let A := initializationGaussianChordReferenceWeightedFiveTestMatrix n r w
  let B := frozenResidualFiveRowGram (M := M) (nonAmplitudeEnvironmentTuple n r z) v hv
  have hA : ∀ i j, |A i j| ≤ 2 + rho := by
    intro i j
    exact (abs_initializationGaussianChordReferenceWeightedFiveTestMatrix_le_two
      n r w hw i j).trans (by linarith)
  have hB : ∀ i j, |B i j| ≤ 2 + rho := by
    intro i j
    calc
      |B i j| = |(B i j - A i j) + A i j| := by ring_nf
      _ ≤ |B i j - A i j| + |A i j| := abs_add_le _ _
      _ ≤ rho + 2 := by
        gcongr
        · simpa only [A, B] using hentries i j
        · exact abs_initializationGaussianChordReferenceWeightedFiveTestMatrix_le_two
            n r w hw i j
      _ = 2 + rho := by ring
  change d - 600 * rho * (2 + rho) ^ 4 ≤ Matrix.det B
  exact det_lower_of_entrywise_abs_le A B (by linarith) hrho hA hB
    (fun i j ↦ by simpa only [A, B] using hentries i j)
    (by simpa only [A, w] using hdet)

end

end MMNNTrain
