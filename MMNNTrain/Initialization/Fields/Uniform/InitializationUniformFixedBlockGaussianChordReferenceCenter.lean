import MMNNTrain.Initialization.Fields.Uniform.InitializationUniformFixedBlockGaussianChordProfileRadiusEnvelope
import MMNNTrain.Initialization.Fields.Uniform.InitializationUniformFixedBlockGaussianChordProfileMean

/-!
Deterministic centering of the Gaussian-chord population reference.

The profile Hoeffding interval controls not only a random profile but also
the expectation defining the reference kernel.  This file records the direct
comparison with the profile factor at the exact finite mean, avoiding the
obsolete reference-centred high-tail route.
-/

namespace MMNNTrain

open MeasureTheory Set

noncomputable section

/-- The deterministic Gaussian-chord reference differs from the profile
factor at its literal finite center by at most the existing profile radius. -/
theorem abs_initializationOuterFeatureMatrixFiberGaussianChordReferenceKernel_sub_profileMean_le
    {n r : ℕ} (k : Fin n) (x y epsilon : ℝ) (hepsilon : 0 ≤ epsilon) :
    |initializationOuterFeatureMatrixFiberGaussianChordReferenceKernel n r x y -
        initializationUniformFixedBlockGaussianChordProfileFactor n r
          (initializationUniformFixedBlockHiddenChordProfileMean n r x y)| ≤
      initializationUniformFixedBlockGaussianChordProfileReferenceTailRadius n r x y epsilon := by
  let m := initializationUniformFixedBlockHiddenChordProfileMean n r x y
  let L := initializationUniformFixedBlockGaussianChordProfileFactor n r (m + epsilon)
  let U := initializationUniformFixedBlockGaussianChordProfileFactor n r (m - epsilon)
  let c := 2 * Real.exp (-epsilon ^ 2 / (2 * ∑ _j ∈ (Finset.univ : Finset (Fin n)),
    boundedIntervalSubgaussianVariance 0 4))
  let D := U - L + (1 / 2) * c
  have hL : L ≤ initializationUniformFixedBlockGaussianChordProfileFactor n r m := by
    dsimp only [L]
    apply initializationUniformFixedBlockGaussianChordProfileFactor_antitone n r
    linarith
  have hU : initializationUniformFixedBlockGaussianChordProfileFactor n r m ≤ U := by
    dsimp only [U]
    apply initializationUniformFixedBlockGaussianChordProfileFactor_antitone n r
    linarith
  have href : initializationOuterFeatureMatrixFiberGaussianChordReferenceKernel n r x y ∈
      Set.Icc (L - (1 / 2) * c) (U + (1 / 2) * c) := by
    simpa only [m, L, U, c] using
      initializationOuterFeatureMatrixFiberGaussianChordReferenceKernel_mem_Icc_profileHoeffding
        k x y epsilon hepsilon
  change |initializationOuterFeatureMatrixFiberGaussianChordReferenceKernel n r x y -
      initializationUniformFixedBlockGaussianChordProfileFactor n r m| ≤ D
  apply abs_le.mpr
  constructor
  · dsimp only [D]
    nlinarith [hL, hU, href.1]
  · dsimp only [D]
    nlinarith [hL, hU, href.2]

end

end MMNNTrain
