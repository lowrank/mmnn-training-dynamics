import MMNNTrain.Initialization.Fields.Score.InitializationPointScoreFiniteGridLowerCertificate
import MMNNTrain.Initialization.Covariance.InitializationOuterFeatureMatrixReassembly

/-!
# Exposed-environment reduction for the literal point kernel

Although the initialized fixed-parameter record contains outer rows, the
point kernel itself depends only on inner frequency and phase. Thus its test
function can be chosen from the common environment before resampling the
outer feature rows.
-/

namespace MMNNTrain

noncomputable section

/-- A canonical fixed block for the point kernel obtained by setting the
unexposed outer rows to zero. -/
def pointKernelExposedFixed {n r : ℕ}
    (e : (Finset.univ \ initializationOuterFeatureCoordinates n r :
      Finset (InitializationCoordinate n r)) → ℝ) : FixedParameters n r :=
  (decodeInitialization
    (outerFeatureMatrixReassembly n r e (fun _ ↦ (0, fun _ ↦ 0)))).1

/-- Resampling the outer feature rows leaves the point kernel unchanged. -/
theorem innerKernel_decoded_eq_pointKernelExposedFixed
    {n r : ℕ} (z : InitializationCoordinate n r → ℝ) (x y : ℝ) :
    innerKernel (decodeInitialization z).1 x y =
      innerKernel (pointKernelExposedFixed (outerFeatureMatrixEnvironmentTuple n r z)) x y := by
  unfold innerKernel innerKernelNumerator innerFeature pointKernelExposedFixed
  simp only [decodeInitialization_innerFrequency, decodeInitialization_innerPhase]
  congr 1

/-- The exact random-fixed point score uses an exposed-environment test
function, despite the larger fixed-parameter record. -/
theorem initialHiddenKickPointScore_decoded_eq_exposedFixed
    {n r : ℕ} (z : InitializationCoordinate n r → ℝ)
    (target : ℝ → ℝ) (x : ℝ) (i : Fin r) :
    initialHiddenKickPointScore (nonAmplitudeEnvironmentTuple n r z) target
        (initializationOutputAmplitudeVector n r z) (decodeInitialization z).1 x i =
      initialHiddenKickPointScore (nonAmplitudeEnvironmentTuple n r z) target
        (initializationOutputAmplitudeVector n r z)
        (pointKernelExposedFixed (outerFeatureMatrixEnvironmentTuple n r z)) x i := by
  unfold initialHiddenKickPointScore
  congr 1

#print axioms initialHiddenKickPointScore_decoded_eq_exposedFixed

end

end MMNNTrain
