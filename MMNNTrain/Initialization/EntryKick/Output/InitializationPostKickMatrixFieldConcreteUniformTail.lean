import MMNNTrain.Initialization.EntryKick.Output.InitializationPostKickMatrixFieldUniformBallPositiveVarianceTail
import MMNNTrain.Initialization.EntryKick.Output.InitializationPostKickMatrixFieldEnvironmentVarianceCap

/-!
# Uniform matrix-field tail on the manuscript row-good event

The positive variance cap is supplied by the literal directional fourth-moment
event.  This removes the abstract variance hypothesis from the uniform-ball
tail, including at grid nodes whose exact variance is zero.
-/

namespace MMNNTrain

open MeasureTheory Set
open scoped ENNReal

noncomputable section

/-- The initialized matrix field on a whole hidden-value ball is controlled
by the concrete row-good failure, amplitude-shell failure, and one Gaussian
finite-grid charge. -/
theorem initializationPostKickMatrixFieldBallBadEvent_measure_le_rowGood
    (n r : ℕ) (hn : n ≠ 0) (hr : r ≠ 0)
    (R B T H : ℝ) (hR : 0 ≤ R) (hB : 0 ≤ B)
    (hT : 0 ≤ T) (hH : 0 < H) :
    (initializationProbabilitySpace n r :
      Measure (InitializationCoordinate n r → ℝ))
        (initializationPostKickMatrixFieldBallBadEvent n r R T H) ≤
      ((initializationProbabilitySpace n r :
        Measure (InitializationCoordinate n r → ℝ)).map
          (nonAmplitudeEnvironmentTuple n r))
            (outerRowFourthEnvironmentGoodEvent n r)ᶜ +
      (initializationProbabilitySpace n r :
        Measure (InitializationCoordinate n r → ℝ))
          (initializationStandardizedOutputAmplitudeEnergyShellEvent n r B)ᶜ +
      (((initializationProbabilitySpace n r :
        Measure (InitializationCoordinate n r → ℝ)).map
          (nonAmplitudeEnvironmentTuple n r))
            (outerRowFourthEnvironmentGoodEvent n r)ᶜ +
        ENNReal.ofReal
          (((hiddenSiteBallGridResolution r R
            (postKickMatrixFieldFineMesh n (B ^ 2) H) + 1) ^ r *
              Fintype.card (fineUnitSphereGridIndex r
                (postKickMatrixFieldFineMesh n (B ^ 2) H)) : ℕ) *
              (2 * Real.exp (-T ^ 2 /
                (2 * (postKickMatrixFieldManuscriptVariance r : ℝ)))))) := by
  apply initializationPostKickMatrixFieldBallBadEvent_measure_le_of_variance_cap
    n r hn R B T H hR hB hT hH
    (outerRowFourthEnvironmentGoodEvent n r)
    (measurableSet_outerRowFourthEnvironmentGoodEvent n r)
  · intro e he k
    exact he.1 k
  · exact postKickMatrixFieldManuscriptVariance_pos hr
  · intro e he s v
    exact postKickMatrixEnvironment_variance_le_manuscript hn hr e he _ _
      (fineUnitSphereGridFunction_unit v)

#print axioms initializationPostKickMatrixFieldBallBadEvent_measure_le_rowGood

end

end MMNNTrain
