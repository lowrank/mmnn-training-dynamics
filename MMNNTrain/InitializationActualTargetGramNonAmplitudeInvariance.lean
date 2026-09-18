import MMNNTrain.InitializationActualTargetGramCovariance
import MMNNTrain.InitializationOuterFeatureMatrixFiberTargetBasisTestReferenceDeterminantTail

/-!
The literal initialized two-target Gram is independent of the output-amplitude
coordinates.  This lets its existing determinant event feed statements whose
natural parameters are the canonical non-amplitude lift.
-/

namespace MMNNTrain

open MeasureTheory Set

noncomputable section

namespace RealTrigPolynomial

/-- The literal initialized target-test Gram factors through the complementary
non-amplitude environment. -/
theorem actualTargetGram_eq_nonAmplitudeLift
    (target : RealTrigPolynomial) {n r : ℕ} (z : InitializationCoordinate n r → ℝ) :
    target.initializationOuterFeatureMatrixFiberTargetBasisTestActualGramMatrix n r
        (nonAmplitudeEnvironmentLift n r (nonAmplitudeEnvironmentTuple n r z)) =
      target.initializationOuterFeatureMatrixFiberTargetBasisTestActualGramMatrix n r z := by
  ext i j
  rw [target.actualTargetGram_apply_eq_sourceOutputCovariance
      (nonAmplitudeEnvironmentLift n r (nonAmplitudeEnvironmentTuple n r z)) i j,
    target.actualTargetGram_apply_eq_sourceOutputCovariance z i j,
    nonAmplitudeEnvironmentTuple_nonAmplitudeEnvironmentLift]

/-- Membership in the raw target-Gram determinant event is equivalently a
determinant lower bound at the canonical non-amplitude lift. -/
theorem mem_targetBasisTestReferenceDetLowerEvent_iff_nonAmplitudeActualGram_det
    (target : RealTrigPolynomial) {n r : ℕ} {d : ℝ}
    (z : InitializationCoordinate n r → ℝ) :
    z ∈ initializationOuterFeatureMatrixFiberTargetBasisTestReferenceDetLowerEvent target n r d ↔
      d ≤ (target.initializationOuterFeatureMatrixFiberTargetBasisTestActualGramMatrix n r
        (nonAmplitudeEnvironmentLift n r (nonAmplitudeEnvironmentTuple n r z))).det := by
  change d ≤
      (target.initializationOuterFeatureMatrixFiberTargetBasisTestActualGramMatrix n r z).det ↔ _
  rw [target.actualTargetGram_eq_nonAmplitudeLift z]

/-- A raw target-Gram determinant event supplies the canonical-lift bound used
by the strict frozen-high first-kick transport. -/
theorem targetBasisTestReferenceDetLowerEvent_nonAmplitudeActualGram_det_le
    (target : RealTrigPolynomial) {n r : ℕ} {d : ℝ}
    (z : InitializationCoordinate n r → ℝ)
    (hz : z ∈ initializationOuterFeatureMatrixFiberTargetBasisTestReferenceDetLowerEvent
      target n r d) :
    d ≤ (target.initializationOuterFeatureMatrixFiberTargetBasisTestActualGramMatrix n r
      (nonAmplitudeEnvironmentLift n r (nonAmplitudeEnvironmentTuple n r z))).det :=
  (target.mem_targetBasisTestReferenceDetLowerEvent_iff_nonAmplitudeActualGram_det z).mp hz

end RealTrigPolynomial

end

end MMNNTrain
