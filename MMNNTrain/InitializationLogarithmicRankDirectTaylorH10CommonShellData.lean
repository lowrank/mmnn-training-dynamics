import MMNNTrain.InitializationLogarithmicRankDirectTaylorH10SourceShellCalibration
import MMNNTrain.InitializationLogarithmicRankTargetThreshold

/-!
The positive-energy direct-Taylor H10 route has two independent finite
probability inputs: the source five-row high-shell calibration and the
two-target reference determinant tail.  This module records that they hold
at the same manuscript logarithmic rank and under one requested tail power.

The common package does not include the Cauchy/H10 scale or the continuous
residual-shell small-ball probability.
-/

namespace MMNNTrain

open Filter MeasureTheory

noncomputable section

namespace RealTrigPolynomial

/-- The retained target determinant threshold and its inverse-logarithmic
complement tail at one width. -/
def directTaylorH10TargetDeterminantTailData
    (target : RealTrigPolynomial) (R D targetFloor targetTolerance : ℝ) (n : ℕ) : Prop :=
  let r := logarithmicHiddenRank R n
  0 < targetFloor - finiteTwoDeterminantEntrywiseLoss
      (initializationOuterFeatureMatrixFiberTargetBasisTestPopulationReference target n r)
      targetTolerance ∧
    (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).real
      (initializationOuterFeatureMatrixFiberTargetBasisTestReferenceDetLowerEvent target n r
        (targetFloor - finiteTwoDeterminantEntrywiseLoss
          (initializationOuterFeatureMatrixFiberTargetBasisTestPopulationReference target n r)
          targetTolerance))ᶜ < logarithmicTailTolerance n D

/-- For a target with positive centered energy, the exact source high-shell
calibration and target reference-determinant tail coexist at one logarithmic
hidden rank. -/
theorem exists_eventually_directTaylorH10CommonShellData_logarithmicRank
    (target : RealTrigPolynomial) {R D : ℝ} (hR : 2 ≤ R)
    (henergy : 0 < target.centeredTargetL2Energy) (hD : 0 ≤ D) :
    ∃ sourceFloor sourceDelta sourceRho sourceSigma targetFloor targetTolerance : ℝ,
      0 < sourceFloor ∧ 0 < sourceDelta ∧ sourceDelta < 1 ∧ 0 < sourceRho ∧
        0 < sourceSigma ∧ 0 < targetFloor ∧ 0 < targetTolerance ∧
        ∀ᶠ n : ℕ in atTop,
          directTaylorH10SourceShellCalibrationData
            R D sourceFloor sourceDelta sourceRho sourceSigma n ∧
          directTaylorH10TargetDeterminantTailData
            target R D targetFloor targetTolerance n := by
  obtain ⟨sourceFloor, sourceDelta, sourceRho, sourceSigma, hsourceFloor,
    hsourceDelta, hsourceDelta_lt_one, hsourceRho, hsourceSigma, hsource⟩ :=
    exists_pos_eventually_directTaylorH10SourceShellCalibration_logarithmicRank hR hD
  obtain ⟨targetFloor, targetTolerance, targetDelta, targetSigma, htargetFloor,
    htargetTolerance, htargetDelta, htargetDelta_lt_one, htargetSigma, htarget⟩ :=
    exists_pos_eventually_targetReferenceDetLowerTail_logarithmicRank_posThreshold
      target hR henergy hD
  refine ⟨sourceFloor, sourceDelta, sourceRho, sourceSigma, targetFloor, targetTolerance,
    hsourceFloor, hsourceDelta, hsourceDelta_lt_one, hsourceRho, hsourceSigma,
    htargetFloor, htargetTolerance, ?_⟩
  filter_upwards [hsource, htarget] with n hsource htarget
  constructor
  · simpa only [directTaylorH10SourceShellCalibrationData] using hsource
  · simpa only [directTaylorH10TargetDeterminantTailData] using htarget

end RealTrigPolynomial

end

end MMNNTrain
