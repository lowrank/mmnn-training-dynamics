import MMNNTrain.InitializationLogarithmicRankSourceFiveExplicitTail
import MMNNTrain.InitializationLogarithmicRankTargetThreshold

/-!
The source five-row and positive-target determinant tails assembled at one
literal manuscript logarithmic hidden rank.  This is an eventual common-data
package only; the residual-shell and covariance-margin schedules remain
separate analytic obligations.
-/

namespace MMNNTrain

open Filter MeasureTheory

noncomputable section

namespace RealTrigPolynomial

/-- For positive centered target energy, the direct H10 route has simultaneous
inverse-logarithmic source and target determinant tails at the stated rank.
The target determinant threshold is retained strictly positive. -/
theorem exists_eventually_directTaylorH10DeterminantTailData_logarithmicRank
    (target : RealTrigPolynomial) {R D : ℝ} (hR : 2 ≤ R)
    (henergy : 0 < target.centeredTargetL2Energy) (hD : 0 ≤ D) :
    ∃ sourceFloor targetFloor targetTolerance targetDelta targetSigma : ℝ,
      0 < sourceFloor ∧ 0 < targetFloor ∧ 0 < targetTolerance ∧
        0 < targetDelta ∧ targetDelta < 1 ∧ 0 < targetSigma ∧
        ∀ᶠ n : ℕ in atTop,
          ((initializationProbabilitySpace n (logarithmicHiddenRank R n) :
            Measure (InitializationCoordinate n (logarithmicHiddenRank R n) → ℝ)).map
            (nonAmplitudeEnvironmentTuple n (logarithmicHiddenRank R n))).real
            (sourceTrigonometricFiveOutputAnalysisRowGramDetEvent (n := n)
              (r := logarithmicHiddenRank R n) ((sourceFloor / 2500) ^ 5))ᶜ <
              logarithmicTailTolerance n D ∧
          0 < targetFloor - finiteTwoDeterminantEntrywiseLoss
            (initializationOuterFeatureMatrixFiberTargetBasisTestPopulationReference
              target n (logarithmicHiddenRank R n)) targetTolerance ∧
          (initializationProbabilitySpace n (logarithmicHiddenRank R n) :
            Measure (InitializationCoordinate n (logarithmicHiddenRank R n) → ℝ)).real
            (initializationOuterFeatureMatrixFiberTargetBasisTestReferenceDetLowerEvent
              target n (logarithmicHiddenRank R n)
              (targetFloor - finiteTwoDeterminantEntrywiseLoss
                (initializationOuterFeatureMatrixFiberTargetBasisTestPopulationReference
                  target n (logarithmicHiddenRank R n)) targetTolerance))ᶜ <
              logarithmicTailTolerance n D := by
  obtain ⟨sourceFloor, hsourceFloor, hsource⟩ :=
    exists_pos_eventually_sourceTrigonometricFiveRowGramDetEvent_compl_lt_logarithmicRank
      hR hD
  obtain ⟨targetFloor, targetTolerance, targetDelta, targetSigma, htargetFloor,
      htargetTolerance, htargetDelta, htargetDelta_lt_one, htargetSigma, htarget⟩ :=
    exists_pos_eventually_targetReferenceDetLowerTail_logarithmicRank_posThreshold
      target hR henergy hD
  refine ⟨sourceFloor, targetFloor, targetTolerance, targetDelta, targetSigma,
    hsourceFloor, htargetFloor, htargetTolerance, htargetDelta, htargetDelta_lt_one,
    htargetSigma, ?_⟩
  filter_upwards [hsource, htarget] with n hsource htarget
  exact ⟨hsource, htarget.1, htarget.2⟩

end RealTrigPolynomial

end

end MMNNTrain
