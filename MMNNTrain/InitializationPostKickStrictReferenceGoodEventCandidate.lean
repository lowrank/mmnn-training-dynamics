import MMNNTrain.InitializationPostKickStrictReferenceCandidateHilbertSchmidtBound
import MMNNTrain.InitializationPostKickStrictReferenceGoodEvent

/-!
The literal common strict-reference shell with the candidate's
effective-dimension input discharged at the inverse-ridge scale.
-/

namespace MMNNTrain

open MeasureTheory Set

noncomputable section

/-- The common full-entry/source-tail event installs the frozen-high candidate
as a strict reference with its automatic inverse-ridge effective dimension. -/
noncomputable def initializationPostKickStrictReferenceCondition_of_goodEvent_inv
    (target : RealTrigPolynomial) {n r M : ℕ} (hn : n ≠ 0)
    (tau expansion mu : ℝ) (hmu : 0 < mu)
    (B A W H : ℝ) (hW : 0 ≤ W)
    (fullRadius complementRadius : ℝ) :
    InitializationPostFirstKickStrictReferenceCondition
      target (etaKick n r expansion) M tau mu hmu
      (initializationPostKickStrictReferenceGoodEvent n r M B A W H tau
        fullRadius complementRadius)
      mu⁻¹
      (2 * ((r : ℝ) * W * (Real.sqrt (r : ℝ) * |expansion| *
        (2 * complementRadius *
          (B + target.coefficientSum +
            2 * (fullRadius + complementRadius) + complementRadius))))) :=
  initializationPostKickStrictReferenceCondition_of_goodEvent
    target hn tau expansion mu hmu B A W H hW mu⁻¹ fullRadius complementRadius
    (fun e high ↦
      initializationPostFirstKickStrictReferenceCandidate_effectiveDimension_le_inv
        target hn (etaKick n r expansion) mu hmu e high)

end

end MMNNTrain
