import MMNNTrain.InitializationPostKickStrictReferenceCandidateHilbertSchmidtBound
import MMNNTrain.InitializationPostKickStrictReferenceConditionFullEntryTailBounds

/-!
The full-entry strict-reference condition with the candidate's effective
dimension premise discharged.  The remaining shell inputs are only the two
literal source-tail exclusions; no caller-supplied effective-dimension bound
is needed for this frozen-high candidate.
-/

namespace MMNNTrain

open MeasureTheory Set

noncomputable section

/-- Full entry plus the two literal source-tail exclusions installs the
frozen-high candidate with its automatic inverse-ridge effective-dimension
budget. -/
noncomputable def initializationPostKickStrictReferenceCondition_of_fullEntryTailBounds_inv
    (target : RealTrigPolynomial) {n r M : ℕ} (hn : n ≠ 0)
    (tau expansion mu : ℝ) (hmu : 0 < mu)
    (B A W H : ℝ) (hW : 0 ≤ W)
    (shell : Set (InitializationCoordinate n r → ℝ))
    (fullRadius complementRadius : ℝ)
    (hfullEntry : ∀ z, z ∈ shell → z ∈ fullEntryEvent n r B A W H)
    (hhigh : ∀ z, z ∈ shell →
      ‖sourceInitialAmplitudeL2HilbertEuclideanContinuousLinearMap
        (nonAmplitudeEnvironmentTuple n r z)
        (initializationActualStrictEnvironmentHigh (n := n) (r := r) M tau z).2‖ ≤
        fullRadius + complementRadius)
    (hfullTail : ∀ z, z ∈ shell →
      z ∉ initializationSourceInitialAmplitudeOutputL2NormTailEvent n r fullRadius)
    (hcomplementTail : ∀ z, z ∈ shell →
      z ∉ initializationActualStrictComplementSourceTailEvent n r M tau complementRadius) :
    InitializationPostFirstKickStrictReferenceCondition
      target (etaKick n r expansion) M tau mu hmu shell mu⁻¹
      (2 * ((r : ℝ) * W * (Real.sqrt (r : ℝ) * |expansion| *
        (2 * complementRadius *
          (B + target.coefficientSum +
            2 * (fullRadius + complementRadius) + complementRadius))))) :=
  initializationPostKickStrictReferenceCondition_of_fullEntryTailBounds
    target hn tau expansion mu hmu B A W H hW shell mu⁻¹ fullRadius complementRadius
    hfullEntry hhigh hfullTail hcomplementTail
    (fun e high ↦
      initializationPostFirstKickStrictReferenceCandidate_effectiveDimension_le_inv
        target hn (etaKick n r expansion) mu hmu e high)

end

end MMNNTrain
