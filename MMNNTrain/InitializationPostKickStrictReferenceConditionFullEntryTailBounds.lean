import MMNNTrain.InitializationPostKickStrictReferenceConditionTailBounds
import MMNNTrain.InitializationResidualOffsetL2FullEntry

/-!
The full-entry specialization of the strict-reference source-tail condition.

Full entry already controls the amplitude-free residual offset and every
outer-weight coordinate, so no extra residual or row envelope is supplied.
-/

namespace MMNNTrain

open MeasureTheory Set

noncomputable section

/-- On a shell contained in the literal full-entry event and avoiding the
full-source and strict-complement tails, the frozen-high candidate has the
strict-reference condition with its residual and row bounds supplied by full
entry.  Only the effective-dimension estimate remains independent. -/
noncomputable def initializationPostKickStrictReferenceCondition_of_fullEntryTailBounds
    (target : RealTrigPolynomial) {n r M : ℕ} (hn : n ≠ 0)
    (tau expansion mu : ℝ) (hmu : 0 < mu)
    (B A W H : ℝ) (hW : 0 ≤ W)
    (shell : Set (InitializationCoordinate n r → ℝ))
    (dimensionBound fullRadius complementRadius : ℝ)
    (hfullEntry : ∀ z, z ∈ shell → z ∈ fullEntryEvent n r B A W H)
    (hhigh : ∀ z, z ∈ shell →
      ‖sourceInitialAmplitudeL2HilbertEuclideanContinuousLinearMap
        (nonAmplitudeEnvironmentTuple n r z)
        (initializationActualStrictEnvironmentHigh (n := n) (r := r) M tau z).2‖ ≤
        fullRadius + complementRadius)
    (hfullTail : ∀ z, z ∈ shell →
      z ∉ initializationSourceInitialAmplitudeOutputL2NormTailEvent n r fullRadius)
    (hcomplementTail : ∀ z, z ∈ shell →
      z ∉ initializationActualStrictComplementSourceTailEvent n r M tau complementRadius)
    (heffectiveDimension : ∀ (e : NonAmplitudeEnvironment n r)
      (high : InitialAmplitudeEuclideanSpace n),
      finiteSourceRidgeEffectiveDimension
        (initializationPostFirstKickStrictReferenceCandidateFeatureMap
          target (etaKick n r expansion) e high)
        mu hmu ≤ dimensionBound) :
    InitializationPostFirstKickStrictReferenceCondition target (etaKick n r expansion) M tau mu hmu
      shell dimensionBound
      (2 * ((r : ℝ) * W * (Real.sqrt (r : ℝ) * |expansion| *
        (2 * complementRadius *
          (B + target.coefficientSum +
            2 * (fullRadius + complementRadius) + complementRadius))))) :=
  initializationPostFirstKickStrictReferenceConditionOfCandidate_of_sourceTailBounds
    target hn tau expansion mu hmu shell (B + target.coefficientSum) ((r : ℝ) * W)
    dimensionBound fullRadius complementRadius
    (mul_nonneg (Nat.cast_nonneg r) hW)
    (fun z hz ↦ target.norm_initialResidualOffsetL2_le_fullEntry B A W H z (hfullEntry z hz))
    hhigh hfullTail hcomplementTail
    (fun z hz k ↦ by
      calc
        (∑ i, |(decodeInitialization z).1.outerWeight k i|) ≤ ∑ _i : Fin r, W := by
          apply Finset.sum_le_sum
          intro i _
          exact fullEntryEvent_decoded_outerWeight_bounds B A W H z (hfullEntry z hz) k i
        _ = (r : ℝ) * W := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul])
    heffectiveDimension

end

end MMNNTrain
