import MMNNTrain.Initialization.Reference.InitializationActualStrictHighSourceTail
import MMNNTrain.Initialization.EntryKick.Reference.InitializationPostKickStrictReferenceConditionSourceBounds

/-!
Installation of the frozen-high strict reference from literal source-tail
exclusions.  The high source field is not estimated separately: its bound is
derived from the full-source and strict-complement events.
-/

namespace MMNNTrain

open MeasureTheory Set

noncomputable section

/-- On a shell which avoids the ordinary source-output tail and the actual
strict-complement tail, the literal frozen-high candidate satisfies the
strict-reference covariance condition with no independent high-field
assumption. -/
noncomputable def initializationPostFirstKickStrictReferenceConditionOfCandidate_of_sourceTailBounds
    (target : RealTrigPolynomial) {n r M : ℕ} (hn : n ≠ 0)
    (tau expansion mu : ℝ) (hmu : 0 < mu)
    (shell : Set (InitializationCoordinate n r → ℝ))
    (D L dimensionBound fullRadius complementRadius : ℝ) (hL : 0 ≤ L)
    (hresidual : ∀ z, z ∈ shell →
      ‖initialResidualOffsetL2 (nonAmplitudeEnvironmentTuple n r z) target.eval
        target.continuous_eval‖ ≤ D)
    (hhigh : ∀ z, z ∈ shell →
      ‖sourceInitialAmplitudeL2HilbertEuclideanContinuousLinearMap
        (nonAmplitudeEnvironmentTuple n r z)
        (initializationActualStrictEnvironmentHigh (n := n) (r := r) M tau z).2‖ ≤
        fullRadius + complementRadius)
    (hfullTail : ∀ z, z ∈ shell →
      z ∉ initializationSourceInitialAmplitudeOutputL2NormTailEvent n r fullRadius)
    (hcomplementTail : ∀ z, z ∈ shell →
      z ∉ initializationActualStrictComplementSourceTailEvent n r M tau complementRadius)
    (hrow : ∀ z, z ∈ shell → ∀ k : Fin n,
      ∑ i, |(decodeInitialization z).1.outerWeight k i| ≤ L)
    (heffectiveDimension : ∀ (e : NonAmplitudeEnvironment n r)
      (high : InitialAmplitudeEuclideanSpace n),
      finiteSourceRidgeEffectiveDimension
        (initializationPostFirstKickStrictReferenceCandidateFeatureMap
          target (etaKick n r expansion) e high)
        mu hmu ≤ dimensionBound) :
    InitializationPostFirstKickStrictReferenceCondition target (etaKick n r expansion) M tau mu hmu
      shell dimensionBound
      (2 * (L * (Real.sqrt (r : ℝ) * |expansion| *
        (2 * complementRadius * (D + 2 * (fullRadius + complementRadius) + complementRadius))))) :=
  initializationPostFirstKickStrictReferenceConditionOfCandidate_of_sourceL2Bounds
    target hn tau expansion mu hmu shell D (fullRadius + complementRadius) complementRadius L
    dimensionBound hL hresidual
    hhigh
    (fun z hz ↦ by
      have htail := hcomplementTail z hz
      change ¬ complementRadius ≤ ‖sourceInitialAmplitudeL2HilbertEuclideanContinuousLinearMap
        (nonAmplitudeEnvironmentTuple n r z)
        (initializationActualStrictComplement (n := n) (r := r) M tau z)‖ at htail
      exact (lt_of_not_ge htail).le)
    hrow heffectiveDimension

end

end MMNNTrain
