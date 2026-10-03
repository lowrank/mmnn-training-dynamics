import MMNNTrain.Initialization.EntryKick.Reference.InitializationPostKickStrictReferenceCandidate
import MMNNTrain.Initialization.EntryKick.Covariance.InitializationPostKickStrictScoreCovariance
import MMNNTrain.Initialization.Reference.InitializationFrozenHighScalarContinuity

/-!
The source-field installation of the frozen-high strict reference condition.

This module removes the opaque covariance-comparison interface from the
candidate constructor.  It retains only the three actual source-field bounds,
the row envelope, and the separate effective-dimension estimate required by
the manuscript.
-/

namespace MMNNTrain

open MeasureTheory

noncomputable section

/-- Source high/complement bounds and a row envelope install the literal
frozen-high candidate as a strict post-kick reference.  The covariance error
is the displayed deterministic product, while the effective-dimension input
remains independent and explicit. -/
noncomputable def initializationPostFirstKickStrictReferenceConditionOfCandidate_of_sourceL2Bounds
    (target : RealTrigPolynomial) {n r M : ℕ} (hn : n ≠ 0)
    (tau expansion mu : ℝ) (hmu : 0 < mu)
    (shell : Set (InitializationCoordinate n r → ℝ))
    (D H E L dimensionBound : ℝ) (hL : 0 ≤ L)
    (hresidual : ∀ z, z ∈ shell →
      ‖initialResidualOffsetL2 (nonAmplitudeEnvironmentTuple n r z) target.eval
        target.continuous_eval‖ ≤ D)
    (hhigh : ∀ z, z ∈ shell →
      ‖sourceInitialAmplitudeL2HilbertEuclideanContinuousLinearMap
        (nonAmplitudeEnvironmentTuple n r z)
        (initializationActualStrictEnvironmentHigh (n := n) (r := r) M tau z).2‖ ≤ H)
    (hcomplement : ∀ z, z ∈ shell →
      ‖sourceInitialAmplitudeL2HilbertEuclideanContinuousLinearMap
        (nonAmplitudeEnvironmentTuple n r z)
        (initializationActualStrictComplement (n := n) (r := r) M tau z)‖ ≤ E)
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
      (2 * (L * (Real.sqrt (r : ℝ) * |expansion| * (2 * E * (D + 2 * H + E))))) :=
  initializationPostFirstKickStrictReferenceConditionOfCandidate
    target hn (etaKick n r expansion) M tau mu hmu shell dimensionBound
    (2 * (L * (Real.sqrt (r : ℝ) * |expansion| * (2 * E * (D + 2 * H + E)))))
    (fun u ↦
      measurable_initializationPostFirstKickStrictReferenceCandidateFeatureMap_apply
        target (etaKick n r expansion) u)
    (fun z hz ↦
      initializationPostKickCovariance_etaKick_sub_frozenHigh_le_of_sourceL2_bounds
        target hn tau expansion z D H E L
        (hresidual z hz) (hhigh z hz) (hcomplement z hz) hL (hrow z hz))
    heffectiveDimension

end

end MMNNTrain
