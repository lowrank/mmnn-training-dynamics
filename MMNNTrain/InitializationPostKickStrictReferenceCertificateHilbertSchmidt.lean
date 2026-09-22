import MMNNTrain.InitializationPostKickStrictReferenceCandidateHilbertSchmidt
import MMNNTrain.InitializationPostKickStrictReferenceCertificate

/-!
The Hilbert--Schmidt specialization of the literal strict-reference
certificate.

It packages the deterministic ridge reduction with the existing good-shell
certificate, leaving a single uniform candidate Hilbert--Schmidt envelope as
the effective-dimension analytic input.
-/

namespace MMNNTrain

noncomputable section

/-- The literal general-`δ` strict-reference certificate follows from a
uniform candidate Hilbert--Schmidt envelope, rather than a separately stated
effective-dimension estimate. -/
noncomputable def generalDelta_logDegree_strictReferenceCertificate_of_hilbertSchmidt
    (target : RealTrigPolynomial) (n r : ℕ) (hn : n ≠ 0) (hr : r ≠ 0)
    {B A W H δ meshD tolerance tau scaleA sourceD tailD mu expansion rho : ℝ}
    (hB : 0 ≤ B) (hA : 0 ≤ A) (hW : 0 ≤ W) (hH : 0 ≤ H)
    (hδ : 0 < δ) (hδone : δ ≤ 1) (hmeshD : 0 < meshD)
    (htolerance : 0 < tolerance) (htau : 0 ≤ tau)
    (hsourceD : 0 ≤ sourceD) (htailD : 0 ≤ tailD)
    (hlog : 1 < Real.log (n : ℝ)) (hmu : 0 < mu)
    (hscale : tolerance + tau * Real.sqrt (((r + 1) *
      (generalDeltaStrictTailDegree n r δ meshD tolerance + 1) : ℕ) : ℝ) ≤
        (Real.log (n : ℝ)) ^ scaleA)
    (hhigh : ∀ z, z ∈ initializationPostKickStrictReferenceGoodEvent n r
      (generalDeltaStrictTailDegree n r δ meshD tolerance) B A W H tau
        (sourceOutputMarkovRadius n sourceD)
        (strictComplementMarkovRadius n scaleA tailD) →
      ‖sourceInitialAmplitudeL2HilbertEuclideanContinuousLinearMap
          (nonAmplitudeEnvironmentTuple n r z)
          (initializationActualStrictEnvironmentHigh
            (M := generalDeltaStrictTailDegree n r δ meshD tolerance) tau z).2‖ ≤
        sourceOutputMarkovRadius n sourceD + strictComplementMarkovRadius n scaleA tailD)
    (hhs : ∀ (e : NonAmplitudeEnvironment n r) (high : InitialAmplitudeEuclideanSpace n),
      euclideanBasisHilbertSchmidtNorm
        (initializationPostFirstKickStrictReferenceCandidateFeatureMap
          target (etaKick n r expansion) e high) ≤ rho) :=
  generalDelta_logDegree_strictReferenceCertificate target n r hn hr
    hB hA hW hH hδ hδone hmeshD htolerance htau hsourceD htailD hlog hmu hscale
    hhigh
    (initializationPostFirstKickStrictReferenceCandidate_effectiveDimension_le_of_hilbertSchmidt
      target (etaKick n r expansion) mu rho hmu hhs)

end

end MMNNTrain
