import MMNNTrain.InitializationPostKickStrictReferenceCertificateNormalized
import MMNNTrain.InitializationGeneralDeltaStrictComplementGlobalTailZeroCutoff

/-!
The zero-cutoff specialization of the literal strict-reference certificate.

At `tau = 0`, the strict-complement Hilbert--Schmidt scale is just the Taylor
tolerance.  This removes the otherwise separate cutoff, rank, degree, and
exponent bookkeeping from this certificate; it does not supply the remaining
Taylor-tolerance or target-margin estimates.
-/

namespace MMNNTrain

noncomputable section

/-- The normalized-feature strict-reference certificate at zero cutoff needs
only a logarithmic Taylor-tolerance scale. -/
noncomputable def generalDelta_logDegree_strictReferenceCertificate_zeroCutoff
    (target : RealTrigPolynomial) (n r : ℕ) (hn : n ≠ 0) (hr : r ≠ 0)
    {B A W H δ meshD tolerance scaleA sourceD tailD mu expansion : ℝ}
    (hB : 0 ≤ B) (hA : 0 ≤ A) (hW : 0 ≤ W) (hH : 0 ≤ H)
    (hδ : 0 < δ) (hδone : δ ≤ 1) (hmeshD : 0 < meshD)
    (htolerance : 0 < tolerance) (hsourceD : 0 ≤ sourceD) (htailD : 0 ≤ tailD)
    (hlog : 1 < Real.log (n : ℝ)) (hmu : 0 < mu)
    (hscale : tolerance ≤ (Real.log (n : ℝ)) ^ scaleA)
    (hhigh : ∀ z, z ∈ initializationPostKickStrictReferenceGoodEvent n r
      (generalDeltaStrictTailDegree n r δ meshD tolerance) B A W H 0
        (sourceOutputMarkovRadius n sourceD)
        (strictComplementMarkovRadius n scaleA tailD) →
      ‖sourceInitialAmplitudeL2HilbertEuclideanContinuousLinearMap
          (nonAmplitudeEnvironmentTuple n r z)
          (initializationActualStrictEnvironmentHigh
            (M := generalDeltaStrictTailDegree n r δ meshD tolerance) 0 z).2‖ ≤
        sourceOutputMarkovRadius n sourceD + strictComplementMarkovRadius n scaleA tailD) :=
  generalDelta_logDegree_strictReferenceCertificate_of_normalizedFeatures
    (tau := 0) (expansion := expansion)
    target n r hn hr hB hA hW hH hδ hδone hmeshD htolerance (by norm_num)
    hsourceD htailD hlog hmu (by simpa using hscale) hhigh

end

end MMNNTrain
