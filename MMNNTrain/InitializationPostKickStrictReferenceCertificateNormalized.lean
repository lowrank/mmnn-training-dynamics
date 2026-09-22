import MMNNTrain.InitializationPostKickStrictReferenceCandidateHilbertSchmidtBound
import MMNNTrain.InitializationPostKickStrictReferenceCertificateHilbertSchmidt

/-!
The normalized-feature specialization of the literal strict-reference
certificate.

Normalized output-feature synthesis has unit coordinate Hilbert--Schmidt
mass, so the effective-dimension field is now discharged at the explicit
bound `mu⁻¹`.
-/

namespace MMNNTrain

noncomputable section

/-- The literal general-`δ` strict-reference certificate needs no separate
effective-dimension assumption: normalized output-feature synthesis supplies
the uniform bound `mu⁻¹`. -/
noncomputable def generalDelta_logDegree_strictReferenceCertificate_of_normalizedFeatures
    (target : RealTrigPolynomial) (n r : ℕ) (hn : n ≠ 0) (hr : r ≠ 0)
    {B A W H δ meshD tolerance tau scaleA sourceD tailD mu expansion : ℝ}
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
        sourceOutputMarkovRadius n sourceD + strictComplementMarkovRadius n scaleA tailD) :=
  generalDelta_logDegree_strictReferenceCertificate_of_hilbertSchmidt
    (rho := 1) target n r hn hr hB hA hW hH hδ hδone hmeshD htolerance htau
    hsourceD htailD hlog hmu hscale hhigh
    (fun e high ↦ initializationPostFirstKickStrictReferenceCandidate_hilbertSchmidt_le_one
      target hn (etaKick n r expansion) e high)

end

end MMNNTrain
