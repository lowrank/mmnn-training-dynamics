import MMNNTrain.InitializationPostKickStrictReferenceHilbertDeterminantHighShellEntryTailCanonical

/-!
The final probability splice for the synchronized initialized entry-tail
certificate.  The certificate-producing theorem and the generic
certificate-to-hitting theorem are kept separate; this file packages their
composition without adding any analytic or dynamical assumptions.
-/

namespace MMNNTrain

open MeasureTheory Set

noncomputable section

namespace RealTrigPolynomial

/-- An existential initialized entry-tail certificate already contains the
paper-horizon probability conclusion.  This is the short final splice used
after the synchronized Hilbert/determinant event has been assembled. -/
theorem exists_etaInfinity_initializedMMNNEntryTailCertificate_and_paperFirstHitting
    {n r : ℕ} (target : RealTrigPolynomial)
    (etaKick hessianBound nmu epsilon : ℝ)
    (hcertificate : ∃ etaInfinity : ℝ,
      ∃ _certificate : InitializedMMNNEntryTailCertificate (n := n) (r := r) target
        etaKick etaInfinity hessianBound nmu epsilon, 0 < etaInfinity) :
    ∃ etaInfinity : ℝ,
      ∃ certificate : InitializedMMNNEntryTailCertificate (n := n) (r := r) target
        etaKick etaInfinity hessianBound nmu epsilon,
        0 < etaInfinity ∧
          1 - certificate.failure ≤
            (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
              (initializedMMNNPaperFirstHittingEvent target etaKick etaInfinity nmu epsilon) := by
  rcases hcertificate with ⟨etaInfinity, certificate, hetaInfinity⟩
  refine ⟨etaInfinity, certificate, hetaInfinity, ?_⟩
  exact highProbability_initializedMMNN_paperFirstHitting_of_entryTail
    target etaKick etaInfinity hessianBound nmu epsilon certificate

end RealTrigPolynomial

end

end MMNNTrain
